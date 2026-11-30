// Copyright (C) 2026 Adi (Noor Tauqir).
// Local Pi literature queue. AGPL-3.0.

use std::error::Error;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const MODEL_ID: &str = "Ternary-Bonsai-2.5-27B-PTQ1_0";
const MODEL_FILE: &str = "/Users/aditauqir/Code/pnp-check/local_models/Ternary-Bonsai-2.5-27B-PTQ1_0.gguf";
const SERVER_BIN: &str = "/Users/aditauqir/Code/pnp-check/local_models/prism-llama/llama-prism-b12232-f702476/llama-server";
const PI_AGENT_DIR: &str = "/Users/aditauqir/Code/pnp-check/pi-literature-agent";
const PI_MCP_HELPER: &str = "/Users/aditauqir/Code/transgender/pnp/final_solution/pi_mcp_call.mjs";
const REPO_DIR: &str = "/Users/aditauqir/Code/transgender/pnp";
const QUEUE_DIR: &str = "/Users/aditauqir/Code/pnp-check/literature-queue";
const SERVER_URL: &str = "http://127.0.0.1:8088/v1/models";
const BATCH_SIZE: usize = 1;

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct RunLock(PathBuf);

impl Drop for RunLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn env_path(name: &str, default: &str) -> PathBuf {
    std::env::var_os(name).map(PathBuf::from).unwrap_or_else(|| PathBuf::from(default))
}

fn subdir(root: &Path, name: &str) -> PathBuf {
    root.join(name)
}

fn ensure_layout(root: &Path) -> Result<(), Box<dyn Error>> {
    for name in ["pending", "done", "results"] {
        fs::create_dir_all(subdir(root, name))?;
    }
    Ok(())
}

fn acquire_lock(root: &Path) -> Result<RunLock, Box<dyn Error>> {
    let path = root.join("run.lock");
    match OpenOptions::new().write(true).create_new(true).open(&path) {
        Ok(mut file) => {
            writeln!(file, "pid={}", std::process::id())?;
            Ok(RunLock(path))
        }
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
            Err("another literature batch is already running (run.lock exists)".into())
        }
        Err(error) => Err(error.into()),
    }
}

fn request_id() -> Result<String, Box<dyn Error>> {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let serial = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    Ok(format!("{nanos}-{}-{serial}", std::process::id()))
}

fn enqueue(root: &Path, query: &str) -> Result<(), Box<dyn Error>> {
    let query = query.trim();
    if query.is_empty() {
        return Err("query must not be empty".into());
    }
    ensure_layout(root)?;
    let id = request_id()?;
    let path = subdir(root, "pending").join(format!("{id}.txt"));
    fs::write(&path, format!("{query}\n"))?;
    println!("queued {id}");
    Ok(())
}

fn pending_files(root: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut files = fs::read_dir(subdir(root, "pending"))?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "txt"))
        .collect::<Vec<_>>();
    files.sort();
    Ok(files)
}

fn list_pending(root: &Path) -> Result<(), Box<dyn Error>> {
    ensure_layout(root)?;
    let files = pending_files(root)?;
    if files.is_empty() {
        println!("queue is empty");
        return Ok(());
    }
    for path in files {
        let id = path.file_stem().and_then(|name| name.to_str()).unwrap_or("unknown").to_owned();
        let query = fs::read_to_string(&path)?.trim().to_owned();
        println!("{id}  {query}");
    }
    Ok(())
}

fn server_is_ready() -> bool {
    let Ok(output) = Command::new("curl")
        .args(["-fsS", "--max-time", "2", "-H", "Authorization: Bearer none", SERVER_URL])
        .output()
    else {
        return false;
    };
    output.status.success()
        && String::from_utf8_lossy(&output.stdout).contains(MODEL_ID)
}

fn first_url(text: &str) -> Option<&str> {
    let start = [text.find("https://"), text.find("http://")]
        .into_iter()
        .flatten()
        .min()?;
    let tail = &text[start..];
    let end = tail.find(char::is_whitespace).unwrap_or(tail.len());
    let mut url = &tail[..end];
    while url.ends_with(['.', ',', ';', ')', ']']) {
        url = &url[..url.len() - 1];
    }
    (!url.is_empty()).then_some(url)
}

fn json_string(value: &str) -> String {
    let mut encoded = String::from("\"");
    for character in value.chars() {
        match character {
            '"' => encoded.push_str("\\\""),
            '\\' => encoded.push_str("\\\\"),
            '\n' => encoded.push_str("\\n"),
            '\r' => encoded.push_str("\\r"),
            '\t' => encoded.push_str("\\t"),
            character if character.is_control() => {
                encoded.push_str(&format!("\\u{:04x}", character as u32));
            }
            character => encoded.push(character),
        }
    }
    encoded.push('"');
    encoded
}

/// Run the Pi web-access MCP tool directly, so a model tool-call guess cannot
/// replace an actual search or page fetch.
fn fetch_pi_evidence(query: &str, pi_dir: &Path) -> Result<String, Box<dyn Error>> {
    let helper = env_path("PNP_PI_MCP_HELPER", PI_MCP_HELPER);
    if !helper.is_file() {
        return Err(format!("Pi MCP bridge is missing: {}", helper.display()).into());
    }

    let (tool, arguments, source_url) = if let Some(url) = first_url(query) {
        let path = url.split(['?', '#']).next().unwrap_or(url);
        if path.to_ascii_lowercase().ends_with(".pdf") {
            (
                "web_search",
                format!(
                    "{{\"query\":{},\"numResults\":1}}",
                    json_string(query)
                ),
                None,
            )
        } else {
            (
                "fetch_content",
                format!("{{\"url\":{}}}", json_string(url)),
                Some(url.to_owned()),
            )
        }
    } else {
        (
            "web_search",
            format!(
                "{{\"query\":{},\"numResults\":1}}",
                json_string(query)
            ),
            None,
        )
    };
    let output = Command::new("node")
        .arg(&helper)
        .arg(tool)
        .arg(arguments)
        .env("PI_CODING_AGENT_DIR", pi_dir)
        .current_dir(env_path("PNP_LITERATURE_REPO", REPO_DIR))
        .output()?;
    if !output.status.success() {
        return Err(format!(
            "Pi {tool} failed with {}; stdout: {}; stderr: {}",
            output.status,
            String::from_utf8_lossy(&output.stdout).trim(),
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    let mut evidence = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if let Some(url) = source_url {
        if !evidence.contains(&url) {
            evidence = format!("Source URL: {url}\n\n{evidence}");
        }
    }
    if evidence.is_empty() || !evidence.contains("https://") {
        return Err(format!(
            "Pi {tool} returned no linked source; query remains pending. stderr: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    Ok(evidence)
}

fn start_server_if_needed(root: &Path) -> Result<(), Box<dyn Error>> {
    if server_is_ready() {
        return Ok(());
    }
    let model = env_path("PNP_LITERATURE_MODEL", MODEL_FILE);
    let server = env_path("PNP_LLAMA_SERVER", SERVER_BIN);
    if !model.is_file() {
        return Err(format!("model file is missing: {}", model.display()).into());
    }
    if !server.is_file() {
        return Err(format!("llama-server is missing: {}", server.display()).into());
    }

    let log_path = root.join("llama-server.log");
    let log_out = OpenOptions::new().create(true).append(true).open(&log_path)?;
    let log_err = log_out.try_clone()?;
    let mut child: Child = Command::new(server)
        .args([
            "--model", model.to_str().ok_or("model path is not valid UTF-8")?,
            "--alias", MODEL_ID,
            "--host", "127.0.0.1",
            "--port", "8088",
            "--ctx-size", "8192",
            "--parallel", "1",
            "--threads", "6",
            "--threads-batch", "6",
            "--batch-size", "512",
            "--ubatch-size", "128",
            "--n-gpu-layers", "99",
            "--api-key", "none",
            "--reasoning", "off",
            "--reasoning-format", "none",
            "--reasoning-budget", "0",
            "--no-reasoning-preserve",
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::from(log_out))
        .stderr(Stdio::from(log_err))
        .spawn()?;

    for _ in 0..120 {
        if server_is_ready() {
            println!("local model server ready");
            return Ok(());
        }
        if let Some(status) = child.try_wait()? {
            return Err(format!("llama-server exited with {status}; see {}", log_path.display()).into());
        }
        thread::sleep(Duration::from_secs(1));
    }
    Err(format!("llama-server did not become ready; see {}", log_path.display()).into())
}

fn make_prompt(batch: &[(String, String)], evidence: &str) -> String {
    let mut prompt = String::from(concat!(
        "Summarize only the Pi web-tool evidence below. Do not add facts from memory. ",
        "If the evidence does not answer the query, say so. Keep it under 60 words.\n\nQuery:\n"
    ));
    for (id, query) in batch {
        prompt.push_str(&format!("\n[{id}] {query}\n"));
    }
    prompt.push_str("\nPi web-tool evidence:\n");
    prompt.push_str(evidence);
    prompt
}

fn run_batch(root: &Path) -> Result<(), Box<dyn Error>> {
    ensure_layout(root)?;
    let _lock = acquire_lock(root)?;
    let files = pending_files(root)?.into_iter().take(BATCH_SIZE).collect::<Vec<_>>();
    if files.is_empty() {
        println!("queue is empty");
        return Ok(());
    }

    let mut batch = Vec::new();
    for path in &files {
        let id = path.file_stem().and_then(|name| name.to_str()).unwrap_or("unknown").to_owned();
        let query = fs::read_to_string(path)?.trim().to_owned();
        batch.push((id, query));
    }
    let pi_dir = env_path("PNP_PI_AGENT_DIR", PI_AGENT_DIR);
    let evidence = fetch_pi_evidence(&batch[0].1, &pi_dir)?;
    start_server_if_needed(root)?;

    let prompt = make_prompt(&batch, &evidence);
    let repo = env_path("PNP_LITERATURE_REPO", REPO_DIR);
    let output = Command::new("pi")
        .args([
            "--thinking", "off",
            "--system-prompt",
            "You summarize only supplied Pi web-tool evidence. Do not invent details. Give a short answer and mention when the evidence is incomplete.",
            "--provider", "local-ternary",
            "--model", MODEL_ID,
            "--no-session",
            "--no-mcp",
            "--no-tools",
            "--print", &prompt,
        ])
        .env("PI_CODING_AGENT_DIR", pi_dir)
        .current_dir(repo)
        .output()?;

    if !output.status.success() {
        return Err(format!(
            "Pi failed with {}; stderr: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ).into());
    }
    let report = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if report.is_empty() {
        return Err(format!(
            "Pi returned no report; queued items remain pending. stderr: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ).into());
    }

    let result_ids = batch.iter().map(|(id, _)| id.as_str()).collect::<Vec<_>>();
    let first = result_ids.first().copied().unwrap_or("batch");
    let last = result_ids.last().copied().unwrap_or("batch");
    let result_path = subdir(root, "results").join(format!("{first}--{last}.md"));
    let mut result = format!("# Local literature report\n\nQueue ids: {}\n\n", result_ids.join(", "));
    for (id, query) in &batch {
        result.push_str(&format!("- `{id}`: {query}\n"));
    }
    result.push_str("\n## Pi web-tool result\n\n");
    result.push_str(&evidence);
    result.push_str("\n\n## Local model summary (unverified)\n\n");
    result.push_str(&report);
    result.push('\n');
    fs::write(&result_path, result)?;

    for path in files {
        let name = path.file_name().ok_or("bad queue filename")?.to_owned();
        fs::rename(&path, subdir(root, "done").join(name))?;
    }
    println!("saved {}", result_path.display());
    Ok(())
}

fn run_queue(root: &Path) -> Result<(), Box<dyn Error>> {
    ensure_layout(root)?;
    let mut processed = 0_usize;
    while !pending_files(root)?.is_empty() {
        run_batch(root)?;
        processed += 1;
    }
    if processed == 0 {
        println!("queue is empty");
    } else {
        println!("processed {processed} literature queries");
    }
    Ok(())
}

fn watch_queue(root: &Path) -> Result<(), Box<dyn Error>> {
    ensure_layout(root)?;
    println!("watching the literature queue; press Ctrl-C to stop");
    loop {
        if pending_files(root)?.is_empty() {
            thread::sleep(Duration::from_secs(15));
            continue;
        }
        if let Err(error) = run_queue(root) {
            eprintln!("literature queue hit an error and will retry: {error}");
            thread::sleep(Duration::from_secs(30));
        }
    }
}

fn usage() {
    eprintln!("usage: literature-agent enqueue <query> | pending | run | watch");
}

fn main() -> Result<(), Box<dyn Error>> {
    let root = env_path("PNP_LITERATURE_QUEUE", QUEUE_DIR);
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.first().map(String::as_str) {
        Some("enqueue") if args.len() >= 2 => enqueue(&root, &args[1..].join(" ")),
        Some("pending") if args.len() == 1 => list_pending(&root),
        Some("run") if args.len() == 1 => run_queue(&root),
        Some("watch") if args.len() == 1 => watch_queue(&root),
        _ => {
            usage();
            Err("invalid command".into())
        }
    }
}
