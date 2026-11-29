# Rust and Lean

`solution.rs` has `#![forbid(unsafe_code)]`. The compiler rejects unsafe blocks in this crate.
It uses only Rust's standard library.

Lean checks `proof.lean` separately. That theorem covers finite CNF search. It does not verify the Rust parser or prove a runtime bound.

The language choice does not change the open P versus NP question.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
