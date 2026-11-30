/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */

fn is_clique(mask: u64, n: usize, r: usize) -> bool {
    let h_size = 3 * r;
    for i in 0..n {
        if mask & (1 << i) == 0 {
            continue;
        }
        for j in (i + 1)..n {
            if mask & (1 << j) == 0 {
                continue;
            }
            let i_in_h = i < h_size;
            let j_in_h = j < h_size;
            if i_in_h != j_in_h {
                return false;
            }
            if i_in_h && i / 3 == j / 3 {
                return false;
            }
        }
    }
    true
}

fn main() {
    let r = 3usize;
    let h_size = 3 * r;
    let n = h_size + r + 1;
    let mut h_max_cliques = 0usize;
    let mut whole_max_clique = 0usize;
    let mut h_max_clique_count = 0usize;

    for mask in 0u64..(1u64 << n) {
        if !is_clique(mask, n, r) {
            continue;
        }
        let size = mask.count_ones() as usize;
        whole_max_clique = whole_max_clique.max(size);
        if mask >> h_size == 0 {
            h_max_cliques = h_max_cliques.max(size);
        }
    }

    for mask in 0u64..(1u64 << h_size) {
        if is_clique(mask, h_size, r) && mask.count_ones() as usize == r {
            h_max_clique_count += 1;
        }
    }

    assert_eq!(h_max_cliques, r);
    assert_eq!(whole_max_clique, r + 1);
    assert_eq!(h_max_clique_count, 3usize.pow(r as u32));
    println!("r={r}: H has {} maximal r-cliques; K_(r+1) makes global clique size {}", h_max_clique_count, whole_max_clique);
    println!("local Motzkin value=(r-1)/(2r)=1/3; global value=r/(2(r+1))=3/8");
}
