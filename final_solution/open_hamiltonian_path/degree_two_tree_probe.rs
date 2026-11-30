/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

fn main() {
    let complete_four: Vec<(usize, usize)> = (0..4)
        .flat_map(|left| ((left + 1)..4).map(move |right| (left, right)))
        .collect();
    let hamilton_path = [0, 1, 2, 3];

    // A valid but poor spanning-tree choice: the center has degree three.
    let greedy_tree = [(0, 1), (0, 2), (0, 3)];
    let degree = |vertex: usize| {
        greedy_tree
            .iter()
            .filter(|&&(left, right)| left == vertex || right == vertex)
            .count()
    };
    let path_is_valid = hamilton_path
        .windows(2)
        .all(|pair| complete_four.contains(&(pair[0], pair[1])));
    let tree_edges_valid = greedy_tree
        .iter()
        .all(|edge| complete_four.contains(edge));

    assert!(path_is_valid);
    assert!(tree_edges_valid);
    assert_eq!(greedy_tree.len(), 3);
    assert_eq!(degree(0), 3);
    println!("K4 Hamilton path [0, 1, 2, 3]: YES");
    println!("chosen spanning tree has center degree {}: not a path", degree(0));
}
