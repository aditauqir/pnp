/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

type Edge = (usize, usize);

fn augment_with_dummy(vertex_count: usize, edges: &[Edge]) -> (usize, Vec<Edge>) {
    let dummy = vertex_count;
    let mut augmented = edges.to_vec();
    augmented.extend((0..vertex_count).map(|vertex| (dummy, vertex)));
    (vertex_count + 1, augmented)
}

fn cover_from_path(path: &[usize], dummy: usize) -> Vec<Edge> {
    let mut arcs = Vec::with_capacity(path.len() + 1);
    arcs.push((dummy, path[0]));
    arcs.extend(path.windows(2).map(|pair| (pair[0], pair[1])));
    arcs.push((*path.last().unwrap(), dummy));
    arcs
}

fn valid_cycle_cover(vertex_count: usize, graph: &[Edge], arcs: &[Edge]) -> bool {
    if arcs.len() != vertex_count {
        return false;
    }
    let mut incoming = vec![0_usize; vertex_count];
    let mut outgoing = vec![0_usize; vertex_count];
    for &(from, to) in arcs {
        if from >= vertex_count || to >= vertex_count {
            return false;
        }
        let in_graph = graph
            .iter()
            .any(|&(a, b)| (a == from && b == to) || (a == to && b == from));
        if !in_graph {
            return false;
        }
        outgoing[from] += 1;
        incoming[to] += 1;
    }
    incoming.iter().all(|&degree| degree == 1)
        && outgoing.iter().all(|&degree| degree == 1)
}

// Make a connectivity witness from the selected cover edges. This is linear
// in the cover size, and the returned witness has exactly n-1 edges.
fn spanning_tree_witness(vertex_count: usize, arcs: &[Edge]) -> Option<Vec<Edge>> {
    if vertex_count == 0 {
        return Some(Vec::new());
    }
    let mut neighbors = vec![Vec::new(); vertex_count];
    for &(left, right) in arcs {
        if left >= vertex_count || right >= vertex_count {
            return None;
        }
        neighbors[left].push(right);
        neighbors[right].push(left);
    }
    let mut seen = vec![false; vertex_count];
    let mut queue = vec![0];
    seen[0] = true;
    let mut tree = Vec::with_capacity(vertex_count - 1);
    let mut cursor = 0;
    while cursor < queue.len() {
        let vertex = queue[cursor];
        cursor += 1;
        for &next in &neighbors[vertex] {
            if !seen[next] {
                seen[next] = true;
                queue.push(next);
                tree.push((vertex, next));
            }
        }
    }
    if seen.iter().all(|&value| value) {
        Some(tree)
    } else {
        None
    }
}

fn verify_tree_witness(vertex_count: usize, arcs: &[Edge], tree: &[Edge]) -> bool {
    if vertex_count == 0
        || tree.len() + 1 != vertex_count
        || arcs
            .iter()
            .any(|&(left, right)| left >= vertex_count || right >= vertex_count)
    {
        return false;
    }
    let mut parent: Vec<usize> = (0..vertex_count).collect();
    fn root(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        node
    }
    for &(left, right) in tree {
        if left >= vertex_count || right >= vertex_count {
            return false;
        }
        let is_cover_edge = arcs
            .iter()
            .any(|&(a, b)| (a == left && b == right) || (a == right && b == left));
        if !is_cover_edge {
            return false;
        }
        let left_root = root(&mut parent, left);
        let right_root = root(&mut parent, right);
        if left_root == right_root {
            return false;
        }
        parent[left_root] = right_root;
    }
    let first_root = root(&mut parent, 0);
    (1..vertex_count).all(|vertex| root(&mut parent, vertex) == first_root)
}

fn has_hamiltonian_path(vertex_count: usize, edges: &[Edge]) -> bool {
    if vertex_count == 0 || vertex_count > 20 {
        return false;
    }
    let mut neighbors = vec![0_u64; vertex_count];
    for &(left, right) in edges {
        neighbors[left] |= 1_u64 << right;
        neighbors[right] |= 1_u64 << left;
    }
    let mut reachable = vec![0_u64; 1_usize << vertex_count];
    for vertex in 0..vertex_count {
        reachable[1_usize << vertex] = 1_u64 << vertex;
    }
    for mask in 1..reachable.len() {
        let mut ends = reachable[mask];
        while ends != 0 {
            let end = ends.trailing_zeros() as usize;
            ends &= ends - 1;
            let mut nexts = neighbors[end] & !(mask as u64);
            while nexts != 0 {
                let next = nexts.trailing_zeros() as usize;
                nexts &= nexts - 1;
                reachable[mask | (1_usize << next)] |= 1_u64 << next;
            }
        }
    }
    reachable.last().copied().unwrap_or(0) != 0
}

fn triangle_edges(base: usize) -> Vec<Edge> {
    vec![(base, base + 1), (base + 1, base + 2), (base + 2, base)]
}

fn main() {
    // YES case: one path becomes one cycle after adding the dummy vertex.
    let yes_edges = [(0, 1), (1, 2), (2, 3)];
    let (yes_n, yes_graph) = augment_with_dummy(4, &yes_edges);
    let yes_arcs = cover_from_path(&[0, 1, 2, 3], 4);
    assert!(valid_cycle_cover(yes_n, &yes_graph, &yes_arcs));
    let yes_tree = spanning_tree_witness(yes_n, &yes_arcs).unwrap();
    assert!(verify_tree_witness(yes_n, &yes_arcs, &yes_tree));
    assert!(!verify_tree_witness(yes_n, &yes_arcs, &[(0, yes_n)]));
    assert!(spanning_tree_witness(yes_n, &[(0, yes_n)]).is_none());
    println!("path graph: connected-cover certificate PASS");

    // NO case one: two disjoint triangles remain separate after augmentation.
    let mut disconnected_edges = triangle_edges(0);
    disconnected_edges.extend(triangle_edges(3));
    let (disconnected_n, disconnected_graph) =
        augment_with_dummy(6, &disconnected_edges);
    let disconnected_arcs = [
        (6, 0), (0, 1), (1, 2), (2, 6),
        (3, 4), (4, 5), (5, 3),
    ];
    assert!(valid_cycle_cover(
        disconnected_n,
        &disconnected_graph,
        &disconnected_arcs
    ));
    assert!(spanning_tree_witness(disconnected_n, &disconnected_arcs).is_none());
    assert!(!has_hamiltonian_path(6, &disconnected_edges));
    println!("two triangles: valid cover, no connectivity witness, no path");

    // NO case two: a connected graph whose bridge-attached triangles give a
    // disconnected cover. The exact baseline confirms that no path exists.
    let mut connected_edges = triangle_edges(0);
    let mut connected_arcs = vec![(0, 1), (1, 2), (2, 0)];
    for (base, attachment) in [(3, 0), (6, 1), (9, 2)] {
        connected_edges.extend(triangle_edges(base));
        connected_edges.push((attachment, base));
        if base != 9 {
            connected_arcs.extend([
                (base, base + 1),
                (base + 1, base + 2),
                (base + 2, base),
            ]);
        }
    }
    let (connected_n, connected_graph) = augment_with_dummy(12, &connected_edges);
    connected_arcs.extend([(12, 9), (9, 10), (10, 11), (11, 12)]);
    assert!(valid_cycle_cover(connected_n, &connected_graph, &connected_arcs));
    assert!(spanning_tree_witness(connected_n, &connected_arcs).is_none());
    assert!(!has_hamiltonian_path(12, &connected_edges));
    println!("connected triangle star: valid cover, no connectivity witness, no path");
}
