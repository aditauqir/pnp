fn matrix_product(a: &[Vec<i128>], b: &[Vec<i128>]) -> Vec<Vec<i128>> {
    let n = a.len();
    let mut out = vec![vec![0; n]; n];
    for i in 0..n {
        for k in 0..n {
            if a[i][k] != 0 {
                for j in 0..n {
                    out[i][j] += a[i][k] * b[k][j];
                }
            }
        }
    }
    out
}

fn characteristic_polynomial(a: &[Vec<i128>]) -> Vec<i128> {
    let n = a.len();
    let mut power = a.to_vec();
    let mut traces = vec![0i128; n + 1];
    for k in 1..=n {
        traces[k] = (0..n).map(|i| power[i][i]).sum();
        if k < n {
            power = matrix_product(&power, a);
        }
    }

    // Newton identities: x^n + c[1]x^(n-1) + ... + c[n].
    let mut c = vec![0i128; n + 1];
    c[0] = 1;
    for k in 1..=n {
        let numerator: i128 = (1..=k).map(|i| c[k - i] * traces[i]).sum();
        assert_eq!(numerator % k as i128, 0);
        c[k] = -numerator / k as i128;
    }
    c
}

fn graph(n: usize, edges: &[(usize, usize)]) -> Vec<Vec<i128>> {
    let mut a = vec![vec![0; n]; n];
    for &(u, v) in edges {
        a[u][v] = 1;
        a[v][u] = 1;
    }
    a
}

fn clique_number(a: &[Vec<i128>]) -> usize {
    let n = a.len();
    let mut best = 0;
    for mask in 0u64..(1u64 << n) {
        let mut clique = true;
        for i in 0..n {
            if mask & (1 << i) == 0 {
                continue;
            }
            for j in (i + 1)..n {
                if mask & (1 << j) != 0 && a[i][j] == 0 {
                    clique = false;
                }
            }
        }
        if clique {
            best = best.max(mask.count_ones() as usize);
        }
    }
    best
}

fn independence_number(a: &[Vec<i128>]) -> usize {
    let n = a.len();
    let mut best = 0;
    for mask in 0u64..(1u64 << n) {
        let mut independent = true;
        for i in 0..n {
            if mask & (1 << i) == 0 {
                continue;
            }
            for j in (i + 1)..n {
                if mask & (1 << j) != 0 && a[i][j] != 0 {
                    independent = false;
                }
            }
        }
        if independent {
            best = best.max(mask.count_ones() as usize);
        }
    }
    best
}

fn main() {
    let edges_a = [
        (0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4),
    ];
    let edges_b = [
        (0, 1), (0, 2), (0, 3), (0, 6), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4),
    ];
    let a = graph(7, &edges_a);
    let b = graph(7, &edges_b);
    let pa = characteristic_polynomial(&a);
    let pb = characteristic_polynomial(&b);
    let wa = clique_number(&a);
    let wb = clique_number(&b);
    assert_eq!(pa, pb);
    assert_eq!((wa, wb), (3, 4));
    println!("same characteristic polynomial: {pa:?}");
    println!("clique numbers: graph A={wa}, graph B={wb}");

    let c5_edges: Vec<_> = (0..5).map(|i| (i, (i + 1) % 5)).collect();
    let c5 = graph(5, &c5_edges);
    assert_eq!(independence_number(&c5), 2);
    let c5_poly = characteristic_polynomial(&c5);
    assert_eq!(c5_poly, [1, 0, -5, 0, 5, -2]);
    println!("C5 characteristic polynomial: x^5 - 5x^3 + 5x - 2");
    println!("five disjoint C5 components have independence number 10");
    println!("Hoffman bound on five C5s: 5*sqrt(5); its floor is 11, not 10");
}
