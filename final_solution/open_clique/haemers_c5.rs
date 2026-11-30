/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */

fn main() {
    let u: [[i128; 3]; 5] = [
        [1, 0, 0],
        [1, 1, 1],
        [1, 2, 4],
        [1, 3, 9],
        [1, 4, 16],
    ];
    let v: [[i128; 3]; 5] = [
        [12, -10, 2],
        [24, -14, 2],
        [0, 12, -3],
        [0, -2, 2],
        [4, -6, 2],
    ];
    let m: [[i128; 5]; 5] = std::array::from_fn(|i| {
        std::array::from_fn(|j| (0..3).map(|t| u[i][t] * v[j][t]).sum())
    });

    for i in 0..5 {
        assert_eq!(m[i][i], 12);
        for j in 0..5 {
            if (i + 2) % 5 == j || (i + 3) % 5 == j {
                assert_eq!(m[i][j], 0);
            }
        }
    }

    let minor = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    assert_eq!(minor, 144);

    let mut alpha = 0u32;
    for mask in 0u32..(1 << 5) {
        let mut independent = true;
        for i in 0..5 {
            for j in (i + 1)..5 {
                let adjacent = (i + 1) % 5 == j || (j + 1) % 5 == i;
                if adjacent && mask & (1 << i) != 0 && mask & (1 << j) != 0 {
                    independent = false;
                }
            }
        }
        if independent {
            alpha = alpha.max(mask.count_ones());
        }
    }
    assert_eq!(alpha, 2);
    println!("C5 fitting matrix factors through 3 coordinates; diagonal=12, all nonedges=0, 3x3 minor=144");
    println!("alpha(C5)=omega(C5)=2; the rank-two factorization is impossible by the 2D-kernel argument, so minrank=3");
}
