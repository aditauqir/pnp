#[path = "/Users/aditauqir/Code/transgender/pnp/final_solution/open_3sat/xor_prepass.rs"]
mod xor_prepass;

use std::collections::{BTreeMap, BTreeSet};
use xor_prepass::{Clause, Cnf, Literal, solve_xor_cnf};

type Edge = (usize, usize);

fn formula_satisfied(clauses: &[Clause], assignment: usize) -> bool {
    clauses.iter().all(|clause| {
        clause.iter().any(|literal| {
            let value = (assignment >> literal.variable) & 1 != 0;
            value == literal.positive
        })
    })
}

fn mobius_ladder(vertex_count: usize, odd_charge: bool) -> Cnf {
    let mut edges = BTreeSet::<Edge>::new();
    for vertex in 0..vertex_count {
        let next = (vertex + 1) % vertex_count;
        edges.insert((vertex.min(next), vertex.max(next)));
    }
    for vertex in 0..vertex_count / 2 {
        edges.insert((vertex, vertex + vertex_count / 2));
    }
    assert_eq!(edges.len(), 3 * vertex_count / 2);
    let edge_ids: BTreeMap<Edge, usize> = edges
        .iter()
        .copied()
        .enumerate()
        .map(|(id, edge)| (edge, id))
        .collect();
    let mut incident = vec![Vec::new(); vertex_count];
    for &(left, right) in &edges {
        incident[left].push(edge_ids[&(left, right)]);
        incident[right].push(edge_ids[&(left, right)]);
    }
    let mut clauses = Vec::<Clause>::new();
    for (vertex, variables) in incident.iter().enumerate() {
        let rhs = odd_charge && vertex == 0;
        for forbidden in 0_u8..8 {
            let parity = ((forbidden >> 0) ^ (forbidden >> 1) ^ (forbidden >> 2)) & 1 != 0;
            if parity == rhs {
                continue;
            }
            clauses.push(
                variables
                    .iter()
                    .enumerate()
                    .map(|(position, &variable)| Literal {
                        variable,
                        positive: ((forbidden >> position) & 1) == 0,
                    })
                    .collect(),
            );
        }
    }
    Cnf {
        variable_count: edges.len(),
        clauses,
    }
}

fn main() {
    for vertex_count in [8, 12, 24, 48, 96, 192] {
        let odd = mobius_ladder(vertex_count, true);
        let even = mobius_ladder(vertex_count, false);
        assert_eq!(odd.clauses.len(), 4 * vertex_count);
        assert_eq!(solve_xor_cnf(&odd), Some(false));
        assert_eq!(solve_xor_cnf(&even), Some(true));
        println!(
            "vertices={vertex_count}, variables={}, clauses={}, odd charge UNSAT, zero charge SAT",
            odd.variable_count,
            odd.clauses.len()
        );
    }

    let ordinary_clause = Cnf {
        variable_count: 3,
        clauses: vec![vec![
            Literal {
                variable: 0,
                positive: true,
            },
            Literal {
                variable: 1,
                positive: true,
            },
            Literal {
                variable: 2,
                positive: true,
            },
        ]],
    };
    assert_eq!(solve_xor_cnf(&ordinary_clause), Some(true));
    println!("small ordinary 3-clause: exact affine-solution enumeration returns SAT");

    let all_signed_clauses: Vec<Clause> = (0_u8..8)
        .map(|signs| {
            (0..3)
                .map(|variable| Literal {
                    variable,
                    positive: ((signs >> variable) & 1) != 0,
                })
                .collect()
        })
        .collect();
    let mut decided = 0;
    for subset in 0_u16..256 {
        let clauses: Vec<Clause> = all_signed_clauses
            .iter()
            .enumerate()
            .filter_map(|(index, clause)| ((subset >> index) & 1 != 0).then_some(clause.clone()))
            .collect();
        let formula = Cnf {
            variable_count: 3,
            clauses,
        };
        let brute = (0..8).any(|assignment| formula_satisfied(&formula.clauses, assignment));
        if let Some(answer) = solve_xor_cnf(&formula) {
            decided += 1;
            assert_eq!(
                answer, brute,
                "wrong answer for signed-clause subset {subset}"
            );
        }
    }
    assert_eq!(decided, 256);
    println!("all 256 formulas over eight signed 3-clauses: every answer matches brute force");

    let mut parity_with_tautology = mobius_ladder(8, false);
    parity_with_tautology.clauses.push(vec![
        Literal {
            variable: 0,
            positive: true,
        },
        Literal {
            variable: 0,
            positive: false,
        },
        Literal {
            variable: 1,
            positive: true,
        },
    ]);
    assert_eq!(solve_xor_cnf(&parity_with_tautology), Some(true));

    let mut parity_with_conflicting_units = mobius_ladder(8, false);
    parity_with_conflicting_units.clauses.push(vec![Literal {
        variable: 0,
        positive: true,
    }]);
    parity_with_conflicting_units.clauses.push(vec![Literal {
        variable: 0,
        positive: false,
    }]);
    assert_eq!(solve_xor_cnf(&parity_with_conflicting_units), Some(false));
    println!("parity constraints plus residual clauses: both SAT and UNSAT checked");

    let many_variables = Cnf {
        variable_count: 20,
        clauses: (0..20)
            .map(|variable| {
                vec![
                    Literal { variable, positive: true },
                    Literal { variable: (variable + 1) % 20, positive: true },
                    Literal { variable: (variable + 2) % 20, positive: true },
                ]
            })
            .collect(),
    };
    assert_eq!(solve_xor_cnf(&many_variables), None);
    println!("large residual dimension: exact fallback requested");

    let mut many_declared_unused_variables = mobius_ladder(8, false);
    many_declared_unused_variables.variable_count = usize::MAX;
    assert_eq!(solve_xor_cnf(&many_declared_unused_variables), Some(true));
    println!("unused declared variables: ignored by the compact matrix");
}
