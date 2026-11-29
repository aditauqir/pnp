/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

//! Build the usual 3-SAT to CLIQUE graph.
//!
//! Every literal occurrence is a vertex. Vertices from different clauses
//! have an edge when their literals can both be true. The target size is the
//! number of clauses. This constructs an instance; it does not solve CLIQUE.

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vertex {
    pub clause: usize,
    pub literal: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CliqueInstance {
    pub variable_count: usize,
    pub vertices: Vec<Vertex>,
    /// Each pair contains two vertex indices, with the smaller index first.
    pub edges: Vec<(usize, usize)>,
    pub target_size: usize,
}

fn valid_literal(literal: i64, variable_count: usize) -> bool {
    literal != 0 && literal.unsigned_abs() <= variable_count as u64
}

fn contradicts(left: i64, right: i64) -> bool {
    left.unsigned_abs() == right.unsigned_abs() && left.signum() != right.signum()
}

/// Turn a CNF with at most three literals per clause into a CLIQUE instance.
///
/// DIMACS uses positive integers for positive literals and negative integers
/// for negated literals. Empty clauses are allowed and correctly produce no
/// vertices for that clause, so no clique of the target size can exist.
pub fn reduce_3sat_to_clique(
    variable_count: usize,
    clauses: &[Vec<i64>],
) -> Result<CliqueInstance, String> {
    let mut vertices = Vec::new();
    for (clause_index, clause) in clauses.iter().enumerate() {
        if clause.len() > 3 {
            return Err(format!(
                "clause {} has more than three literals",
                clause_index + 1
            ));
        }
        for &literal in clause {
            if !valid_literal(literal, variable_count) {
                return Err(format!(
                    "invalid literal {literal} in clause {}",
                    clause_index + 1
                ));
            }
            vertices.push(Vertex {
                clause: clause_index,
                literal,
            });
        }
    }

    let mut edges = Vec::new();
    for left in 0..vertices.len() {
        for right in left + 1..vertices.len() {
            let a = &vertices[left];
            let b = &vertices[right];
            if a.clause != b.clause && !contradicts(a.literal, b.literal) {
                edges.push((left, right));
            }
        }
    }

    Ok(CliqueInstance {
        variable_count,
        target_size: clauses.len(),
        vertices,
        edges,
    })
}
