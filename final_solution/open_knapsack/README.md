# Knapsack [open]

## Goal

Find an exact deterministic algorithm for binary-encoded 0/1 knapsack that runs in polynomial time in the input bits. No such algorithm or proof was found here. P = NP remains open.

## Problem

Each item has a nonnegative weight and value. Is there a subset with total weight at most the capacity and total value at least the target? A proposed subset is quick to check; finding one is the decision task.

## Files

`solution.rs` uses an exact capacity table or a count-and-deviation table. Lean proves overweight-item removal and that a cell's attained maximum preserves the threshold, but does not verify the Rust source. `research.md` records other routes and their limits.

## Flow

Capacity-table fallback: O(n(C + 1)) time; O(C + 1) memory.

![Knapsack table flow](https://kroki.io/mermaid/svg/eNpNj9FqgzAYRu_7FB8BUZkt7W2hHavabhddYS2OEbwIGmdo1aIpbqjvvhg7t9twvv-cGEYjciGXaEyZ8oybS5gxT9jtIs2uM4xJcinqKGWlxMmbAE-UvHEWQ0ieVQ7eHQRocbBym4SYTtfYUHLkEi5WyERuKaC6Zai5-ExlZY-sOrXRvEvJnp054iudz2ZuqHZzTbl4wGIgXU16DdkXJR_Uj5pZ2OAsSkmnIK-H2m9etfApCUQlJCIkZZGpfVzUOWSht_eYf5LhSG_ytWlLicqJ-paMfVnVWVwdSFVp362a3Q5VozovWuyafql-sV4h-G3Uebu_vGeLfvjH0B5f--WLRV8Pof0D0YNuvw==)

## Limit

After gcd scaling, the capacity table uses `C = min(scaled capacity, sum of eligible scaled weights)`. A count/deviation table uses the spread between eligible scaled weights, with O(n²(nΔ + 1)) time and O(n(nΔ + 1)) memory. Items heavier than capacity cannot be in a feasible subset, so they are omitted. The program chooses the table estimated cheaper; both can still be exponential in the input bits. Rust accepts unsigned 64-bit numbers.

## Run

Compile with `rustc --edition=2024 solution.rs -o knapsack`. Give `n capacity target`, then one `weight value` pair per item. It prints `YES` or `NO`.

See `research.md` for other exact methods and their limits. `generating_function_pack.md` tests coefficient packing and interval lists; `modular_crt_route.md` checks separate and joint residue methods. These routes still have exponential worst cases in the binary input size. `bit_column_dp_route.lean` rejects carry-only column states and counts distinct residuals for that representation.

`lattice_cvp_route.md` gives an exact subset-sum embedding in closest vector. `lattice_coordinate_descent_route.md` shows why one-coordinate search gets stuck.

`lagrangian_scalar_route.md` checks a scalar multiplier approach and shows where its tie handling fails.
