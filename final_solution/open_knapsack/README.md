# Knapsack [open]

## Goal

Find an exact deterministic algorithm for binary-encoded 0/1 knapsack that runs in polynomial time in the input bits. No such algorithm or proof was found here. P = NP remains open.

## Problem

Each item has a nonnegative weight and value. Is there a subset with total weight at most the capacity and total value at least the target? A proposed subset is quick to check; finding one is the decision task.

## Files

`solution.rs` is an exact table solver. `proof.lean` proves the recurrence and an exact common-gcd scaling rule. `research.md` records other exact routes and why their known bounds do not solve the binary-input goal.

## Flow

Table flow: O(n(C + 1)) time; O(C + 1) memory.

![Knapsack table flow](https://kroki.io/mermaid/svg/eNpNj9FqgzAYRu_7FB8BUZkt7W2hHavabhddYS2OEbwIGmdo1aIpbqjvvhg7t9twvv-cGEYjciGXaEyZ8oybS5gxT9jtIs2uM4xJcinqKGWlxMmbAE-UvHEWQ0ieVQ7eHQRocbBym4SYTtfYUHLkEi5WyERuKaC6Zai5-ExlZY-sOrXRvEvJnp054iudz2ZuqHZzTbl4wGIgXU16DdkXJR_Uj5pZ2OAsSkmnIK-H2m9etfApCUQlJCIkZZGpfVzUOWSht_eYf5LhSG_ytWlLicqJ-paMfVnVWVwdSFVp362a3Q5VozovWuyafql-sV4h-G3Uebu_vGeLfvjH0B5f--WLRV8Pof0D0YNuvw==)

## Limit

The table has `C + 1` entries, where `C = min(floor(capacity / g), sum of scaled weights)` and `g` is the weights’ common gcd. The gcd step removes a shared factor, but `g` can be 1 and C can still be much larger than the input bits. Rust accepts unsigned 64-bit numbers. This is not a polynomial-time result for arbitrary binary inputs.

## Run

Compile with `rustc --edition=2024 solution.rs -o knapsack`. Give `n capacity target`, then one `weight value` pair per item. It prints `YES` or `NO` when it can allocate the table.

See `research.md` for other exact methods and their limits.
