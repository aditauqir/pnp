// Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only
//
// Witness 0x377a: DAG size 6, formula (tree) size 7.
//   g1 = AND (~x3, ~x2) = 0x000f
//   g2 = AND (~g1, ~x1) = 0x3330   (g1 fans out to g2 and g3)
//   g3 = XOR  (g1, ~x0) = 0x555a
//   g4 = OR  (~x3, ~x2) = 0x0fff
//   g5 = AND  (g4, g3)  = 0x055a
//   g6 = OR  (g5, g2)   = 0x377a = target
// Negations are explicit NOT1 cells.  The six binary cells are the fixture's
// six gates; g1's fan-out of 2 makes this a DAG, not a tree.
module circuit (
  input wire x0,
  input wire x1,
  input wire x2,
  input wire x3,
  output wire y
);
  wire n_x0, n_x1, n_x2, n_x3, n_g1;
  wire g1, g2, g3, g4, g5;

  NOT1 inv_x0 (.a(x0), .y(n_x0));
  NOT1 inv_x1 (.a(x1), .y(n_x1));
  NOT1 inv_x2 (.a(x2), .y(n_x2));
  NOT1 inv_x3 (.a(x3), .y(n_x3));

  AND2 gate_g1 (.a(n_x3), .b(n_x2), .y(g1));
  NOT1 inv_g1  (.a(g1), .y(n_g1));
  AND2 gate_g2 (.a(n_g1), .b(n_x1), .y(g2));
  XOR2 gate_g3 (.a(g1), .b(n_x0), .y(g3));
  OR2  gate_g4 (.a(n_x3), .b(n_x2), .y(g4));
  AND2 gate_g5 (.a(g4), .b(g3), .y(g5));
  OR2  gate_g6 (.a(g5), .b(g2), .y(y));
endmodule
