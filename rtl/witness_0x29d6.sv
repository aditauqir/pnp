// Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only
//
// Witness 0x29d6: minimum DAG size 5 (and minimum formula/tree size 5).
// The five binary gates (frozen ten-function basis), with NOT free:
//   g1 = XOR  (x3, x2)      = 0x0ff0
//   g2 = NAND (x2, x1)      = 0x3f3f   ( = OR(~x2, ~x1) )
//   g3 = XNOR (g1, x1)      = 0x3cc3   ( = XOR(g1, ~x1) )
//   g4 = AND  (g2, ~x0)     = 0x1515
//   g5 = XOR  (g4, g3)      = 0x29d6 = target
// NAND2/XNOR2 are two of the ten basis functions, so this is the same
// five-gate DAG with a single explicit inverter (~x0); the other negations
// are absorbed into NAND/XNOR.  No gate output is reused, so it is also a
// five-gate formula.
module circuit (
  input wire x0,
  input wire x1,
  input wire x2,
  input wire x3,
  output wire y
);
  wire n_x0, g1, g2, g3, g4;

  NOT1 inv_x0 (.a(x0), .y(n_x0));

  XOR2  gate_g1 (.a(x3), .b(x2), .y(g1));
  NAND2 gate_g2 (.a(x2), .b(x1), .y(g2));
  XNOR2 gate_g3 (.a(g1), .b(x1), .y(g3));
  AND2  gate_g4 (.a(g2), .b(n_x0), .y(g4));
  XOR2  gate_g5 (.a(g4), .b(g3), .y(y));
endmodule
