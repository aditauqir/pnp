// Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only
//
// Witness 0x6996: parity4 = x0 ^ x1 ^ x2 ^ x3.
//   g1 = XOR (x0, x1)
//   g2 = XOR (x2, x3)
//   g3 = XOR (g1, g2) = 0x6996 = target
// Three gates, depth 2, formula (tree) size 3: every wire has fan-out 1.
module circuit (
  input wire x0,
  input wire x1,
  input wire x2,
  input wire x3,
  output wire y
);
  wire g1, g2;

  XOR2 gate_g1 (.a(x0), .b(x1), .y(g1));
  XOR2 gate_g2 (.a(x2), .b(x3), .y(g2));
  XOR2 gate_g3 (.a(g1), .b(g2), .y(y));
endmodule
