// Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only
//
// Frozen exhaustive truth-table testbench (n = 4, 2^4 = 16 rows).
// Convention: bit r of the target hex is the output on assignment r,
// and x_i is bit i of r (little-endian).
// Usage: vvp <sim> +target=<hex>    (e.g. +target=377a)
`timescale 1ns/1ps

module tb_exhaustive;
  reg  [3:0]  r;
  reg         x0, x1, x2, x3;
  wire        y;
  reg  [15:0] target;
  integer     row, expected, errors;

  circuit dut (
    .x0(x0), .x1(x1), .x2(x2), .x3(x3), .y(y)
  );

  initial begin
    if (!$value$plusargs("target=%h", target)) begin
      $display("TB: ERROR: pass +target=<hex> to vvp (e.g. +target=377a)");
      $fatal(1);
    end
    errors = 0;
    for (row = 0; row < 16; row = row + 1) begin
      r  = row[3:0];
      x0 = r[0];
      x1 = r[1];
      x2 = r[2];
      x3 = r[3];
      #1;
      expected = (target >> r) & 16'd1;
      if (y !== expected[0]) begin
        $display("FAIL row=%0d assignment=%b y=%b expected=%b",
                 row, r, y, expected[0]);
        errors = errors + 1;
      end
    end
    if (errors != 0) begin
      $display("FAIL: %0d of 16 rows mismatched for target=%h", errors, target);
      $fatal(1);
    end
    $display("PASS: target=%h rows=16 errors=0", target);
    $finish;
  end
endmodule
