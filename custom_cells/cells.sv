// Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only
//
// Custom cell library for the Structural Circuit & Formal Witness lane.
// Each module is exactly one Boolean function; netlists instantiate these
// cells (they never write Boolean operators themselves).  Port convention is
// uniform: input ports a, b; output port y.

module NOT1 (input wire a, output wire y);
  assign y = ~a;
endmodule

module BUF1 (input wire a, output wire y);
  assign y = a;
endmodule

module AND2 (input wire a, input wire b, output wire y);
  assign y = a & b;
endmodule

module OR2 (input wire a, input wire b, output wire y);
  assign y = a | b;
endmodule

module XOR2 (input wire a, input wire b, output wire y);
  assign y = a ^ b;
endmodule

module NAND2 (input wire a, input wire b, output wire y);
  assign y = ~(a & b);
endmodule

module NOR2 (input wire a, input wire b, output wire y);
  assign y = ~(a | b);
endmodule

module XNOR2 (input wire a, input wire b, output wire y);
  assign y = ~(a ^ b);
endmodule
