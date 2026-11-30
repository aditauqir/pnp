# Two-edge cycle merging attempt

I tried starting with a 2-factor and merging two cycles whenever two cross edges allow a 2-edge switch. This is a small polynomial local search: check pairs of factor edges and test the two possible reconnections.

The Rust and Lean probes give a yes instance where this gets stuck. The initial factor is two 5-cycles. The graph also has a Hamilton path, but its cross edges join nonadjacent endpoints in those factor cycles, so no 2-switch merges them. A valid connected factor needs four edges changed out and four changed in.

The obstacle is the exchange size. Checking all exchanges of a fixed size is polynomial for that fixed size, but this example needs size four. I found no bound on the exchange size for all graphs. Letting it grow with `n` makes direct enumeration exponential. Disconnected and connected no-path cases still do not yield a complete decision rule.

This rejects only the chosen 2-factor and its two-edge switches; it does not rule out another factor or larger exchange. Status: open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
