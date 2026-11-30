# Degree-two spanning-tree attempt

A Hamilton path is a spanning tree where every vertex has degree at most two. This gives a small certificate: list `n-1` graph edges, then check they connect all vertices, contain no cycle, and have degrees at most two. These checks take polynomial time.

I tried choosing an ordinary spanning tree first and checking its degrees. The Rust and Lean probes use `K4`: it has the path `0-1-2-3`, while a valid star spanning tree has center degree three. So an arbitrary tree choice can miss a yes instance.

Choosing a spanning tree with degree at most two is exactly the original Hamilton-path question. This route only moves the hard search into the tree choice. I have no polynomial all-graph method for that choice.

Status: open; certificate checking does not find the tree.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
