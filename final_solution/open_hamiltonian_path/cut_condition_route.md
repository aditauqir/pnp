# Vertex-cut condition attempt

Any Hamilton path remains in at most two pieces when one path vertex is removed. So a necessary check is that the graph is connected and `G-v` has at most two components for each vertex `v`. This check is polynomial: run a graph search after each deletion.

It rejects the disconnected triangles, but it is not enough. The Rust probe checks `K2,4`: deleting any one vertex leaves a connected graph, yet no Hamilton path exists because a path alternates between its two bipartition sides, whose sizes are 2 and 4. The connected triangle-star no-path graph also passes this single-vertex condition. Lean checks its minimum degree and rejects it by the exact subset recurrence.

The condition is a useful filter. Extending it to all vertex sets needs checking exponentially many sets, and it still would only be a necessary condition unless a stronger exact theorem is proved.

Status: open; the one-vertex test is necessary, not sufficient.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
