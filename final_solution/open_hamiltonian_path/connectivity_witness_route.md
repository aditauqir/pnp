# Cycle-cover connectivity certificate attempt

## Candidate

Add a dummy vertex connected to every original vertex. A Hamilton path becomes a Hamilton cycle through the dummy. A matching algorithm can find a cycle cover; then a spanning-tree witness can certify that the chosen cover is connected. The witness has `N-1` edges, or O(N log N) bits. With vertex IDs of O(log N) bits, the probe's checks take O(NM log N + N² log N) bit operations using its simple edge scans and union-find. This is polynomial in an explicit graph encoding. Lean checks a five-vertex positive example.

## Checks

The path graph yields one connected cycle cover and a spanning-tree witness. Two disjoint triangles yield a valid cover but no spanning witness. The connected graph with three bridge-attached triangle leaves also has a valid disconnected cover and no Hamilton path; the baseline subset search confirms the negative result.

## Obstruction

The certificate is short, but finding a cover with such a witness is the hard part. A polynomial matching call can return several cycles. Checking connectivity rejects that cover but does not show that another cover cannot be connected. Searching all covers can take exponential time. This attempt gives polynomial verification, not a polynomial solver.
