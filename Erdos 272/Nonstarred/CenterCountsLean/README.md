# Center and mixed-family counts

[GapCore.lean](GapCore.lean) constructs an actual step-(v-u) progression from the nondefective extensions of a consecutive gap (u<v). All points outside that progression give defective triples on the gap. It also checks the lower bound on the number of private marked witnesses when no compatible progression leaves fewer than the required number of outside points. The weighted summation, depth of cores, and size-band estimates are still needed for (22) and (25).

[EndpointDeletion.lean](EndpointDeletion.lean) counts all AP members with an endpoint in a specified set of ground points. For a fixed step and endpoint it counts the two orientations by their available integer lengths, then sums over steps. At three designated endpoints the bound gives the (3n(1+log n)) row of the refined mixed estimate.

[PairDeletion.lean](PairDeletion.lean) bounds the number of distinct private pair charges using either of two specified endpoints by (2n). At each endpoint, deleting it injects the charged pairs into the remaining ground positions.

See the [packing replay](../RootedPackingLean/README.md#replay).
