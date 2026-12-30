package com.eignex.klause.factor.global.internals

// Every tuning constant of the matching and flow kernels, in one place so that each can be read against the
// others.

// Nodes or edges that a flow repair inspects between two work checks.
internal const val GCC_REPAIR_POLL_INTERVAL: Int = 1024

// A node limit bounds both the retained row count and each row's maximum degree; larger matchings allocate transient
// dirty buffers instead of retaining them on the state.
internal const val REGIN_RETAINED_DIRTY_NODES: Int = 512

// Bound both the outer array and the sum of live row lengths; larger matchings use transient rows.
internal const val REGIN_RETAINED_MATCHING_NODES: Int = 512
internal const val REGIN_RETAINED_MATCHING_ENTRIES: Int = 16_384

// Seven primitive arrays per traversal. Keep at most 50 KiB of payload per search state; larger graphs allocate
// transient Tarjan scratch instead of retaining it on the state.
internal const val REGIN_RETAINED_TARJAN_NODES: Int = 2048

// Maximum root value span for dense array value-id indexing in ReginCache, matching REGIN_RETAINED_DIRTY_NODES;
// wider value universes fall back to MutableLongIntMap without restricting domain width.
internal const val REGIN_COMPACT_VALUE_RANGE: Int = 512

// Maximum surviving values of a narrowed variable probed for an `i -> w -> j -> v` reachability detour in
// tryFastPreservedDelta / reginDelta. Eight O(1) peer domain probes find a detour with probability > 99% whenever
// at least half of matched peers still hold the removed value, while keeping miss overhead well below rebuilding a
// row or running Tarjan SCC; exceeding falls through cleanly to the incremental SCC/reachability pass without
// losing pruning.
internal const val REGIN_DETOUR_MAX_PROBES: Int = 8

// Maximum broken matched variables repaired inline by tryFastFreeReachable before falling through to row
// construction and augmenting-path repair. Fixing one variable breaks at most two matches (itself and the former
// holder of its value), so four covers two simultaneous pairs while keeping the overlay scan O(1); exceeding falls
// through cleanly to reginDelta without losing pruning.
internal const val REGIN_FAST_REPAIR_MAX_EXPOSED: Int = 4

// Reachability handoff ratio in forwardReachesAllUnfixed for permutation AllDifferent (`valueCap == n`): once at least
// `ratio / (ratio + 1)` of unfixed variables are reached (2/3 at 2, after at least two BFS expansions), the remaining
// unreached fraction is at most half the reached frontier, so O(1) peer-domain probes for each unreached variable cost
// less than scanning full domains of further frontier nodes; exceeding the bounded probe budget falls through cleanly
// to reginDelta without losing pruning.
internal const val REGIN_FAST_SCC_DIRECT_PROBE_RATIO: Int = 2
