package com.eignex.klause.factor.table

// Relabels the cells of a tuple list through `valueMap` and hands the bounds to `build`. Null when a cell is a
// non-trivial interval, which an arbitrary relabelling can split into a non-contiguous set; point cells and
// wildcard sentinels remain exact.
internal fun <T : Any> remapTupleValues(
    tuples: LongArray,
    hi: LongArray?,
    valueMap: (Long) -> Long,
    build: (LongArray, LongArray?) -> T,
): T? {
    if (hi == null) return build(LongArray(tuples.size) { valueMap(tuples[it]) }, null)
    fun wildcard(cell: Int) = tuples[cell] == Long.MIN_VALUE && hi[cell] == Long.MAX_VALUE
    if (tuples.indices.any { tuples[it] != hi[it] && !wildcard(it) }) return null
    val lo = LongArray(tuples.size) { if (wildcard(it)) Long.MIN_VALUE else valueMap(tuples[it]) }
    return build(lo, LongArray(hi.size) { if (wildcard(it)) Long.MAX_VALUE else lo[it] })
}
