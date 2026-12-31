package com.eignex.klause.factor.global

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind

/**
 * Capacity-bounded bin packing over arbitrary 64-bit bin labels: for every bin `b` assigned to at least
 * one item, the sum of [sizes] of items placed in `b` is at most [capacity].
 *
 * Unlike an explicit per-bin indicator decomposition, this factor is linear in the item count regardless
 * of bin domain span. Budgeted presolve may lower it onto per-bin linear rows when candidate bins are
 * narrow; otherwise native propagation and local search enforce the constraint directly.
 */
class BinPacking(
    /** Bin assignment variable id for each item. */
    val bins: IntArray,
    /** Nonnegative size of each item, aligned with [bins]. */
    val sizes: LongArray,
    /** Uniform upper capacity of every used bin. */
    val capacity: Long,
) : Factor {

    init {
        require(bins.isNotEmpty()) { "binPacking: empty bins" }
        require(bins.size == sizes.size) {
            "binPacking: bins (${bins.size}) and sizes (${sizes.size}) must match"
        }
        require(capacity >= 0L) { "binPacking: capacity must be nonnegative, got $capacity" }
        for (i in sizes.indices) {
            require(sizes[i] >= 0L) { "binPacking: sizes($i) must be nonnegative, got ${sizes[i]}" }
        }
    }

    override fun isValueAnonymous(): Boolean = true

    override fun remap(mapping: VarRemap): Factor = BinPacking(mapping.ints(bins), sizes, capacity)

    override fun remapValues(valueMap: (Long) -> Long): Factor = this

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.BIN_PACKING) {
        long(capacity)
        longs(sizes)
        ints(bins)
    }

    override val variables: VarList = SpanIntVars(bins)
}
