package com.eignex.klause.factor.global

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap

/**
 * `symmetric_all_different(xs)` — `xs` is a self-inverse permutation: `xs(xs(i)) = i` for
 * every `i`. Strictly stronger than `all_different`: each value also points back to its pointer.
 *
 * Propagation: bounds to the index range, clash detection among fixed variables, and forcing
 * the mirror of each fixed variable.
 */
class SymmetricAllDifferent(
    /** Involution variable ids: `xs(i)` and its image must pair symmetrically. */
    val xs: IntArray,
    /** Integer representing index 0 of [xs]. */
    val indexOffset: Int = 0,
) : KeyedFactor(FactorKind.SYMMETRIC_ALL_DIFFERENT) {

    init {
        require(xs.isNotEmpty()) { "symmetric_all_different: empty xs" }
    }

    override fun remap(mapping: VarRemap): Factor = SymmetricAllDifferent(mapping.ints(xs), indexOffset)

    internal override fun buildKey(sink: KeySink) {
        sink.int(indexOffset)
        sink.intVars(xs)
    }

    override val variables: VarList = SpanIntVars(xs)
}
