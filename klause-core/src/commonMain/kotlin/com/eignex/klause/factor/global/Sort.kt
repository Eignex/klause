package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

/**
 * `sort(xs, ys)` — [ys] is the non-decreasing sorted permutation of [xs]: `ys(i) ≤ ys(i+1)` and the
 * multisets of `xs` and `ys` are equal. Propagation is bound-consistent over both arrays.
 */
class Sort(val xs: IntArray, val ys: IntArray) : KeyedFactor(FactorKind.SORT) {

    init {
        require(xs.size == ys.size) { "sort: xs/ys size mismatch" }
        require(xs.isNotEmpty()) { "sort: empty arrays" }
    }

    override fun remap(mapping: VarRemap): Factor = Sort(mapping.ints(xs), mapping.ints(ys))

    // The input multiset ignores order, so `xs` is keyed as a set; `ys` is positional.
    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.sortedIntVars(xs)
        sink.intVars(ys)
    }

    override val variables: VarList = SpanIntVars(xs + ys)
}
