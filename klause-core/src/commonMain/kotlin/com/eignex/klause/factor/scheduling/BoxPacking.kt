package com.eignex.klause.factor.scheduling

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

// Each row is a box. An axis pairs an origin variable with a length variable in the same column.
@InternalKlauseApi
class BoxPacking(
    val dimensions: Int,
    val origins: IntArray,
    val lengths: IntArray,
    val nonStrict: Boolean,
) : KeyedFactor(FactorKind.BOX_PACKING) {
    init {
        require(dimensions > 0 && origins.size == lengths.size && origins.size % dimensions == 0)
    }

    val n = origins.size / dimensions
    override val variables: VarList = SpanIntVars(origins + lengths)

    override fun remap(mapping: VarRemap): Factor =
        BoxPacking(dimensions, mapping.ints(origins), mapping.ints(lengths), nonStrict)

    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.int(dimensions)
        sink.bool(nonStrict)
        sink.intVars(origins)
        sink.intVars(lengths)
    }
}
