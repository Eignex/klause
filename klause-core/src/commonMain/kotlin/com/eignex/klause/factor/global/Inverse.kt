package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.util.collections.IntIntMap

/**
 * `inverse(f, g)` with optional offsets: over 0-based positions, `f(i) = j  ⇔  g(j - gOffset) = i + fOffset`.
 *
 * Propagation tightens both sides to the index span and closes the channel under value removal.
 * On disjoint arrays with enumerable domains, perfect matching supports both directions.
 */
class Inverse(
    /** Forward mapping variable ids: `f(i)` is the image of `i`. */
    val f: IntArray,
    /** Inverse mapping variable ids: `g(j)` is the preimage of `j`. */
    val g: IntArray,
    /** Offset of the [f] index set: `g(j)` takes values `i + fOffset`. */
    val fOffset: Int = 0,
    /** Offset of the [g] index set: `f(i)` takes values `j + gOffset`. */
    val gOffset: Int = 0,
) : KeyedFactor(FactorKind.INVERSE) {

    init {
        require(f.size == g.size) { "inverse: f and g must have equal length" }
        require(f.isNotEmpty()) { "inverse: empty arrays" }
    }

    override fun remap(mapping: VarRemap): Factor = Inverse(mapping.ints(f), mapping.ints(g), fOffset, gOffset)

    // Positional. f and g are not canonicalised against each other, which can only miss an f↔g symmetry.
    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.int(fOffset)
        sink.int(gOffset)
        sink.intVars(f)
        sink.intVars(g)
    }

    override val variables: VarList = SpanIntVars(f + g)

    @InternalKlauseApi
    val fIndexOf: IntIntMap = IntIntMap.build(f, IntArray(f.size) { it }, absent = -1)

    @InternalKlauseApi
    val gIndexOf: IntIntMap = IntIntMap.build(g, IntArray(g.size) { it }, absent = -1)
}
