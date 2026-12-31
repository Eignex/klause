package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.ReifiedFactor
import com.eignex.klause.factor.bool.internals.CountedLiterals
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

/**
 * `auxBoolVar ↔ ([min] ≤ #true [literals] ≤ [max])`. Created by the compiler when a
 * `CardinalityExpr` / `AtMost` / `AtLeast` appears non-top-level so the
 * Tseitin lowering can treat its truth as a Boolean literal.
 */
class ReifiedCardinality @InternalKlauseApi constructor(
    override val auxBoolVar: Int,
    private val terms: CountedLiterals,
    val min: Int,
    val max: Int,
) : ReifiedFactor {

    /** The sorted input literals with multiplicity, for counting consumers. */
    val literals: IntArray get() = terms.withMultiplicity()

    @InternalKlauseApi
    val distinctLiterals: IntArray get() = terms.distinct

    @InternalKlauseApi
    val literalWeights: LongConstList get() = terms.weights

    @InternalKlauseApi
    val literalCount: Int get() = terms.count

    constructor(auxBoolVar: Int, literals: IntArray, min: Int, max: Int) :
        this(auxBoolVar, CountedLiterals.of(literals), min, max)

    init {
        require(min in 0..max) { "Cardinality bounds invalid: $min..$max" }
        require(max <= terms.count) { "max ($max) exceeds literal count (${terms.count})" }
    }

    override val variables: VarList = BoolVars(terms.distinct.litVars(auxBoolVar))

    override fun remap(mapping: VarRemap): Factor =
        ReifiedCardinality(mapping.bool(auxBoolVar), terms.remap(mapping), min, max)

    /** `Cardinality.structuralKey` plus the reifying [auxBoolVar]; the distinct factor kind keeps it
     *  disjoint from a bare cardinality's key. */
    override fun structuralKey(): StructuralKey =
        materializeKey(FactorKind.REIFIED_CARDINALITY) { buildKey(it, terms) }

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.REIFIED_CARDINALITY, mapping) { buildKey(it, terms.remap(mapping)) }

    private fun buildKey(sink: KeySink, counted: CountedLiterals) {
        sink.boolVar(auxBoolVar)
        sink.int(min)
        sink.int(max)
        counted.emitKey(sink)
    }
}
