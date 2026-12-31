package com.eignex.klause.factor.bool

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.internals.CountedLiterals
import com.eignex.klause.factor.sortedLitVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink

/**
 * `[min] ≤ (#true [literals]) ≤ [max]`. AtMostOne, AtLeastOne and ExactlyOne are special cases.
 */
class Cardinality private constructor(private val terms: CountedLiterals, val min: Int, val max: Int) : Factor {

    /** The sorted input literals with multiplicity, for counting consumers. */
    val literals: IntArray get() = terms.withMultiplicity()

    @InternalKlauseApi
    val distinctLiterals: IntArray get() = terms.distinct

    @InternalKlauseApi
    val literalWeights: LongConstList get() = terms.weights

    @InternalKlauseApi
    val literalCount: Int get() = terms.count

    @InternalKlauseApi
    val hasRepeatedLiterals: Boolean get() = terms.distinct.size != terms.count

    constructor(literals: IntArray, min: Int, max: Int) : this(CountedLiterals.of(literals), min, max)

    init {
        require(min in 0..max) { "Cardinality bounds invalid: $min..$max" }
        require(max <= terms.count) { "max ($max) exceeds literal count (${terms.count})" }
    }

    override val variables: VarList = BoolVars(terms.distinct.sortedLitVars())

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.CARDINALITY) { buildKey(it, terms) }

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.CARDINALITY, mapping) { buildKey(it, terms.remap(mapping)) }

    private fun buildKey(sink: KeySink, counted: CountedLiterals) {
        sink.int(min)
        sink.int(max)
        counted.emitKey(sink)
    }

    override fun remap(mapping: VarRemap): Factor = Cardinality(terms.remap(mapping), min, max)

    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction = when {
        min == 0 && max == terms.count -> Rewrite(emptyList())
        min == 1 && max == terms.count && terms.distinct.isNotEmpty() -> Rewrite(listOf(Clause(terms.distinct)))
        min == 0 && max == terms.count - 1 && terms.distinct.isNotEmpty() ->
            Rewrite(listOf(Clause(IntArray(terms.distinct.size) { Lit.negate(terms.distinct[it]) })))
        else -> Unchanged
    }

    /** Exact linear view of the active sides, with the multiplicity as the coefficient of each distinct literal. */
    override val linearForm: LinearForm = run {
        fun buildRows(lits: IntArray, weights: LongConstList?): List<LinearRow> {
            fun row(op: LinearOp, bound: Long): LinearRow = if (weights != null) {
                LinearRow.ofBools(lits, weights, op, bound)
            } else {
                LinearRow.ofBools(lits, op, bound)
            }
            return when {
                min == max -> listOf(row(LinearOp.EQ, min.toLong()))
                min == 0 && max < terms.count -> listOf(row(LinearOp.LE, max.toLong()))
                min > 0 && max == terms.count -> listOf(row(LinearOp.GE, min.toLong()))
                min == 0 && max == terms.count -> listOf(row(LinearOp.GE, 0L))
                else -> listOf(row(LinearOp.GE, min.toLong()), row(LinearOp.LE, max.toLong()))
            }
        }
        val rows = buildRows(terms.distinct, terms.weights)
        if (!hasRepeatedLiterals) LinearForm.Conjunction(rows) else LinearForm.Conjunction(rows) {
            buildRows(literals, null)
        }
    }

    /** Factory methods for this factor. */
    companion object {
        /** At-most-one: at most one of [literals] is true; an empty input is vacuously true. */
        fun atMostOne(literals: IntArray): Cardinality = Cardinality(literals, min = 0, max = minOf(1, literals.size))

        /** At-least-one: at least one of [literals] is true. */
        fun atLeastOne(literals: IntArray): Cardinality = Cardinality(literals, min = 1, max = literals.size)

        /** Exactly-one: exactly one of [literals] is true. */
        fun exactlyOne(literals: IntArray): Cardinality = Cardinality(literals, min = 1, max = 1)
    }
}
