package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.PseudoBooleanTerms
import com.eignex.klause.factor.bool.internals.coalescePbTerms
import com.eignex.klause.factor.bool.internals.pseudoBooleanKey
import com.eignex.klause.factor.sortedLitVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.comparisonSet
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.singleRelation
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BigInt
import kotlin.concurrent.Volatile

/**
 * `Σ weights(i)·literals(i) ⟨op⟩ bound` over Boolean literals (each contributing its weight when
 * true, 0 when false). Terms pair [constants] with [literals]; [op] compares the sum with the exact
 * right-hand side. Consumers choose their own arithmetic width.
 */
class PseudoBoolean private constructor(
    private val terms: PseudoBooleanTerms,
    op: PbOp,
) :
    Factor,
    LinearRow {

    /** Sorted Boolean literals with like polarities coalesced by summing weights. */
    val literals: IntArray = terms.literals
    override val constants: IntegralConstants = terms.constants
    internal val sourceLiterals: IntArray get() = terms.sourceLiterals
    internal val sourceConstants: IntegralConstants get() = terms.sourceConstants
    private val longWeights: LongArray? = (constants as? IntegerConstants)?.coeffs

    /** Coefficients and bound with 64-bit constants, or null when any declared constant is wider. */
    val integerConstants: IntegerConstants? get() = constants as? IntegerConstants

    /** Coefficients for a row whose declared constants fit [Long]. */
    val weights: LongArray get() =
        requireNotNull(longWeights) { "pseudo-Boolean coefficients require exact arithmetic" }

    override val bound: Long get() =
        requireNotNull(integerConstants) { "pseudo-Boolean bound requires exact arithmetic" }.bound

    /** Retain a weighted-literal relation with signed-word constants. */
    constructor(weights: LongArray, literals: IntArray, op: PbOp, bound: Long) :
        this(coalescePbTerms(literals, weights, bound), op)

    /** Retain a weighted-literal relation with arbitrary-width integral constants. */
    constructor(weights: Array<BigInt>, literals: IntArray, op: PbOp, bound: BigInt) :
        this(coalescePbTerms(literals, weights, bound), op)

    override val variables: VarList = BoolVars(literals.sortedLitVars())

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.PSEUDO_BOOLEAN) { sink ->
        pseudoBooleanKey(sink, constants, literals, op)
    }

    override fun remapStructuralHash(mapping: VarRemap): Int {
        val mapped = terms.remap(mapping, longWeights)
        return hashRemappedKey(FactorKind.PSEUDO_BOOLEAN, mapping) {
            pseudoBooleanKey(it, mapped.constants, mapped.literals, op)
        }
    }

    override fun remap(mapping: VarRemap): Factor =
        PseudoBoolean(terms.remap(mapping, longWeights), op)

    // Unit weights make the row a [Cardinality], sharing its counting propagator and dedup. A vacuous bound
    // drops the factor; an infeasible one is left to propagation. Mixed-polarity literals carry over since
    // [Cardinality] counts literals, not variables.
    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
        val c = integerConstants ?: return Unchanged
        if ((0 until size).any { c.coeff(it) != 1L }) return Unchanged
        val n = literals.size
        return when (op) {
            PbOp.LE -> when {
                // #true ≤ n always holds
                bound >= n -> Rewrite(emptyList())

                // infeasible; leave to propagation
                bound < 0 -> Unchanged

                else -> Rewrite(listOf(Cardinality(literals, min = 0, max = bound.toInt())))
            }

            PbOp.GE -> when {
                // #true ≥ 0 always holds
                bound <= 0 -> Rewrite(emptyList())

                // infeasible
                bound > n -> Unchanged

                else -> Rewrite(listOf(Cardinality(literals, min = bound.toInt(), max = n)))
            }

            PbOp.EQ -> if (bound in 0..n.toLong()) {
                Rewrite(listOf(Cardinality(literals, min = bound.toInt(), max = bound.toInt())))
            } else {
                Unchanged // infeasible
            }
        }
    }

    // The factor *is* its own exact linear row over its Boolean literals, read by presolve with no
    // allocation.
    private val accepted = constants.comparisonSet(when (op) {
        PbOp.LE -> LinearOp.LE
        PbOp.GE -> LinearOp.GE
        PbOp.EQ -> LinearOp.EQ
    })
    override val relation: LinearOp get() = accepted.singleRelation

    /** Comparison of the weighted literal sum with its exact right-hand side. */
    val op: PbOp get() = when (relation) {
        LinearOp.LE -> PbOp.LE
        LinearOp.GE -> PbOp.GE
        LinearOp.EQ -> PbOp.EQ
        LinearOp.NE -> error("a pseudo-Boolean row has no excluded point")
    }
    override val size: Int get() = literals.size
    override fun ref(k: Int): Int = Term.ofLit(literals[k])
    override val isIntegerOnly: Boolean get() = false

    @Volatile
    private var cachedForm: LinearForm? = null

    override val linearForm: LinearForm
        get() = cachedForm ?: terms.form(this).also { cachedForm = it }
}
