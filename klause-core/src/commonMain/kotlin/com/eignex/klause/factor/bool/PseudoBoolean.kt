package com.eignex.klause.factor.bool

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.internals.PseudoBooleanTerms
import com.eignex.klause.factor.bool.internals.coalescePbTerms
import com.eignex.klause.factor.bool.internals.pseudoBooleanKey
import com.eignex.klause.factor.sortedLitVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BigInt
import kotlin.concurrent.Volatile

/**
 * `Σ weights(i)·literals(i) ⟨op⟩ bound` over Boolean literals (each contributing its weight when
 * true, 0 when false). Terms pair [constants] with [literals]; [op] compares the sum with the exact
 * right-hand side. Consumers choose their own arithmetic width.
 */
class PseudoBoolean private constructor(
    terms: PseudoBooleanTerms,
    op: PbOp,
) :
    Factor,
    LinearRow {

    /** Sorted Boolean literals with like polarities coalesced by summing weights. */
    val literals: IntArray = terms.literals
    override val constants: IntegralConstants = terms.constants
    private val authoredTerms = terms.takeUnless { it.sourceLiterals === literals }

    @InternalKlauseApi
    val sourceLiterals: IntArray get() = authoredTerms?.sourceLiterals ?: literals

    @InternalKlauseApi
    val sourceConstants: IntegralConstants get() = authoredTerms?.sourceConstants ?: constants

    /** Coefficients and bound with 64-bit constants, or null when any declared constant is wider. */
    val integerConstants: IntegerConstants? get() = constants as? IntegerConstants

    @Volatile
    private var cachedWeights: LongArray? = null

    /** Coefficients for a row whose declared constants fit [Long]. */
    val weights: LongArray
        get() = cachedWeights ?: requireNotNull(integerConstants) {
            "pseudo-Boolean coefficients require exact arithmetic"
        }.coeffs.also { cachedWeights = it }

    override val bound: Long get() =
        requireNotNull(integerConstants) { "pseudo-Boolean bound requires exact arithmetic" }.bound

    /** Retain a weighted-literal relation with signed-word constants. */
    constructor(weights: LongArray, literals: IntArray, op: PbOp, bound: Long) :
        this(coalescePbTerms(literals, weights, bound), op)

    @InternalKlauseApi
    constructor(
        weights: LongArray,
        literals: IntArray,
        op: PbOp,
        bound: Long,
        retainConstants: (LongArray, Long) -> IntegerConstants,
    ) : this(coalescePbTerms(literals, weights, bound, retainConstants), op)

    /** Retain a weighted-literal relation with arbitrary-width integral constants. */
    constructor(weights: Array<BigInt>, literals: IntArray, op: PbOp, bound: BigInt) :
        this(coalescePbTerms(literals, weights, bound), op)

    override val variables: VarList = BoolVars(literals.sortedLitVars())

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.PSEUDO_BOOLEAN) { sink ->
        pseudoBooleanKey(sink, constants, literals, op)
    }

    override fun remapStructuralHash(mapping: VarRemap): Int {
        val mapped = remapTerms(mapping)
        return hashRemappedKey(FactorKind.PSEUDO_BOOLEAN, mapping) {
            pseudoBooleanKey(it, mapped.constants, mapped.literals, op)
        }
    }

    override fun remap(mapping: VarRemap): Factor =
        PseudoBoolean(remapTerms(mapping), op)

    private fun remapTerms(mapping: VarRemap): PseudoBooleanTerms =
        (authoredTerms ?: PseudoBooleanTerms(literals, constants)).remap(mapping)

    // Unit weights make the row a `Clause` (when one literal suffices or must be false) or a `Cardinality`,
    // sharing its counting propagator and dedup. A vacuous bound drops the factor; an infeasible one is left to
    // propagation. Mixed-polarity literals carry over since both `Clause` and `Cardinality` operate on literals.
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

                bound == n.toLong() - 1L -> Rewrite(listOf(Clause(IntArray(n) { Lit.negate(literals[it]) })))

                else -> Rewrite(listOf(Cardinality(literals, min = 0, max = bound.toInt())))
            }

            PbOp.GE -> when {
                // #true ≥ 0 always holds
                bound <= 0 -> Rewrite(emptyList())

                // infeasible
                bound > n -> Unchanged

                bound == 1L -> Rewrite(listOf(Clause(literals)))

                else -> Rewrite(listOf(Cardinality(literals, min = bound.toInt(), max = n)))
            }

            PbOp.EQ -> when {
                bound !in 0..n.toLong() -> Unchanged // infeasible
                n == 1 && bound == 1L -> Rewrite(listOf(Clause(literals)))
                n == 1 && bound == 0L -> Rewrite(listOf(Clause(intArrayOf(Lit.negate(literals[0])))))
                else -> Rewrite(listOf(Cardinality(literals, min = bound.toInt(), max = bound.toInt())))
            }
        }
    }

    // The factor *is* its own exact linear row over its Boolean literals, read by presolve with no
    // allocation.
    override val relation: LinearOp = op.toLinearOp()

    /** Comparison of the weighted literal sum with its exact right-hand side. */
    val op: PbOp get() = relation.toPbOp()
    override val size: Int get() = literals.size
    override fun ref(k: Int): Int = Term.ofLit(literals[k])
    override val isIntegerOnly: Boolean get() = false

    // The row already belongs to this factor. Form readers need only a temporary view of it.
    override val linearForm: LinearForm
        get() = authoredTerms?.form(this) ?: LinearForm.Conjunction(listOf(this))
}

@InternalKlauseApi
fun PbOp.toLinearOp(): LinearOp = when (this) {
    PbOp.LE -> LinearOp.LE
    PbOp.GE -> LinearOp.GE
    PbOp.EQ -> LinearOp.EQ
}

@InternalKlauseApi
fun LinearOp.toPbOp(): PbOp = when (this) {
    LinearOp.LE -> PbOp.LE
    LinearOp.GE -> PbOp.GE
    LinearOp.EQ -> PbOp.EQ
    LinearOp.NE -> error("a pseudo-Boolean row has no excluded point")
}
