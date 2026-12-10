package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.ReifiedFactor
import com.eignex.klause.factor.bool.internals.ExactBooleanSum
import com.eignex.klause.factor.bool.internals.PseudoBooleanTerms
import com.eignex.klause.factor.bool.internals.coalescePbTerms
import com.eignex.klause.factor.bool.internals.pseudoBooleanKey
import com.eignex.klause.factor.sortedLitVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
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
import com.eignex.klause.ir.comparisonSet
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.singleRelation
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BigInt

/**
 * `auxBoolVar ↔ (Σ weights(i)·literals(i) ⟨op⟩ bound)`. Terms pair [constants] with [literals],
 * retaining exact integral coefficients and the right-hand side in both reification directions.
 */
class ReifiedPseudoBoolean private constructor(
    override val auxBoolVar: Int,
    private val terms: PseudoBooleanTerms,
    op: PbOp,
) : ReifiedFactor, LinearRow {

    /** Sorted Boolean literals with like polarities coalesced by summing weights. */
    val literals: IntArray = terms.literals
    override val constants: IntegralConstants = terms.constants
    internal val sourceLiterals: IntArray get() = terms.sourceLiterals
    internal val sourceConstants: IntegralConstants get() = terms.sourceConstants
    private val longWeights: LongArray? = (constants as? IntegerConstants)?.coeffs
    private val exactBody by lazy { ExactBooleanSum(constants, this.literals) }

    /** Coefficients and bound with 64-bit constants, or null when any declared constant is wider. */
    val integerConstants: IntegerConstants? get() = constants as? IntegerConstants

    /** Coefficients for a row whose declared constants fit [Long]. */
    val weights: LongArray get() =
        requireNotNull(longWeights) { "pseudo-Boolean coefficients require exact arithmetic" }

    override val bound: Long get() =
        requireNotNull(integerConstants) { "pseudo-Boolean bound requires exact arithmetic" }.bound

    /** Retain a reified weighted-literal relation with signed-word constants. */
    constructor(auxBoolVar: Int, weights: LongArray, literals: IntArray, op: PbOp, bound: Long) :
        this(auxBoolVar, coalescePbTerms(literals, weights, bound), op)

    /** Retain a reified weighted-literal relation with arbitrary-width integral constants. */
    constructor(auxBoolVar: Int, weights: Array<BigInt>, literals: IntArray, op: PbOp, bound: BigInt) :
        this(auxBoolVar, coalescePbTerms(literals, weights, bound), op)

    init {
        require(literals.none { Lit.variable(it) == auxBoolVar }) {
            "reified pseudo-Boolean auxiliary variable $auxBoolVar occurs in its body"
        }
    }

    override val size: Int get() = literals.size
    override fun ref(k: Int): Int = Term.ofLit(literals[k])
    override val activator: Int get() = auxBoolVar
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
    override val isIntegerOnly: Boolean get() = false
    override val linearForm: LinearForm = terms.form(this)

    override val variables: VarList = BoolVars(intArrayOf(auxBoolVar) + literals.sortedLitVars())

    override fun remap(mapping: VarRemap): Factor =
        ReifiedPseudoBoolean(mapping.bool(auxBoolVar), terms.remap(mapping, longWeights), op)

    /** `PseudoBoolean.structuralKey` plus the reifying [auxBoolVar]; the distinct factor kind keeps it
     *  disjoint from a bare pseudo-Boolean's key. */
    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.REIFIED_PSEUDO_BOOLEAN) { sink ->
        sink.boolVar(auxBoolVar)
        pseudoBooleanKey(sink, constants, literals, op)
    }

    override fun remapStructuralHash(mapping: VarRemap): Int {
        val mapped = terms.remap(mapping, longWeights)
        return hashRemappedKey(FactorKind.REIFIED_PSEUDO_BOOLEAN, mapping) { sink ->
            sink.boolVar(auxBoolVar)
            pseudoBooleanKey(sink, mapped.constants, mapped.literals, op)
        }
    }

    override fun holdsNow(state: LocalSearchState, factorId: Int): Boolean =
        exactBody.holds(exactBody.sum(state.assignment::boolValue), op)

    override fun residualNow(state: LocalSearchState, factorId: Int, softCap: Int): Int =
        exactBody.degree(exactBody.sum(state.assignment::boolValue), op, softCap)
}
