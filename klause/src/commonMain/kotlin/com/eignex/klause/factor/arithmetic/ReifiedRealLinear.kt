package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RealTerms
import com.eignex.klause.factor.coalesceRealTerms
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.singleBound
import com.eignex.klause.ir.singleRelation
import com.eignex.klause.ir.singleStrict

/**
 * A reified real linear atom `aux ⟺ (Σ intCoeffs·vars + Σ realCoeffs·realVars ⟨op⟩ bound)`. [aux] is an
 * ordinary search Boolean; the finite CP projection is inert and local search scores the atom heuristically.
 *
 * The LP relaxation emits the row while [aux] is pinned true, its strict complement while pinned false, and
 * nothing while unpinned; every leaf pins every Boolean, so leaf feasibility enforces the equivalence. Each
 * emitted row carries the activating literal, so an infeasibility certificate that uses it cites the literal.
 *
 * [op] is [LinearOp.LE] or [LinearOp.GE]; an equality atom is two of these conjoined by the caller, since its
 * complement is a disjunction.
 */
class ReifiedRealLinear private constructor(
    /** The reifying Boolean variable. */
    val aux: Int,
    private val intTerms: RealTerms,
    private val realTerms: RealTerms,
    op: LinearOp,
    bound: Double,
    strict: Boolean = false,
) : Factor {

    private val accepted = LinearRowSet.comparison(op, bound, strict)

    /** [LinearOp.LE] or [LinearOp.GE]. */
    val op: LinearOp get() = accepted.singleRelation

    /** Right-hand side. */
    val bound: Double get() = accepted.singleBound

    /** Strict inequality (< or >). */
    val strict: Boolean get() = accepted.singleStrict

    /** Integer CP variable ids of the row's integer terms. */
    val vars: IntArray get() = intTerms.vars

    /** Integer-term coefficients in binary64, aligned with [vars]. */
    val intCoeffs: DoubleArray = intTerms.coeffs.toDoubleArray()

    /** LP-only real variable ids of the row's continuous terms, possibly empty for a real-valued int row. */
    val realVars: IntArray get() = realTerms.vars

    /** Real-term coefficients in binary64, aligned with [realVars]. */
    val realCoeffs: DoubleArray = realTerms.coeffs.toDoubleArray()

    constructor(
        aux: Int,
        vars: IntArray,
        intCoeffs: DoubleArray,
        realVars: IntArray,
        realCoeffs: DoubleArray,
        op: LinearOp,
        bound: Double,
        strict: Boolean = false,
    ) : this(aux, coalesceRealTerms(vars, intCoeffs), coalesceRealTerms(realVars, realCoeffs), op, bound, strict)

    init {
        require(op == LinearOp.LE || op == LinearOp.GE) { "reified real atom must be an inequality" }
    }

    internal val constants = RealConstants(intTerms.coeffs, realTerms.coeffs, bound, strict)

    override val linearForm: LinearForm = LinearForm.Conjunction(
        listOf(
            LinearRow.ofColumns(
                vars,
                realVars,
                constants,
                op,
                aux,
            ),
        ),
    )
    override val variables: VarList =
        MixedVars(boundInts = vars, boolVars = intArrayOf(aux), reals = realVars)

    override fun remap(mapping: VarRemap): Factor = ReifiedRealLinear(
        mapping.bool(aux),
        intTerms.remap(mapping.ints(vars)),
        realTerms.remap(mapping.reals(realVars)),
        op,
        bound,
        strict,
    )

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.REIFIED_REAL_LINEAR, ::buildKey)

    private fun buildKey(sink: KeySink) {
        sink.enum(op)
        sink.long(if (strict) 1L else 0L)
        sink.long(bound.toRawBits())
        sink.boolVar(aux)
        intTerms.emitKey(sink)
        realTerms.emitKey(sink)
    }
}
