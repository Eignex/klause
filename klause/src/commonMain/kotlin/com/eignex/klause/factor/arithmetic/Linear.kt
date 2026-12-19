package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.coalesceLinearTerms
import com.eignex.klause.factor.coalesceRealTerms
import com.eignex.klause.factor.coalesceWideTerms
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.GuardedLinearRows
import com.eignex.klause.ir.IntVars
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.singleRelation
import com.eignex.klause.ir.singleStrict
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.propagation.NoPropagator
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/**
 * The single linear factor kind over Boolean, integer and real columns:
 * `Σ coeffs(i)·terms(i) ∈ rhs`, optionally activated by a Boolean literal in [Reification.IMPLIED]
 * or [Reification.EQUIVALENT] mode. Local search keeps the weighted sum of plain word-sized integer
 * rows as the factor's payload, updated incrementally by [Invariant.applyIntSet].
 */
class Linear private constructor(
    /** Canonical Boolean literal terms in ascending variable order. */
    val boolLits: IntArray,
    /** Integer variable terms in ascending order. */
    val vars: IntArray,
    /**
     * Real variable terms in ascending order. A row with any real term or binary64 storage is
     * LP-only: its propagator is [NoPropagator], and the LP relaxation and search leaf enforce it.
     */
    val realVars: IntArray,
    internal val storage: LinearStorage,
    /** Activation mode: unconditional, implied (`lit -> row`), or equivalent (`lit <-> row`). */
    val reification: Reification,
    /**
     * Activating Boolean literal ([Lit.NONE] for [Reification.NONE]; positive polarity for
     * [Reification.EQUIVALENT]).
     */
    val activatorLit: Int,
) : Factor, LinearRow, GuardedLinearRows {

    /** Activation mode of a [Linear] factor. */
    enum class Reification {
        /** Unconditional relation (`row`). */
        NONE,

        /** One-way implication (`activatorLit -> row`), unrestricted when the literal is false. */
        IMPLIED,

        /** Biconditional equivalence (`activatorLit <-> row`) in both directions. */
        EQUIVALENT,
    }

    /** Whether this factor is unconditional ([Reification.NONE]). */
    val isUnconditional: Boolean get() = reification == Reification.NONE

    /** Whether this factor is a one-way implication ([Reification.IMPLIED]). */
    val isImplied: Boolean get() = reification == Reification.IMPLIED

    /** Whether this factor is a biconditional reification ([Reification.EQUIVALENT]). */
    val isEquivalent: Boolean get() = reification == Reification.EQUIVALENT

    /** Whether the right-hand side is a two-sided ranged interval rather than a single comparison. */
    val isRange: Boolean get() = storage.isRange

    /** Whether the right-hand side is a single comparison (`<=`, `=`, or `!=`). */
    val isSingleComparison: Boolean get() = !storage.isRange

    /** Whether every term is an integer column (no Boolean or real terms). */
    override val isIntegerOnly: Boolean get() = boolLits.isEmpty() && realVars.isEmpty()

    /** Whether this factor is an unconditional, single-comparison integral row over integer columns alone. */
    val isPlainIntegerRow: Boolean get() = isUnconditional && isSingleComparison && isIntegerOnly && !hasRealStorage

    internal val isReifiedIntegerRow: Boolean
        get() = isEquivalent && isSingleComparison && isIntegerOnly && !hasRealStorage

    internal val isImpliedIntegerRow: Boolean
        get() = isImplied && isSingleComparison && isIntegerOnly && !hasRealStorage

    /** Whether coefficients and endpoints are stored in arbitrary-precision [BigInt] form. */
    val hasWideStorage: Boolean get() = storage is LinearStorage.Wide

    /** Whether coefficients and endpoints are stored in binary64 [Double] form. */
    val hasRealStorage: Boolean get() = storage is LinearStorage.Float64

    /** Total number of terms across Boolean, integer and real namespaces. */
    override val size: Int get() = boolLits.size + vars.size + realVars.size

    /** Tagged [Term] reference of term [k] (Boolean literals, then integer columns, then real columns). */
    override fun ref(k: Int): Int {
        val boolCount = boolLits.size
        if (k < boolCount) return Term.ofLit(boolLits[k])
        val intOffset = k - boolCount
        return if (intOffset < vars.size) {
            Term.ofIntVar(vars[intOffset])
        } else {
            Term.ofRealVar(realVars[intOffset - vars.size])
        }
    }

    /** Activating Boolean variable id, or [LinearRow.ALWAYS] when unconditional. */
    val activatorBoolVar: Int
        get() = if (activatorLit == Lit.NONE) LinearRow.ALWAYS else Lit.variable(activatorLit)

    /** Single comparison operator (`LE`, `EQ`, or `NE`), or `null` for a two-sided ranged interval. */
    val singleOp: LinearOp? get() = if (isRange) null else storage.accepted.singleRelation

    /** Single comparison operator (`LE`, `EQ`, or `NE`); fails on a two-sided ranged interval. */
    val op: LinearOp get() = storage.accepted.singleRelation

    override val relation: LinearOp get() = op

    override val activator: Int get() = if (isEquivalent) activatorBoolVar else LinearRow.ALWAYS

    /** Whether a single comparison excludes equality. */
    override val strict: Boolean get() = if (isRange) false else storage.accepted.singleStrict

    /**
     * The row's coefficients and right-hand side at the width that holds them exactly. For a ranged
     * interval, holds the upper-side endpoint; narrow through [integerConstants], [wideConstants] or
     * [realConstants] for single-comparison views. One-sided `≥` rows report negated constants.
     */
    override val constants: LinearConstants = storage.primaryConstants

    /** The row's 64-bit integer constants for a single comparison, or `null` for wide, real or ranged rows. */
    val integerConstants: IntegerConstants?
        get() = if (isRange) null else storage.primaryConstants as? IntegerConstants

    /** The row's 64-bit integer constants when [isPlainIntegerRow] holds, or `null` otherwise. */
    val plainIntegerConstants: IntegerConstants?
        get() = if (isPlainIntegerRow) storage.primaryConstants as? IntegerConstants else null

    /** The row's exact integer constants of any width for a single comparison, or `null` for real or ranged rows. */
    val integralConstants: IntegralConstants?
        get() = if (isRange) null else storage.primaryConstants as? IntegralConstants

    /** The row's over-64-bit constants for a single comparison, or `null` when it is not one. */
    val wideConstants: WideConstants?
        get() = if (isRange) null else storage.primaryConstants as? WideConstants

    /** The row's binary64 constants for a single comparison, or `null` for integral or ranged rows. */
    val realConstants: RealConstants?
        get() = if (isRange) null else storage.primaryConstants as? RealConstants

    internal val lowerDivisor: BigInt get() = storage.lowerDivisor
    internal val upperDivisor: BigInt get() = storage.upperDivisor

    internal val bigIntervalOrNull: LinearRowSet.Interval<BigInt>?
        get() = when (val s = storage) {
            is LinearStorage.Int64 -> if (s.accepted is LinearRowSet.Interval) s.toBigInterval() else null
            is LinearStorage.Wide -> s.intervalOrNull
            is LinearStorage.Float64 -> null
        }

    override val variables: VarList = if (boolLits.isEmpty() && realVars.isEmpty() && activatorLit == Lit.NONE) {
        IntVars(vars)
    } else {
        val boolVars = when {
            activatorLit == Lit.NONE && boolLits.isEmpty() -> emptyIntArray()
            activatorLit == Lit.NONE -> boolLits.litVars()
            boolLits.isEmpty() -> intArrayOf(Lit.variable(activatorLit))
            else -> boolLits.litVars(Lit.variable(activatorLit))
        }
        MixedVars(boundInts = vars, boolVars = boolVars, reals = realVars)
    }

    private val cachedForm: LinearForm.Conjunction by lazy {
        val rowActivator = if (isEquivalent) activatorBoolVar else LinearRow.ALWAYS
        buildLinearForm(boolLits, vars, realVars, storage, rowActivator)
    }

    override val linearForm: LinearForm.Conjunction?
        get() = if (isImplied) null else cachedForm

    internal val guardedForm: LinearForm.Conjunction?
        get() = if (isImplied) cachedForm else null

    override val guardedToleranceRows: List<LinearRow> get() = cachedForm.rowsForTolerance()

    internal fun toleranceRows(): List<LinearRow> = cachedForm.rowsForTolerance()

    private constructor(row: NormalizedExactRow) : this(
        row.boolLits, row.intVars, row.realVars, row.storage, row.reification, row.activatorLit,
    )

    /** `Σ coeffs(i) * vars(i) ⟨op⟩ bound`. Duplicate variables are coalesced by summing coefficients. */
    constructor(coeffs: IntArray, vars: IntArray, op: LinearOp, bound: Int) : this(
        coalesceLinearTerms(vars, coeffs).let {
            require(it.vars.isNotEmpty()) { "linear sum must have at least one term" }
            buildIntegralLongRow(it.vars, it.coeffs, op, bound.toLong(), Reification.NONE, Lit.NONE)
        },
    )

    /** `Long` form of the coalescing constructor, for constants beyond 32-bit range. */
    constructor(coeffs: LongArray, vars: IntArray, op: LinearOp, bound: Long) : this(
        coalesceLinearTerms(vars, coeffs).let {
            require(it.vars.isNotEmpty()) { "linear sum must have at least one term" }
            buildIntegralLongRow(it.vars, it.coeffs, op, bound, Reification.NONE, Lit.NONE)
        },
    )

    /**
     * Over-64-bit integer form: coefficients and/or bound beyond the [Long] range, carried exactly as
     * [BigInt]. The row propagates via [WideLinearPropagator] and emits outer-rounded LP rows when representable.
     */
    constructor(vars: IntArray, wideCoeffs: Array<BigInt>, op: LinearOp, wideBound: BigInt) : this(
        coalesceWideTerms(vars, wideCoeffs).let {
            require(it.vars.isNotEmpty()) { "linear sum must have at least one term" }
            buildIntegralWideRow(it.vars, it.coeffs, op, wideBound, Reification.NONE, Lit.NONE)
        },
    )

    /**
     * Binary64 mixed form with `Long` integer-side constants: `Σ intCoeffs(i)·intVars(i) +
     * Σ realCoeffs(j)·realVars(j) ⟨op⟩ bound`.
     */
    constructor(
        intCoeffs: LongArray,
        intVars: IntArray,
        realCoeffs: DoubleArray,
        realVars: IntArray,
        op: LinearOp,
        bound: Long,
    ) : this(
        intVars,
        DoubleArray(intCoeffs.size) { intCoeffs[it].toDouble() },
        realVars,
        realCoeffs,
        op,
        bound.toDouble(),
    )

    /**
     * Binary64 form with fractional coefficients and bound: `Σ intCoeffs(i)·intVars(i) +
     * Σ realCoeffs(j)·realVars(j) ⟨op⟩ bound`.
     */
    constructor(
        intVars: IntArray,
        intCoeffs: DoubleArray,
        realVars: IntArray,
        realCoeffs: DoubleArray,
        op: LinearOp,
        bound: Double,
        strict: Boolean = false,
    ) : this(
        buildFloatSingleComparison(
            emptyIntArray(), emptyDoubleArray(), intVars, intCoeffs, realVars, realCoeffs,
            op, bound, strict, Reification.NONE, Lit.NONE,
        ).also {
            require(it.intVars.isNotEmpty() || it.realVars.isNotEmpty()) { "linear sum must have at least one term" }
        },
    )

    internal fun emitKey(sink: KeySink, mapping: VarRemap? = null) {
        emitLinearKey(sink, boolLits, vars, realVars, storage, reification, activatorLit, mapping)
    }

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.LINEAR) { emitKey(it, null) }

    // Exact rows without Boolean terms hash directly under colour remappings without allocating or truncating ids.
    override fun remapStructuralHash(mapping: VarRemap): Int =
        if (storage !is LinearStorage.Float64 && boolLits.isEmpty()) {
            hashRemappedKey(FactorKind.LINEAR, mapping) { emitKey(it, mapping) }
        } else {
            remap(mapping).structuralKey().hashCode()
        }

    override fun remap(mapping: VarRemap): Linear =
        remapLinear(boolLits, vars, realVars, storage, reification, activatorLit, mapping)

    // `c·x ⟨=|≠⟩ c·y` keeps its tuple set under any uniform value relabeling; other linear rows do not.
    private fun isBinaryValueRelation(): Boolean {
        val c = plainIntegerConstants ?: return false
        return (op == LinearOp.EQ || op == LinearOp.NE) && c.bound == 0L &&
            vars.size == 2 && c.coeff(0) != 0L && c.coeff(0) == -c.coeff(1)
    }

    override fun isValueAnonymous(): Boolean = isBinaryValueRelation()

    // A value-anonymous factor names no value as a constant, so a relabeling maps it to itself.
    override fun remapValues(valueMap: (Long) -> Long): Factor? = if (isBinaryValueRelation()) this else null

    /** Factories for exact rational, ranged, implied and equivalent [Linear] rows. */
    companion object {
        internal fun fromNormalized(row: NormalizedExactRow): Linear = Linear(row)

        /**
         * Coalesce tagged Boolean, integer and real terms and clear rational denominators without
         * approximation. One-sided `>=` rows canonicalize to `<=`; integral strict bounds without
         * real columns normalize to closed integral thresholds.
         */
        fun exact(
            refs: IntArray,
            coefficients: List<BigFraction>,
            op: LinearOp,
            rhs: BigFraction,
            strict: Boolean = false,
            reification: Reification = Reification.NONE,
            activatorLit: Int = Lit.NONE,
        ): Linear = Linear(buildExactLinear(refs, coefficients, op, rhs, strict, reification, activatorLit))

        /**
         * Exact rational interval `lower ≤/< Σ coeffs·terms ≤/< upper` with optional per-side
         * source-tolerance divisors and optional [Reification.IMPLIED] activation.
         */
        fun exactInterval(
            refs: IntArray,
            coefficients: List<BigFraction>,
            lower: BigFraction?,
            upper: BigFraction?,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            sourceDivisors: Pair<BigInt, BigInt>? = null,
            reification: Reification = Reification.NONE,
            activatorLit: Int = Lit.NONE,
        ): Linear = Linear(
            buildExactIntervalRow(
                refs, coefficients, lower, upper, lowerStrict, upperStrict,
                sourceDivisors, reification, activatorLit, excluded = false,
            ),
        )

        /**
         * Binary64 comparison over optional Boolean, integer and real terms, with optional
         * [Reification.IMPLIED] or [Reification.EQUIVALENT] activation.
         */
        fun real(
            intVars: IntArray,
            intCoeffs: DoubleArray,
            realVars: IntArray,
            realCoeffs: DoubleArray,
            op: LinearOp,
            bound: Double,
            strict: Boolean = false,
            reification: Reification = Reification.NONE,
            activatorLit: Int = Lit.NONE,
            boolLits: IntArray = emptyIntArray(),
            boolCoeffs: DoubleArray = emptyDoubleArray(),
        ): Linear = Linear(
            buildFloatSingleComparison(
                boolLits, boolCoeffs, intVars, intCoeffs, realVars, realCoeffs,
                op, bound, strict, reification, activatorLit,
            ),
        )

        /**
         * Binary64 ranged interval `lower ≤/< Σ coeffs·terms ≤/< upper`, with optional
         * [Reification.IMPLIED] activation.
         */
        fun realInterval(
            intVars: IntArray,
            intCoeffs: DoubleArray,
            realVars: IntArray,
            realCoeffs: DoubleArray,
            lower: Double?,
            upper: Double?,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            reification: Reification = Reification.NONE,
            activatorLit: Int = Lit.NONE,
            boolLits: IntArray = emptyIntArray(),
            boolCoeffs: DoubleArray = emptyDoubleArray(),
        ): Linear = Linear(
            buildFloat64Row(
                coalesceRealTerms(boolLits, boolCoeffs),
                coalesceRealTerms(intVars, intCoeffs),
                coalesceRealTerms(realVars, realCoeffs),
                lower, upper, lowerStrict, upperStrict, excluded = false, reification, activatorLit,
            ),
        )

        /** Biconditional 32-bit integer row `activatorLit ↔ (Σ coeffs·vars ⟨op⟩ bound)`. */
        fun reified(activatorLit: Int, coeffs: IntArray, vars: IntArray, op: LinearOp, bound: Int): Linear =
            reified(activatorLit, LongArray(coeffs.size) { coeffs[it].toLong() }, vars, op, bound.toLong())

        /** Biconditional 64-bit integer row `activatorLit ↔ (Σ coeffs·vars ⟨op⟩ bound)`. */
        fun reified(activatorLit: Int, coeffs: LongArray, vars: IntArray, op: LinearOp, bound: Long): Linear {
            val terms = coalesceLinearTerms(vars, coeffs)
            return Linear(
                buildIntegralLongRow(terms.vars, terms.coeffs, op, bound, Reification.EQUIVALENT, activatorLit),
            )
        }

        /** Biconditional arbitrary-precision integer row `activatorLit ↔ (Σ wideCoeffs·vars ⟨op⟩ wideBound)`. */
        fun reified(
            activatorLit: Int,
            vars: IntArray,
            wideCoeffs: Array<BigInt>,
            op: LinearOp,
            wideBound: BigInt,
        ): Linear {
            val terms = coalesceWideTerms(vars, wideCoeffs)
            return Linear(
                buildIntegralWideRow(terms.vars, terms.coeffs, op, wideBound, Reification.EQUIVALENT, activatorLit),
            )
        }

        /** Biconditional binary64 row `activatorLit ↔ (Σ intCoeffs·intVars + Σ realCoeffs·realVars ⟨op⟩ bound)`. */
        fun reified(
            activatorLit: Int,
            intVars: IntArray,
            intCoeffs: DoubleArray,
            realVars: IntArray,
            realCoeffs: DoubleArray,
            op: LinearOp,
            bound: Double,
            strict: Boolean = false,
        ): Linear = real(
            intVars, intCoeffs, realVars, realCoeffs, op, bound, strict, Reification.EQUIVALENT, activatorLit,
        )

        /** One-way implied 64-bit integer row `activatorLit → (Σ coeffs·vars ⟨op⟩ bound)`. */
        fun implied(activatorLit: Int, coeffs: LongArray, vars: IntArray, op: LinearOp, bound: Long): Linear {
            val terms = coalesceLinearTerms(vars, coeffs)
            return Linear(buildIntegralLongRow(terms.vars, terms.coeffs, op, bound, Reification.IMPLIED, activatorLit))
        }

        private fun buildFloatSingleComparison(
            boolLits: IntArray,
            boolCoeffs: DoubleArray,
            intVars: IntArray,
            intCoeffs: DoubleArray,
            realVars: IntArray,
            realCoeffs: DoubleArray,
            op: LinearOp,
            bound: Double,
            strict: Boolean,
            reification: Reification,
            activatorLit: Int,
        ): NormalizedExactRow {
            require(!strict || op == LinearOp.LE || op == LinearOp.GE) { "strictness needs an inequality row" }
            val bTerms = coalesceRealTerms(boolLits, boolCoeffs)
            val iTerms = coalesceRealTerms(intVars, intCoeffs)
            val rTerms = coalesceRealTerms(realVars, realCoeffs)
            return when (op) {
                LinearOp.LE -> buildFloat64Row(
                    bTerms, iTerms, rTerms, null, bound, false, strict, false, reification, activatorLit,
                )
                LinearOp.GE -> buildFloat64Row(
                    bTerms, iTerms, rTerms, bound, null, strict, false, false, reification, activatorLit,
                )
                LinearOp.EQ -> buildFloat64Row(
                    bTerms, iTerms, rTerms, bound, bound, false, false, false, reification, activatorLit,
                )
                LinearOp.NE -> buildFloat64Row(
                    bTerms, iTerms, rTerms, bound, null, false, false, true, reification, activatorLit,
                )
            }
        }
    }
}

internal fun fitsInt32(coeffs: LongArray, bound: Long): Boolean =
    bound in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong() &&
        coeffs.all { it in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong() }

internal fun fitsInt32(values: LongArray): Boolean = values.all { it in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong() }
