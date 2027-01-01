package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.finiteIntegers
import com.eignex.klause.util.numeric.ceilDivOrNull
import com.eignex.klause.util.numeric.floorDivOrNull
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact

private class WideIntegerReconstruction : ArithmeticException("reconstructed integer exceeds Long")

// Only an assignment that breaks the eliminated equality divides unevenly.
@InternalKlauseApi
class NonIntegralReconstruction :
    IllegalArgumentException("affine reconstruction requires an integral source value")

private fun BigInt.toRebuiltLong(): Long {
    if (!fitsLong()) throw WideIntegerReconstruction()
    return toLongExact()
}

// One step of recovering an eliminated column, stated as data rather than a closure so each lane can
// evaluate it over its own witness representation (the finite lane's `Sample`, an open route's
// arbitrary-precision assignment), which lets a column-eliminating pass run before either lane exists.
// Each step reads values recovered so far and writes at most one variable; the producer emits an order in
// which every read is already recovered. Boolean and integer steps share one list so that order is stated
// once. Steps name pre-elimination columns; neither namespace is renumbered, and Booleans appended by
// binary substitution are read before the witness adapter truncates them.
@InternalKlauseApi
sealed interface RebuildStep {

    // A merged variable takes its representative literal's value.
    @InternalKlauseApi
    class CopyLiteral(val variable: Int, val source: Int) : RebuildStep

    @InternalKlauseApi
    class IntegerFromLiteral(val variable: Int, val literal: Int) : RebuildStep

    // Truth of the defining integer comparison, before clause polarity.
    @InternalKlauseApi
    class ComparisonValue(val variable: Int, val intVar: Int, val op: LinearOp, val bound: Long) : RebuildStep

    // Resolution form: the polarity satisfying the first clause no other literal satisfies, else false.
    @InternalKlauseApi
    class SatisfyClauses(val variable: Int, val clauses: List<IntArray>) : RebuildStep

    // Blocked-clause form: forcing the blocking literal repairs the clause without falsifying any clause
    // holding the opposite literal.
    @InternalKlauseApi
    class RepairClause(val clause: IntArray, val literal: Int) : RebuildStep

    // `(constTerm + Σ termCoeffs·termVars) / divisor`, rebuilding a column an equality defined. `divisor` is 1
    // for a unit pivot and the pivot coefficient for a residue-class doubleton, where the division is exact.
    // Coefficients are `Long` in every lane but values are not, which is why this is a record.
    @InternalKlauseApi
    class AffineValue(
        val variable: Int,
        val constTerm: Long,
        val termVars: IntArray,
        val termCoeffs: LongArray,
        val divisor: Long,
    ) : RebuildStep

    // Projection form: a column free in the direction that relaxes its one (now removed) row is recovered as
    // `(constTerm + Σ termCoeffs·termVars) / divisor` rounded toward the satisfying side (floor when
    // `roundDown`), then held inside `clamp`, the column's other closed side or null when that is open too.
    @InternalKlauseApi
    class QuotientValue(
        val variable: Int,
        val constTerm: Long,
        val termVars: IntArray,
        val termCoeffs: LongArray,
        val divisor: Long,
        val roundDown: Boolean,
        val clamp: Long?,
    ) : RebuildStep

    // Numerical binary64 recovery for an eliminated real column:
    // `((constTerm + Σ termCoeffs·val(termRefs)) / divisor).coerceIn(clampLower, clampUpper)`.
    @InternalKlauseApi
    class RealAffineValue(
        val variable: Int,
        val constTerm: Double,
        val termRefs: IntArray,
        val termCoeffs: DoubleArray,
        val divisor: Double,
        val clampLower: Double = Double.NEGATIVE_INFINITY,
        val clampUpper: Double = Double.POSITIVE_INFINITY,
    ) : RebuildStep
}

// The Boolean column this step writes, or -1.
@InternalKlauseApi
val RebuildStep.writtenBool: Int get() = when (this) {
    is RebuildStep.CopyLiteral -> variable
    is RebuildStep.ComparisonValue -> variable
    is RebuildStep.SatisfyClauses -> variable
    is RebuildStep.RepairClause -> Lit.variable(literal)
    is RebuildStep.IntegerFromLiteral, is RebuildStep.AffineValue, is RebuildStep.QuotientValue,
    is RebuildStep.RealAffineValue, -> -1
}

// The integer column this step writes, or -1.
@InternalKlauseApi
val RebuildStep.writtenInt: Int get() = when (this) {
    is RebuildStep.IntegerFromLiteral -> variable
    is RebuildStep.AffineValue -> variable
    is RebuildStep.QuotientValue -> variable
    is RebuildStep.CopyLiteral, is RebuildStep.ComparisonValue, is RebuildStep.SatisfyClauses,
    is RebuildStep.RepairClause, is RebuildStep.RealAffineValue, -> -1
}

// Every other column this step reads.
@InternalKlauseApi
inline fun RebuildStep.forEachRead(bool: (Int) -> Unit, int: (Int) -> Unit) {
    forEachRead(bool, int) {}
}

@InternalKlauseApi
inline fun RebuildStep.forEachRead(bool: (Int) -> Unit, int: (Int) -> Unit, real: (Int) -> Unit) {
    when (this) {
        is RebuildStep.CopyLiteral -> bool(Lit.variable(source))
        is RebuildStep.IntegerFromLiteral -> bool(Lit.variable(literal))
        is RebuildStep.ComparisonValue -> int(intVar)
        is RebuildStep.SatisfyClauses ->
            for (clause in clauses) for (l in clause) if (Lit.variable(l) != variable) bool(Lit.variable(l))
        is RebuildStep.RepairClause ->
            for (l in clause) if (Lit.variable(l) != Lit.variable(literal)) bool(Lit.variable(l))
        is RebuildStep.AffineValue -> for (v in termVars) int(v)
        is RebuildStep.QuotientValue -> for (v in termVars) int(v)
        is RebuildStep.RealAffineValue -> for (ref in termRefs) {
            when {
                Term.isBool(ref) -> bool(Lit.variable(Term.lit(ref)))
                Term.isInt(ref) -> int(Term.intVar(ref))
                else -> real(Term.realVar(ref))
            }
        }
    }
}

// Immutable and lane-neutral, in recovery order. The witness adapter truncates appended coordinates
// after all steps have read them.
@InternalKlauseApi
class SourceRebuilds private constructor(
    val steps: List<RebuildStep>,
    val sourceBoolVars: Int?,
    val sourceIntVars: Int?,
    val sourceRealVars: Int?,
    @Suppress("UNUSED_PARAMETER") owned: Boolean,
) {
    constructor(
        steps: List<RebuildStep>,
        sourceBoolVars: Int? = null,
        sourceIntVars: Int? = null,
        sourceRealVars: Int? = null,
    ) : this(copySteps(steps), sourceBoolVars, sourceIntVars, sourceRealVars, owned = true)

    init {
        require(sourceBoolVars == null || sourceBoolVars >= 0)
        require(sourceIntVars == null || sourceIntVars >= 0)
        require(sourceRealVars == null || sourceRealVars >= 0)
    }

    val isEmpty: Boolean get() = steps.isEmpty() && sourceBoolVars == null && sourceIntVars == null &&
        sourceRealVars == null

    val touchesInts: Boolean get() = steps.any { it.writtenInt >= 0 || it is RebuildStep.ComparisonValue }

    val touchesReals: Boolean get() = steps.any { it is RebuildStep.RealAffineValue }

    // Lifts a reduced recession direction asymptotically through linear and clamped elimination steps,
    // scaling the lifted ray by the least common denominator of its integer entries so every integer
    // column takes a whole step. Real elimination steps run strictly in binary64 (no exact rational
    // arithmetic in numerical mode); one-sided clamps zero out movement into the finite bound, two-sided
    // finite bounds require zero movement along the ray, and Boolean-comparison steps reject rays that
    // move their tested integer.
    fun liftDirection(
        realDirection: List<BigFraction>,
        intDirection: List<BigFraction> = emptyList(),
        numSourceReals: Int = sourceRealVars ?: realDirection.size,
        numSourceInts: Int = sourceIntVars ?: intDirection.size,
    ): Pair<List<BigFraction>, List<BigFraction>>? {
        val reals = DoubleArray(maxOf(numSourceReals, realDirection.size)) { i ->
            if (i < realDirection.size) {
                val d = realDirection[i].toDouble()
                if (!d.isFinite()) return null
                d
            } else {
                0.0
            }
        }
        val ints = Array(maxOf(numSourceInts, intDirection.size)) { i ->
            if (i < intDirection.size) intDirection[i] else BigFraction.ZERO
        }
        for (step in steps) {
            when (step) {
                is RebuildStep.RealAffineValue -> {
                    if (!step.divisor.isFinite() || step.divisor == 0.0) return null
                    var numerator = 0.0
                    for (k in step.termRefs.indices) {
                        val ref = step.termRefs[k]
                        val dirVal = when {
                            Term.isBool(ref) -> 0.0
                            Term.isInt(ref) -> {
                                val v = Term.intVar(ref)
                                if (v < ints.size) ints[v].toDouble() else 0.0
                            }
                            else -> {
                                val r = Term.realVar(ref)
                                if (r < reals.size) reals[r] else 0.0
                            }
                        }
                        if (!dirVal.isFinite()) return null
                        numerator += step.termCoeffs[k] * dirVal
                    }
                    val raw = numerator / step.divisor
                    if (!raw.isFinite()) return null
                    val loFinite = step.clampLower.isFinite()
                    val hiFinite = step.clampUpper.isFinite()
                    val lifted = when {
                        loFinite && hiFinite -> if (raw == 0.0) 0.0 else return null
                        loFinite -> if (raw < 0.0) 0.0 else raw
                        hiFinite -> if (raw > 0.0) 0.0 else raw
                        else -> raw
                    }
                    if (step.variable in reals.indices) reals[step.variable] = MatrixColumns.normalizeZero(lifted)
                }
                is RebuildStep.AffineValue -> {
                    val raw = quotientDirection(step.termVars, step.termCoeffs, step.divisor, ints) ?: return null
                    if (step.variable in ints.indices) ints[step.variable] = raw
                }
                is RebuildStep.QuotientValue -> {
                    val raw = quotientDirection(step.termVars, step.termCoeffs, step.divisor, ints) ?: return null
                    val lifted = when {
                        step.clamp == null -> raw
                        step.roundDown -> if (raw.signum() > 0) BigFraction.ZERO else raw
                        else -> if (raw.signum() < 0) BigFraction.ZERO else raw
                    }
                    if (step.variable in ints.indices) ints[step.variable] = lifted
                }
                is RebuildStep.IntegerFromLiteral -> {
                    if (step.variable in ints.indices) ints[step.variable] = BigFraction.ZERO
                }
                is RebuildStep.ComparisonValue -> {
                    if (step.intVar in ints.indices && !ints[step.intVar].isZero) return null
                }
                is RebuildStep.CopyLiteral, is RebuildStep.SatisfyClauses, is RebuildStep.RepairClause -> Unit
            }
        }
        return clearIntegerDenominators(reals, ints, numSourceReals, numSourceInts)
    }

    private fun clearIntegerDenominators(
        reals: DoubleArray,
        ints: Array<BigFraction>,
        numSourceReals: Int,
        numSourceInts: Int,
    ): Pair<List<BigFraction>, List<BigFraction>>? {
        var scale = BIG_ONE
        for (i in 0 until numSourceInts) {
            val den = ints[i].den
            if (den != BIG_ONE) scale = scale.lcm(den)
        }
        val liftedReals = List(numSourceReals) { i -> BigFraction.ofDouble(reals[i]) ?: return null }
        val liftedInts = List(numSourceInts) { ints[it] }
        if (scale == BIG_ONE) return liftedReals to liftedInts
        val factor = BigFraction.ofInteger(scale)
        return liftedReals.map { it * factor } to liftedInts.map { it * factor }
    }

    private fun quotientDirection(
        vars: IntArray,
        coeffs: LongArray,
        divisor: Long,
        ints: Array<BigFraction>,
    ): BigFraction? {
        if (divisor == 0L) return null
        var numerator = BigFraction.ZERO
        for (k in vars.indices) {
            val direction = if (vars[k] < ints.size) ints[vars[k]] else BigFraction.ZERO
            numerator += BigFraction.ofLong(coeffs[k]) * direction
        }
        return numerator * BigFraction.ofLong(divisor).reciprocal()
    }

    fun rebuildInto(
        bools: BooleanArray,
        ints: LongArray,
        reals: DoubleArray? = null,
        skipReals: Boolean = false,
    ) = rebuildSteps(
        bools, reals, skipReals,
        store = { v, value -> ints[v] = value },
        compare = { v, bound -> ints[v].compareTo(bound) },
        affine = { step -> ints[step.variable] = affineValue(step) { bigIntOf(ints[it]) }.toRebuiltLong() },
        quotient = { step -> ints[step.variable] = quotientValue(step, ints) },
        intAsDouble = { ints[it].toDouble() },
    )

    fun rebuildInto(
        bools: BooleanArray,
        ints: Array<BigInt>,
        reals: DoubleArray? = null,
        skipReals: Boolean = false,
    ) = rebuildSteps(
        bools, reals, skipReals,
        store = { v, value -> ints[v] = bigIntOf(value) },
        compare = { v, bound -> ints[v].compareTo(bigIntOf(bound)) },
        affine = { step -> ints[step.variable] = affineValue(step) { ints[it] } },
        quotient = { step -> ints[step.variable] = exactQuotientValue(step) { ints[it] } },
        intAsDouble = { ints[it].toDouble() },
    )

    @Suppress("LongParameterList")
    private inline fun rebuildSteps(
        bools: BooleanArray,
        reals: DoubleArray?,
        skipReals: Boolean,
        store: (v: Int, value: Long) -> Unit,
        compare: (v: Int, bound: Long) -> Int,
        affine: (RebuildStep.AffineValue) -> Unit,
        quotient: (RebuildStep.QuotientValue) -> Unit,
        intAsDouble: (Int) -> Double,
    ) {
        for (step in steps) {
            when (step) {
                is RebuildStep.IntegerFromLiteral ->
                    store(step.variable, if (Lit.evaluate(step.literal, bools[Lit.variable(step.literal)])) 1L else 0L)
                is RebuildStep.ComparisonValue ->
                    bools[step.variable] = step.op.holds(compare(step.intVar, step.bound))
                is RebuildStep.AffineValue -> affine(step)
                is RebuildStep.QuotientValue -> quotient(step)
                is RebuildStep.RealAffineValue -> if (!skipReals) {
                    val target = requireNotNull(reals) { "real reconstruction requires real coordinates" }
                    target[step.variable] = realAffineValue(step, bools, target, intAsDouble)
                }
                else -> rebuildBool(step, bools)
            }
        }
    }

    private inline fun realAffineValue(
        step: RebuildStep.RealAffineValue,
        bools: BooleanArray,
        reals: DoubleArray,
        intAsDouble: (Int) -> Double,
    ): Double {
        var numerator = step.constTerm
        val refs = step.termRefs
        val coeffs = step.termCoeffs
        for (k in refs.indices) {
            val ref = refs[k]
            val value = when {
                Term.isBool(ref) -> if (Lit.evaluate(Term.lit(ref), bools[Lit.variable(Term.lit(ref))])) 1.0 else 0.0
                Term.isInt(ref) -> intAsDouble(Term.intVar(ref))
                else -> reals[Term.realVar(ref)]
            }
            numerator += coeffs[k] * value
        }
        val raw = numerator / step.divisor
        val clamped = raw.coerceIn(step.clampLower, step.clampUpper)
        return MatrixColumns.normalizeZero(clamped)
    }

    private fun quotientValue(step: RebuildStep.QuotientValue, ints: LongArray): Long {
        try {
            var n = step.constTerm
            for (k in step.termVars.indices) n = addExact(n, mulExact(step.termCoeffs[k], ints[step.termVars[k]]))
            val value = if (step.roundDown) floorDivOrNull(n, step.divisor) else ceilDivOrNull(n, step.divisor)
            if (value != null) {
                val clamp = step.clamp ?: return value
                return if (step.roundDown) minOf(value, clamp) else maxOf(value, clamp)
            }
        } catch (_: CheckedLongOverflowException) {
            // A wide numerator can round or clamp to a representable coordinate.
        }
        return exactQuotientValue(step) { bigIntOf(ints[it]) }.toRebuiltLong()
    }

    private inline fun exactNumerator(
        constTerm: Long,
        termVars: IntArray,
        termCoeffs: LongArray,
        valueAt: (Int) -> BigInt,
    ): BigInt {
        var numerator = bigIntOf(constTerm)
        for (k in termVars.indices) numerator += valueAt(termVars[k]) * bigIntOf(termCoeffs[k])
        return numerator
    }

    private fun exactQuotientValue(step: RebuildStep.QuotientValue, valueAt: (Int) -> BigInt): BigInt {
        val n = exactNumerator(step.constTerm, step.termVars, step.termCoeffs, valueAt)
        val d = bigIntOf(step.divisor)
        val value = if (step.roundDown) floorDiv(n, d) else ceilDiv(n, d)
        val clamp = step.clamp?.let { bigIntOf(it) } ?: return value
        return if ((step.roundDown && value > clamp) || (!step.roundDown && value < clamp)) clamp else value
    }

    private inline fun affineValue(step: RebuildStep.AffineValue, value: (Int) -> BigInt): BigInt {
        val numerator = exactNumerator(step.constTerm, step.termVars, step.termCoeffs, value)
        val divisor = bigIntOf(step.divisor)
        val result = numerator / divisor
        if (result * divisor != numerator) throw NonIntegralReconstruction()
        return result
    }

    fun rebuildInto(bools: BooleanArray) {
        for (step in steps) rebuildBool(step, bools)
    }

    private fun rebuildBool(step: RebuildStep, bools: BooleanArray) {
        when (step) {
            is RebuildStep.CopyLiteral ->
                bools[step.variable] = Lit.evaluate(step.source, bools[Lit.variable(step.source)])

            is RebuildStep.SatisfyClauses -> {
                val v = step.variable
                val open = step.clauses.firstOrNull { !satisfied(it, bools, ignoring = v) }
                bools[v] = open?.firstOrNull { Lit.variable(it) == v }?.let(Lit::isPositive) ?: false
            }

            is RebuildStep.RepairClause ->
                if (!satisfied(step.clause, bools)) {
                    bools[Lit.variable(step.literal)] = Lit.isPositive(step.literal)
                }

            // Recovered by the value evaluators, which alone know the width to compute it at.
            is RebuildStep.AffineValue, is RebuildStep.QuotientValue, is RebuildStep.RealAffineValue -> Unit

            is RebuildStep.ComparisonValue, is RebuildStep.IntegerFromLiteral ->
                error("literal and comparison reconstruction requires integer coordinates")
        }
    }

    private fun satisfied(clause: IntArray, bools: BooleanArray, ignoring: Int = -1): Boolean = clause.any {
        val v = Lit.variable(it)
        v != ignoring && Lit.evaluate(it, bools[v])
    }

    @InternalKlauseApi
    companion object {
        val NONE = SourceRebuilds(emptyList(), null, null, null, owned = true)

        private fun copySteps(steps: List<RebuildStep>): List<RebuildStep> = steps.map { step ->
            when (step) {
                is RebuildStep.CopyLiteral, is RebuildStep.IntegerFromLiteral, is RebuildStep.ComparisonValue -> step
                is RebuildStep.SatisfyClauses ->
                    RebuildStep.SatisfyClauses(step.variable, step.clauses.map { it.copyOf() })
                is RebuildStep.RepairClause -> RebuildStep.RepairClause(step.clause.copyOf(), step.literal)
                is RebuildStep.AffineValue -> {
                    require(step.divisor != 0L && step.termVars.size == step.termCoeffs.size)
                    RebuildStep.AffineValue(
                        step.variable, step.constTerm, step.termVars.copyOf(), step.termCoeffs.copyOf(), step.divisor,
                    )
                }
                is RebuildStep.QuotientValue -> {
                    require(step.divisor != 0L && step.termVars.size == step.termCoeffs.size)
                    RebuildStep.QuotientValue(
                        step.variable, step.constTerm, step.termVars.copyOf(), step.termCoeffs.copyOf(),
                        step.divisor, step.roundDown, step.clamp,
                    )
                }
                is RebuildStep.RealAffineValue -> {
                    require(step.divisor.isFinite() && step.divisor != 0.0)
                    require(step.termRefs.size == step.termCoeffs.size)
                    RebuildStep.RealAffineValue(
                        step.variable, step.constTerm, step.termRefs.copyOf(), step.termCoeffs.copyOf(),
                        step.divisor, step.clampLower, step.clampUpper,
                    )
                }
            }
        }

        // `passes` in run order. Recovery runs the other way round: the last pass's columns are recovered
        // first and every earlier pass's steps then read them. Taking the whole sequence keeps that reversal
        // in one place.
        fun compose(passes: List<SourceRebuilds>): SourceRebuilds {
            val steps = passes.asReversed().flatMap { it.steps }
            val sourceBoolVars = passes.firstNotNullOfOrNull { it.sourceBoolVars }
            val sourceIntVars = passes.firstNotNullOfOrNull { it.sourceIntVars }
            val sourceRealVars = passes.firstNotNullOfOrNull { it.sourceRealVars }
            return if (steps.isEmpty() && sourceBoolVars == null && sourceIntVars == null && sourceRealVars == null) {
                NONE
            } else SourceRebuilds(steps, sourceBoolVars, sourceIntVars, sourceRealVars, owned = true)
        }
    }
}

// Null when it recovers nothing. The lane owns this adapter so `SourceRebuilds` names no witness type.
@InternalKlauseApi
fun SourceRebuilds.asSampleLift(): ((Sample) -> Sample)? = if (isEmpty) {
    null
} else {
    lift@{ original ->
        // A discrete-only leaf sample carries no real array yet; recover only its Booleans and integers.
        val hasRealCoordinates = original.numRealVars > 0 || original.exactReals != null ||
            original.algebraicReals != null || original.symbolicReals != null
        val targetReals = if (hasRealCoordinates) (sourceRealVars ?: original.numRealVars) else 0
        if (hasRealCoordinates) {
            require(targetReals <= original.numRealVars) {
                "reconstruction cannot extend the reduced real namespace"
            }
        }
        val truncateReals = hasRealCoordinates && targetReals != original.numRealVars
        var bools = original.bools
        val sourceBools = sourceBoolVars ?: bools.size
        require(sourceBools <= bools.size) { "reconstruction cannot extend the reduced Boolean namespace" }
        val sourceInts = sourceIntVars ?: original.numIntVars
        require(sourceInts <= original.numIntVars) { "reconstruction cannot extend the reduced integer namespace" }
        val sourceBoolsEqual = sourceBools == bools.size
        val reals = if (touchesReals && hasRealCoordinates) original.reals.copyOf() else null
        fun updatedExactReals(rebuilt: DoubleArray?): List<BigFraction>? {
            val baseExact = original.exactReals ?: return null
            if (rebuilt == null) return if (truncateReals) baseExact.take(targetReals) else baseExact
            val updated = baseExact.toMutableList()
            for (step in steps) {
                if (step is RebuildStep.RealAffineValue && step.variable in updated.indices) {
                    // Nonfinite overflow drops exact authority so verification rejects the witness cleanly.
                    val exact = BigFraction.ofDouble(rebuilt[step.variable]) ?: return null
                    updated[step.variable] = exact
                }
            }
            return if (truncateReals) updated.take(targetReals) else updated
        }
        val truncateExact = reals == null && truncateReals
        fun assemble(
            outBools: BooleanArray,
            outInts: LongArray,
            outExactInts: List<BigInt>? = null,
        ): Sample = original.copy(
            bools = outBools,
            ints = outInts,
            reals = when {
                reals != null -> if (truncateReals) reals.copyOf(targetReals) else reals
                truncateReals -> original.reals.copyOf(targetReals)
                else -> original.reals
            },
            exactInts = outExactInts ?: original.exactInts,
            exactReals = when {
                reals != null -> updatedExactReals(reals)
                truncateReals -> original.exactReals?.take(targetReals)
                else -> original.exactReals
            },
            algebraicReals = if (truncateExact) original.algebraicReals?.take(targetReals) else original.algebraicReals,
            symbolicReals = if (truncateExact) original.symbolicReals?.take(targetReals) else original.symbolicReals,
        )
        val exact = original.exactInts
        if (exact == null) {
            val ints = original.ints
            try {
                rebuildInto(bools, ints, reals, skipReals = !hasRealCoordinates)
                val outBools = if (sourceBoolsEqual) bools else bools.copyOf(sourceBools)
                val outInts = if (sourceInts == ints.size) ints else ints.copyOf(sourceInts)
                return@lift assemble(outBools, outInts)
            } catch (_: WideIntegerReconstruction) {
                // Earlier steps may have run before a value exceeded the finite representation.
                bools = original.bools
                if (reals != null) original.reals.copyInto(reals)
            }
        }
        val ints = exact?.toTypedArray() ?: Array(original.numIntVars, original::exactIntValue)
        rebuildInto(bools, ints, reals, skipReals = !hasRealCoordinates)
        val outBools = if (sourceBoolsEqual) bools else bools.copyOf(sourceBools)
        val outExactInts = ints.asList().take(sourceInts)
        assemble(outBools, finiteIntegers(outExactInts), outExactInts)
    }
}
