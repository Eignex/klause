package com.eignex.klause.presolve

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.holds
import com.eignex.klause.solution.Sample
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact

private class WideIntegerReconstruction : ArithmeticException("reconstructed integer exceeds Long")

// Only an assignment that breaks the eliminated equality divides unevenly.
internal class NonIntegralReconstruction :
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
internal sealed interface RebuildStep {

    // A merged variable takes its representative literal's value.
    class CopyLiteral(val variable: Int, val source: Int) : RebuildStep

    class IntegerFromLiteral(val variable: Int, val literal: Int) : RebuildStep

    // Truth of the defining integer comparison, before clause polarity.
    class ComparisonValue(val variable: Int, val intVar: Int, val op: LinearOp, val bound: Long) : RebuildStep

    // Resolution form: the polarity satisfying the first clause no other literal satisfies, else false.
    class SatisfyClauses(val variable: Int, val clauses: List<IntArray>) : RebuildStep

    // Blocked-clause form: forcing the blocking literal repairs the clause without falsifying any clause
    // holding the opposite literal.
    class RepairClause(val clause: IntArray, val literal: Int) : RebuildStep

    // `(constTerm + Σ termCoeffs·termVars) / divisor`, rebuilding a column an equality defined. `divisor` is 1
    // for a unit pivot and the pivot coefficient for a residue-class doubleton, where the division is exact.
    // Coefficients are `Long` in every lane but values are not, which is why this is a record.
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
    class QuotientValue(
        val variable: Int,
        val constTerm: Long,
        val termVars: IntArray,
        val termCoeffs: LongArray,
        val divisor: Long,
        val roundDown: Boolean,
        val clamp: Long?,
    ) : RebuildStep

    // Numerical binary64 recovery for an eliminated real column, clamping to
    // `[clampLower - sampleBoundSlack, clampUpper + sampleBoundSlack]` on finite sides.
    @Suppress("LongParameterList")
    class RealAffineValue(
        val variable: Int,
        val constTerm: Double,
        val termRefs: IntArray,
        val termCoeffs: DoubleArray,
        val divisor: Double,
        val clampLower: Double = Double.NEGATIVE_INFINITY,
        val clampUpper: Double = Double.POSITIVE_INFINITY,
        val sampleBoundSlack: Double = 0.0,
    ) : RebuildStep
}

// The Boolean column this step writes, or -1.
internal val RebuildStep.writtenBool: Int get() = when (this) {
    is RebuildStep.CopyLiteral -> variable
    is RebuildStep.ComparisonValue -> variable
    is RebuildStep.SatisfyClauses -> variable
    is RebuildStep.RepairClause -> Lit.variable(literal)
    is RebuildStep.IntegerFromLiteral, is RebuildStep.AffineValue, is RebuildStep.QuotientValue,
    is RebuildStep.RealAffineValue, -> -1
}

// The integer column this step writes, or -1.
internal val RebuildStep.writtenInt: Int get() = when (this) {
    is RebuildStep.IntegerFromLiteral -> variable
    is RebuildStep.AffineValue -> variable
    is RebuildStep.QuotientValue -> variable
    is RebuildStep.CopyLiteral, is RebuildStep.ComparisonValue, is RebuildStep.SatisfyClauses,
    is RebuildStep.RepairClause, is RebuildStep.RealAffineValue, -> -1
}

// The real column this step writes, or -1.
internal val RebuildStep.writtenReal: Int get() = when (this) {
    is RebuildStep.RealAffineValue -> variable
    else -> -1
}

// Every other column this step reads.
internal inline fun RebuildStep.forEachRead(bool: (Int) -> Unit, int: (Int) -> Unit) {
    forEachRead(bool, int) {}
}

internal inline fun RebuildStep.forEachRead(bool: (Int) -> Unit, int: (Int) -> Unit, real: (Int) -> Unit) {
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
internal class SourceRebuilds(
    steps: List<RebuildStep>,
    val sourceBoolVars: Int? = null,
    val sourceIntVars: Int? = null,
    val sourceRealVars: Int? = null,
) {
    init {
        require(sourceBoolVars == null || sourceBoolVars >= 0)
        require(sourceIntVars == null || sourceIntVars >= 0)
        require(sourceRealVars == null || sourceRealVars >= 0)
    }

    internal val steps: List<RebuildStep> = steps.map { step ->
        when (step) {
            is RebuildStep.CopyLiteral -> RebuildStep.CopyLiteral(step.variable, step.source)
            is RebuildStep.IntegerFromLiteral -> RebuildStep.IntegerFromLiteral(step.variable, step.literal)
            is RebuildStep.ComparisonValue ->
                RebuildStep.ComparisonValue(step.variable, step.intVar, step.op, step.bound)
            is RebuildStep.SatisfyClauses -> RebuildStep.SatisfyClauses(step.variable, step.clauses.map { it.copyOf() })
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
                require(step.divisor.isFinite() && step.divisor != 0.0 && step.termRefs.size == step.termCoeffs.size)
                RebuildStep.RealAffineValue(
                    step.variable, step.constTerm, step.termRefs.copyOf(), step.termCoeffs.copyOf(),
                    step.divisor, step.clampLower, step.clampUpper, step.sampleBoundSlack,
                )
            }
        }
    }

    val isEmpty: Boolean get() = steps.isEmpty() && sourceBoolVars == null && sourceIntVars == null &&
        sourceRealVars == null

    val touchesInts: Boolean get() = steps.any {
        it is RebuildStep.AffineValue || it is RebuildStep.QuotientValue || it is RebuildStep.ComparisonValue ||
            it is RebuildStep.IntegerFromLiteral
    }

    val touchesReals: Boolean get() = steps.any { it is RebuildStep.RealAffineValue }

    // Lifts a reduced recession direction asymptotically through linear and clamped elimination steps.
    // Real elimination steps run strictly in binary64 (no exact rational arithmetic in numerical mode);
    // one-sided clamps zero out movement into the finite bound, two-sided finite bounds require zero
    // movement along the ray, and Boolean-comparison steps reject rays that move their tested integer.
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
                    val divisor = BigFraction.ofLong(step.divisor)
                    if (divisor.isZero) return null
                    var numerator = BigFraction.ZERO
                    for (k in step.termVars.indices) {
                        val v = step.termVars[k]
                        val dirVal = if (v < ints.size) ints[v] else BigFraction.ZERO
                        numerator += BigFraction.ofLong(step.termCoeffs[k]) * dirVal
                    }
                    if (step.variable in ints.indices) ints[step.variable] = numerator * divisor.reciprocal()
                }
                is RebuildStep.QuotientValue -> {
                    val divisor = BigFraction.ofLong(step.divisor)
                    if (divisor.isZero) return null
                    var numerator = BigFraction.ZERO
                    for (k in step.termVars.indices) {
                        val v = step.termVars[k]
                        val dirVal = if (v < ints.size) ints[v] else BigFraction.ZERO
                        numerator += BigFraction.ofLong(step.termCoeffs[k]) * dirVal
                    }
                    val raw = numerator * divisor.reciprocal()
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
        val liftedReals = List(numSourceReals) { i -> BigFraction.ofDouble(reals[i]) ?: return null }
        return liftedReals to List(numSourceInts) { ints[it] }
    }

    fun liftRealDirection(
        realDirection: List<BigFraction>,
        intDirection: List<BigFraction> = emptyList(),
        numSourceReals: Int = sourceRealVars ?: realDirection.size,
    ): List<BigFraction>? = liftDirection(
        realDirection = realDirection,
        intDirection = intDirection,
        numSourceReals = numSourceReals,
    )?.first

    fun rebuildInto(bools: BooleanArray, ints: LongArray, reals: DoubleArray? = null) =
        rebuildInto(bools, ints, reals, skipReals = false)

    internal fun rebuildInto(bools: BooleanArray, ints: LongArray, reals: DoubleArray?, skipReals: Boolean) {
        for (step in steps) {
            if (step is RebuildStep.IntegerFromLiteral) {
                ints[step.variable] = if (Lit.evaluate(step.literal, bools[Lit.variable(step.literal)])) 1L else 0L
                continue
            }
            if (step is RebuildStep.ComparisonValue) {
                bools[step.variable] = step.op.holds(ints[step.intVar].compareTo(step.bound))
                continue
            }
            if (step is RebuildStep.AffineValue) {
                ints[step.variable] = affineValue(step) { bigIntOf(ints[it]) }.toRebuiltLong()
                continue
            }
            if (step is RebuildStep.QuotientValue) {
                ints[step.variable] = quotientValue(step, ints)
                continue
            }
            if (step is RebuildStep.RealAffineValue) {
                if (skipReals) continue
                val target = requireNotNull(reals) { "real reconstruction requires real coordinates" }
                target[step.variable] = realAffineValue(step, bools, target) { ints[it].toDouble() }
                continue
            }
            rebuildBool(step, bools)
        }
    }

    fun rebuildInto(bools: BooleanArray, ints: Array<BigInt>, reals: DoubleArray? = null) =
        rebuildInto(bools, ints, reals, skipReals = false)

    internal fun rebuildInto(bools: BooleanArray, ints: Array<BigInt>, reals: DoubleArray?, skipReals: Boolean) {
        for (step in steps) {
            if (step is RebuildStep.IntegerFromLiteral) {
                ints[step.variable] = bigIntOf(
                    if (Lit.evaluate(step.literal, bools[Lit.variable(step.literal)])) 1L else 0L,
                )
                continue
            }
            if (step is RebuildStep.ComparisonValue) {
                bools[step.variable] = step.op.holds(ints[step.intVar].compareTo(bigIntOf(step.bound)))
                continue
            }
            if (step is RebuildStep.AffineValue) {
                ints[step.variable] = affineValue(step) { ints[it] }
                continue
            }
            if (step is RebuildStep.QuotientValue) {
                ints[step.variable] = exactQuotientValue(step) { ints[it] }
                continue
            }
            if (step is RebuildStep.RealAffineValue) {
                if (skipReals) continue
                val target = requireNotNull(reals) { "real reconstruction requires real coordinates" }
                target[step.variable] = realAffineValue(step, bools, target) { ints[it].toDouble() }
                continue
            }
            rebuildBool(step, bools)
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
        val loClamp = if (step.clampLower.isFinite()) step.clampLower - step.sampleBoundSlack else step.clampLower
        val hiClamp = if (step.clampUpper.isFinite()) step.clampUpper + step.sampleBoundSlack else step.clampUpper
        val clamped = raw.coerceIn(loClamp, hiClamp)
        return MatrixColumns.normalizeZero(clamped)
    }

    private fun quotientValue(step: RebuildStep.QuotientValue, ints: LongArray): Long {
        try {
            var n = step.constTerm
            for (k in step.termVars.indices) n = addExact(n, mulExact(step.termCoeffs[k], ints[step.termVars[k]]))
            val divisor = step.divisor
            if (n != Long.MIN_VALUE || divisor != -1L) {
                val down = n.floorDiv(divisor)
                val value = if (step.roundDown || n % divisor == 0L) down else down + 1L
                val clamp = step.clamp ?: return value
                return if (step.roundDown) minOf(value, clamp) else maxOf(value, clamp)
            }
        } catch (_: CheckedLongOverflowException) {
            // A wide numerator can round or clamp to a representable coordinate.
        }
        return exactQuotientValue(step) { bigIntOf(ints[it]) }.toRebuiltLong()
    }

    private fun exactQuotientValue(step: RebuildStep.QuotientValue, valueAt: (Int) -> BigInt): BigInt {
        var n = bigIntOf(step.constTerm)
        for (k in step.termVars.indices) n += valueAt(step.termVars[k]) * bigIntOf(step.termCoeffs[k])
        val d = bigIntOf(step.divisor)
        val truncated = n / d
        val negative = (n.signum() < 0) xor (d.signum() < 0)
        // Truncation rounds toward zero; step to the satisfying side when it rounded the wrong way.
        val value = when {
            truncated * d == n -> truncated
            step.roundDown -> if (negative) truncated - BIG_ONE else truncated
            else -> if (negative) truncated else truncated + BIG_ONE
        }
        val clamp = step.clamp?.let { bigIntOf(it) } ?: return value
        return if ((step.roundDown && value > clamp) || (!step.roundDown && value < clamp)) clamp else value
    }

    private inline fun affineValue(step: RebuildStep.AffineValue, value: (Int) -> BigInt): BigInt {
        var numerator = bigIntOf(step.constTerm)
        for (k in step.termVars.indices) numerator += value(step.termVars[k]) * bigIntOf(step.termCoeffs[k])
        val divisor = bigIntOf(step.divisor)
        val result = numerator / divisor
        if (result * divisor != numerator) throw NonIntegralReconstruction()
        return result
    }

    fun rebuildInto(bools: BooleanArray) {
        for (step in steps) rebuildBool(step, bools)
    }

    private fun rebuildBool(step: RebuildStep, bools: BooleanArray) {
        run {
            when (step) {
                is RebuildStep.CopyLiteral ->
                    bools[step.variable] = Lit.evaluate(step.source, bools[Lit.variable(step.source)])

                is RebuildStep.SatisfyClauses -> {
                    var value = false
                    for (clause in step.clauses) {
                        if (satisfiedIgnoring(clause, step.variable, bools)) continue
                        value = valueSatisfying(clause, step.variable)
                        break
                    }
                    bools[step.variable] = value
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
    }

    private fun satisfiedIgnoring(clause: IntArray, v: Int, bools: BooleanArray): Boolean {
        for (l in clause) {
            if (Lit.variable(l) == v) continue
            if (Lit.evaluate(l, bools[Lit.variable(l)])) return true
        }
        return false
    }

    private fun valueSatisfying(clause: IntArray, v: Int): Boolean {
        for (l in clause) if (Lit.variable(l) == v) return Lit.isPositive(l)
        return false
    }

    private fun satisfied(clause: IntArray, bools: BooleanArray): Boolean {
        for (l in clause) if (Lit.evaluate(l, bools[Lit.variable(l)])) return true
        return false
    }

    companion object {
        val NONE = SourceRebuilds(emptyList())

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
            } else SourceRebuilds(steps, sourceBoolVars, sourceIntVars, sourceRealVars)
        }
    }
}

// Null when it recovers nothing. The lane owns this adapter so `SourceRebuilds` names no witness type.
internal fun SourceRebuilds.asSampleLift(): ((Sample) -> Sample)? = if (isEmpty) {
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
        fun assemble(
            outBools: BooleanArray,
            outInts: LongArray,
            outExactInts: List<BigInt>? = null,
        ): Sample = when {
            reals != null -> original.copy(
                bools = outBools,
                ints = outInts,
                reals = if (truncateReals) reals.copyOf(targetReals) else reals,
                exactInts = outExactInts ?: original.exactInts,
                exactReals = updatedExactReals(reals),
            )
            truncateReals -> original.copy(
                bools = outBools,
                ints = outInts,
                reals = original.reals.copyOf(targetReals),
                exactInts = outExactInts ?: original.exactInts,
                exactReals = original.exactReals?.take(targetReals),
                algebraicReals = original.algebraicReals?.take(targetReals),
                symbolicReals = original.symbolicReals?.take(targetReals),
            )
            outExactInts != null -> original.copy(
                bools = outBools,
                ints = outInts,
                exactInts = outExactInts,
            )
            else -> original.copy(bools = outBools, ints = outInts)
        }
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
        val finite = if ((0 until sourceInts).all { ints[it].fitsLong() }) {
            LongArray(sourceInts) { ints[it].toLongExact() }
        } else {
            emptyLongArray()
        }
        val outBools = if (sourceBoolsEqual) bools else bools.copyOf(sourceBools)
        val outExactInts = ints.asList().take(sourceInts)
        assemble(outBools, finite, outExactInts)
    }
}
