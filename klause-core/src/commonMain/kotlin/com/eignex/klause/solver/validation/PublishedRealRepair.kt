package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.AbsStorage
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.arithmetic.evaluateRealFunction
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.powerBySquaring
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.math.round

@InternalKlauseApi
fun Problem.requiresDecimalPublication(policy: SourceTolerance): Boolean =
    semantics.effective.format == SourceFormat.FLATZINC && !policy.isExact && numRealVars > 0

// Returns `sample` or a nearby binary64 repair that passes both binary64 and printed decimal checks for a FlatZinc
// numerical source, or null when no printable point is found before `control` stops.
@InternalKlauseApi
fun RealToleranceScope.publishableSample(
    source: Problem,
    sample: Sample,
    policy: SourceTolerance,
    control: ExecutionControl,
): Sample? {
    if (!source.requiresDecimalPublication(policy)) return sample
    if (acceptsPublished(source, sample, policy, control)) return sample
    val original = DoubleArray(source.numRealVars) { sample.approximateRealValue(it) }
    val absTol = policy.absolute.toDouble()
    val relTol = policy.relative.toDouble()
    fun tryCandidate(reals: DoubleArray): Sample? {
        val candidate = sample.copy(reals = reals, exactReals = null)
        return candidate.takeIf { acceptsPublished(source, it, policy, control) }
    }
    // Pass 1: snap real coordinates pinned by discrete linear equalities (such as int2float) and forward-evaluate
    // dependent real definitions in binary64.
    val definitionSnapped = original.copyOf()
    if (snapRealDefinitions(source, sample, definitionSnapped, control)) {
        tryCandidate(definitionSnapped)?.let { return it }
    }
    // Pass 2: snap real coordinates within tolerance of their declared bounds or nearest integer, then
    // forward-evaluate dependent real definitions.
    val rounded = original.copyOf()
    var snappedAny = false
    for (id in rounded.indices) {
        if (control.stoppedAfter()) return null
        val snapped = snapNearExact(rounded[id], source.realLower[id], source.realUpper[id], absTol, relTol)
        if (snapped.toRawBits() != rounded[id].toRawBits()) {
            rounded[id] = snapped
            snappedAny = true
        }
    }
    if (snapRealDefinitions(source, sample, rounded, control) || snappedAny) {
        tryCandidate(rounded)?.let { return it }
    }
    // Pass 3: try neighbouring binary64 coordinates funded by the caller's execution control.
    val adjusted = adjacentPublishedReals(original, control) { values ->
        acceptsPublished(source, sample.copy(reals = values, exactReals = null), policy, control)
    } ?: return null
    return sample.copy(reals = adjusted, exactReals = null)
}

private fun snapNearExact(value: Double, lower: Double, upper: Double, absTol: Double, relTol: Double): Double {
    if (!value.isFinite()) return value
    fun closeTo(target: Double): Boolean =
        target.isFinite() && abs(value - target) <= maxOf(absTol, relTol * abs(target))
    if (closeTo(lower)) return lower
    if (closeTo(upper)) return upper
    val nearest = round(value)
    return if (closeTo(nearest)) (if (nearest == 0.0) 0.0 else nearest) else value
}

private fun snapRealDefinitions(
    source: Problem,
    sample: Sample,
    reals: DoubleArray,
    control: ExecutionControl,
): Boolean {
    var anyChanged = false
    // An acyclic chain over `numRealVars` real coordinates settles within `numRealVars` passes even in reverse order.
    for (pass in 0 until source.numRealVars) {
        var changed = false
        for (factor in source.factors) {
            if (control.stoppedAfter()) return anyChanged
            if (evaluateFunctionalReal(source, factor, sample, reals)) changed = true
        }
        if (changed) anyChanged = true else break
    }
    return anyChanged
}

private fun assignIfValid(source: Problem, reals: DoubleArray, id: Int, proposed: Double): Boolean {
    if (!proposed.isFinite()) return false
    val normalized = if (proposed == 0.0) 0.0 else proposed
    if (normalized.toRawBits() == reals[id].toRawBits()) return false
    val lower = source.realLower[id]
    val upper = source.realUpper[id]
    if ((lower.isFinite() && normalized < lower) || (upper.isFinite() && normalized > upper)) return false
    reals[id] = normalized
    return true
}

private fun evaluateFunctionalReal(
    source: Problem,
    factor: Factor,
    sample: Sample,
    reals: DoubleArray,
): Boolean {
    return when (factor) {
        is Linear -> evaluateSingleRealEquality(source, factor, sample, reals)
        is Product -> when (factor.kind) {
            Product.Kind.INTEGER -> false
            Product.Kind.MIXED -> assignIfValid(
                source, reals, factor.result, sample.intValue(factor.a).toDouble() * reals[factor.b],
            )
            Product.Kind.REAL -> if (factor.quotientTolerance && factor.a != factor.b) {
                val divisor = reals[factor.a]
                divisor != 0.0 && assignIfValid(source, reals, factor.b, reals[factor.result] / divisor)
            } else {
                assignIfValid(source, reals, factor.result, reals[factor.a] * reals[factor.b])
            }
        }
        is Power -> {
            val base = factor.base as? Power.Coordinate.Real ?: return false
            val result = factor.result as? Power.Coordinate.Real ?: return false
            val value = powerBySquaring(reals[base.id.index], 1.0, factor.exponent, {}) { a, b -> a * b }
            assignIfValid(source, reals, result.id.index, value)
        }
        is Abs -> {
            val coords = factor.storage as? AbsStorage.Coordinates
            coords != null && coords.isReal && assignIfValid(source, reals, coords.result, abs(reals[coords.operand]))
        }
        is ArrayMinMax -> evaluateMinMaxReal(source, factor, reals)
        is Element -> {
            if (!factor.isReal) return false
            val index = sample.exactIntValue(factor.idx)
            val pos = if (index.fitsLong()) factor.position(index.toLongExact()) else return false
            if (pos == null) return false
            val value = if (factor.arrIsVars) reals[factor.realEntries[pos]] else factor.realConstants[pos]
            assignIfValid(source, reals, factor.result, value)
        }
        is RealFunction -> {
            val arg0 = reals[factor.arguments[0]]
            val arg1 = if (factor.arguments.size > 1) reals[factor.arguments[1]] else 0.0
            assignIfValid(source, reals, factor.result, evaluateRealFunction(factor.kind, arg0, arg1))
        }
        else -> false
    }
}

private fun evaluateMinMaxReal(source: Problem, factor: ArrayMinMax, reals: DoubleArray): Boolean {
    if (!factor.isReal) return false
    var best = factor.realConstant ?: if (factor.max) Double.NEGATIVE_INFINITY else Double.POSITIVE_INFINITY
    for (id in factor.xs) {
        val v = reals[id]
        best = if (factor.max) maxOf(best, v) else minOf(best, v)
    }
    return assignIfValid(source, reals, factor.result, best)
}

private fun evaluateSingleRealEquality(
    source: Problem,
    factor: Linear,
    sample: Sample,
    reals: DoubleArray,
): Boolean {
    if (!factor.isUnconditional || !factor.isSingleComparison || factor.op != LinearOp.EQ) return false
    if (factor.realVars.size != 1) return false
    val constants = factor.realConstants ?: return false
    val realCoeff = constants.realCoefficients.at(0)
    if (!realCoeff.isFinite() || realCoeff == 0.0) return false
    var discrete = 0.0
    for (i in factor.boolLits.indices) {
        val lit = factor.boolLits[i]
        if (Lit.evaluate(lit, sample.boolValue(Lit.variable(lit)))) discrete += constants.intCoefficients.at(i)
    }
    for (i in factor.vars.indices) {
        discrete += constants.intCoefficients.at(factor.boolLits.size + i) * sample.intValue(factor.vars[i]).toDouble()
    }
    val solved = (constants.bound - discrete) / realCoeff
    return assignIfValid(source, reals, factor.realVars[0], solved)
}
