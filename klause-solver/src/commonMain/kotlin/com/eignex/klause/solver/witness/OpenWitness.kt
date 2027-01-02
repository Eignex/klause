package com.eignex.klause.solver.witness
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.usesBuiltInPropagation
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.refusal
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.fitsLong
import kotlin.coroutines.cancellation.CancellationException

/*
 * Why [sample] is not a solution of the open source model [model], or null when it is.
 *
 * Every integer column must lie in its declared range and value set; then the model is baked with each integer column
 * pinned to its value and Booleans pinned on top. Exact real checking covers whole relations that touch real
 * coordinates before the remaining discrete relations enter propagation. A floating-point real value alone
 * decides nothing.
 */
internal fun refuteOpenWitness(model: Problem, sample: Sample): String? =
    when (val verdict = verifyOpenWitness(model, sample)) {
        is Verification.Accepted -> null
        is Verification.Rejected -> verdict.reason
        is Verification.Indeterminate -> verdict.reason
    }

@InternalKlauseApi
fun verifyOpenWitness(
    model: Problem, sample: Sample, cancellation: ExecutionControl = ExecutionControl.Never,
): Verification<Sample, Unit> = if (cancellation()) {
    Verification.Indeterminate("open witness check cancelled")
} else verifyOpenWitness(model, sample, cancellation, PropagationProblem(model))

internal fun verifyOpenWitness(
    model: Problem, sample: Sample, cancellation: ExecutionControl, projection: PropagationProblem,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
): Verification<Sample, Unit> {
    require(projection.problem === model) { "witness projection belongs to a different source" }
    if (cancellation()) return Verification.Indeterminate("open witness check cancelled")
    checkOpenIntegerBounds(model, sample, cancellation)?.let { return it }
    verifyRealCoordinates(model, sample, cancellation, realArithmetic).refusal()?.let { return it }
    val retained = ArrayList<Int>()
    for (id in model.factors.indices) {
        if (cancellation.stoppedAfter()) return Verification.Indeterminate("open witness check cancelled")
        if (model.factors[id].variables.reals.isEmpty()) retained.add(id)
    }
    return verifyOpenDiscreteFactors(model, sample, cancellation, projection, retained)
}

internal fun checkOpenIntegerBounds(
    model: Problem,
    sample: Sample,
    cancellation: ExecutionControl,
): Verification<Sample, Unit>? {
    if (sample.exactInts?.any { !it.fitsLong() } == true) {
        return Verification.Indeterminate("wide integer coordinates require an exact theory witness check")
    }
    if (sample.numBoolVars != model.numBoolVars || sample.numIntVars != model.numIntVars) {
        return Verification.Rejected("assignment does not cover the model's discrete variables")
    }
    // Declared ranges need no real coordinate, so a point outside one is rejected even when its reals are uncertified.
    val bounds = model.intBounds
    for (v in 0 until model.numIntVars) {
        if (cancellation.stoppedAfter()) return Verification.Indeterminate("open witness check cancelled")
        val x = sample.intValue(v)
        if ((bounds.hasLower(v) && x < bounds.lower(v)) || (bounds.hasUpper(v) && x > bounds.upper(v))) {
            return Verification.Rejected("int $v = $x is outside its declared range")
        }
        if (model.intDomainOrNull(v)?.let { x !in it } == true) {
            return Verification.Rejected("int $v = $x is outside its declared values")
        }
    }
    return null
}

internal fun verifyOpenDiscreteFactors(
    model: Problem,
    sample: Sample,
    cancellation: ExecutionControl,
    projection: PropagationProblem,
    retained: List<Int>,
): Verification<Sample, Unit> {
    if (retained.isEmpty()) {
        return if (cancellation()) Verification.Indeterminate("open witness check cancelled")
        else Verification.Accepted(Candidate(sample, Unit))
    }
    val selected = projection.selection
    val checkClausesDirectly = model.numRealVars > 0 && model.numIntVars == 0 && retained.all { id ->
        model.factors[id] is Clause && selected?.usesBuiltInPropagation(id) != false
    }
    if (checkClausesDirectly) return checkOpenWitnessClauses(model, sample, retained, cancellation)
    val discrete = model.withFactors(Array(retained.size) { model.factors[retained[it]] })
    if (cancellation.stoppedAfter(model.numIntVars.toLong())) {
        return Verification.Indeterminate("open witness check cancelled")
    }
    val point = discrete.withIntDomains(Array(model.numIntVars) { IntDomain(sample.intValue(it), sample.intValue(it)) })
    return try {
        val checkedPoint = projection.bakeRetainedView(point, retained.toIntArray(), cancellation)
            ?: return Verification.Indeterminate("original discrete source check unavailable")
        FinitePointCheck(checkedPoint)
            .check(Candidate(sample, Unit), cancellation)
    } catch (_: CancellationException) {
        Verification.Indeterminate("open witness check cancelled")
    }
}

private fun checkOpenWitnessClauses(
    model: Problem,
    sample: Sample,
    indices: List<Int>,
    cancellation: ExecutionControl,
): Verification<Sample, Unit> {
    val cancelled = Verification.Indeterminate("open witness check cancelled")
    for (id in indices) {
        val clause = model.factors[id] as Clause
        val satisfied = clause.literals.any { literal ->
            if (cancellation.stoppedAfter()) return cancelled
            Lit.evaluate(literal, sample.boolValue(Lit.variable(literal)))
        }
        if (!satisfied) return Verification.Rejected("original source clause $id refutes the assignment")
    }
    return if (cancellation()) cancelled else Verification.Accepted(Candidate(sample, Unit))
}
