package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.selectedFactorProjections
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.counting
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction

// Completes candidates whose real coordinates the walk graded. The coordinates in `held` keep the candidate's values
// whenever some completion admits them, so the completed point keeps the score its move was graded at. Otherwise the
// point moves to the completion with the least total distance from them.
//
// The model's semantics choose the arithmetic: a positive feasibility tolerance runs float LPs whose points the source
// residuals accept, and a model without one is decided exactly.
internal class HeldRealCompletion(
    private val problem: Problem,
    private val held: IntArray,
    private val encoders: PreparedFactorProjections = problem.selectedFactorProjections(),
) : CandidateCompletion {
    override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion {
        val kept = if (held.size == problem.numRealVars) checkPoint(candidate, cancellation)
        else completeAround(candidate, cancellation)
        if (kept is Completion.Witness) return kept
        if (cancellation()) return Completion.Undecided(kept.work)
        return nearest(candidate, cancellation).after(kept.work)
    }

    // The completion of the candidate's discrete part with the least total distance from its held coordinates.
    fun nearest(candidate: Sample, cancellation: ExecutionControl): Completion {
        val targets = held.filter { candidate.approximateRealValue(it).isFinite() }
        val count = problem.numRealVars
        val rows = ArrayList<Factor>(2 * targets.size)
        for ((position, real) in targets.withIndex()) {
            val value = candidate.approximateRealValue(real)
            val terms = intArrayOf(real, count + position)
            rows += Linear(emptyIntArray(), emptyDoubleArray(), terms, doubleArrayOf(1.0, -1.0), LinearOp.LE, value)
            rows += Linear(emptyIntArray(), emptyDoubleArray(), terms, doubleArrayOf(1.0, 1.0), LinearOp.GE, value)
        }
        val view = if (rows.isEmpty()) problem else {
            problem.withAdditionalOpenReals(targets.size).withFactors(problem.factors + rows)
        }
        val costs = DoubleArray(count + targets.size) { if (it < count) 0.0 else 1.0 }
        val acceptance = capturedRealAcceptance(problem, cancellation)
        fun source(reals: DoubleArray) = candidate.copy(reals = reals.copyOf(count))
        val accepts = acceptance?.let { check ->
            FiniteSourceAcceptance({ check(source(it.reals)) }, permitsToleranceOptimum = true)
        }
        val completed = leaf(view, LinearObjective(realCoefficients = costs), accepts).complete(candidate, cancellation)
        return when (completed) {
            is Completion.Witness -> {
                val exact = completed.sample.exactReals?.subList(0, count)
                val point = source(completed.sample.reals)
                when {
                    acceptance != null -> accept(point, acceptance, completed.work)
                    exact != null -> Completion.Witness(point.copy(exactReals = exact), completed.work)
                    else -> Completion.Undecided(completed.work)
                }
            }

            is Completion.Refuted -> Completion.Refuted(
                completed.factors.filter { it < problem.numFactors }.toIntArray(), completed.work,
            )

            is Completion.Undecided -> completed
        }
    }

    // Every coordinate is held, so the relations alone decide the point.
    private fun checkPoint(candidate: Sample, cancellation: ExecutionControl): Completion {
        var charged = 0L
        val counted = cancellation.counting { charged += it }
        fun work() = LeafRealCompletion.movesFor(charged.toDouble())
        val acceptance = capturedRealAcceptance(problem, counted)
        if (acceptance != null) {
            val accepted = acceptance(candidate)
            return if (accepted) Completion.Witness(candidate, work()) else Completion.Refuted(work = work())
        }
        val point = candidate.exactly() ?: return Completion.Refuted(work = work())
        return when (verifyRealCoordinates(problem, point, counted)) {
            is Verification.Accepted -> Completion.Witness(point, work())
            is Verification.Rejected -> Completion.Refuted(work = work())
            is Verification.Indeterminate -> Completion.Undecided(work())
        }
    }

    // The completion of the coordinates that are not held, with the held ones fixed.
    private fun completeAround(candidate: Sample, cancellation: ExecutionControl): Completion {
        val lower = problem.realLower.copyOf()
        val upper = problem.realUpper.copyOf()
        for (real in held) {
            val value = candidate.approximateRealValue(real)
            if (!value.isFinite() || value < lower[real] || value > upper[real]) return Completion.Refuted(work = 1L)
            lower[real] = value
            upper[real] = value
        }
        val acceptance = capturedRealAcceptance(problem, cancellation)
        val completed = leaf(problem.withRealBounds(lower, upper), null, acceptance).complete(candidate, cancellation)
        if (completed !is Completion.Witness) return completed
        val sample = completed.sample
        if (acceptance != null) {
            // A float LP can return a fixed column off by its tolerance.
            val reals = sample.reals
            for (real in held) reals[real] = candidate.approximateRealValue(real)
            return accept(candidate.copy(reals = reals), acceptance, completed.work)
        }
        val exact = sample.exactReals
        val unmoved = held.all { exact?.get(it) == BigFraction.ofDouble(candidate.approximateRealValue(it)) }
        return if (exact != null && unmoved) completed else Completion.Undecided(completed.work)
    }

    private fun accept(point: Sample, acceptance: FiniteSourceAcceptance, work: Long): Completion =
        if (acceptance(point)) Completion.Witness(point, work) else Completion.Undecided(work)

    private fun leaf(view: Problem, objective: LinearObjective?, acceptance: FiniteSourceAcceptance?) =
        LeafRealCompletion(view, objective, acceptance, encoders = encoders.forEngineView(view))
}

// The point read as exact coordinates, or null when one is not finite. An exact zero has no sign.
private fun Sample.exactly(): Sample? {
    val values = DoubleArray(numRealVars) { approximateRealValue(it) + 0.0 }
    return copy(reals = values, exactReals = values.map { BigFraction.ofDouble(it) ?: return null })
}

private fun Completion.after(earlier: Long): Completion = when (this) {
    is Completion.Witness -> Completion.Witness(sample, earlier + work)
    is Completion.Refuted -> Completion.Refuted(factors, earlier + work)
    is Completion.Undecided -> Completion.Undecided(earlier + work)
}
