package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.counting
import com.eignex.util.collections.IntArrayList

// The rows of `problem` with binary64 constants over integers and Booleans alone. They have no propagator, and an LP
// states a strict one as its closure, so each point an engine completes is checked against them.
@InternalKlauseApi
class DiscreteFloatRows(private val problem: Problem) {
    private val factorIds = IntArrayList().apply {
        problem.factors.forEachIndexed { id, factor ->
            if (factor is Linear && factor.hasRealStorage && factor.realVars.isEmpty()) add(id)
        }
    }.toIntArray()

    val isEmpty: Boolean get() = factorIds.isEmpty()

    // The factors that refute the discrete part of `sample`, none when every row holds. A positive feasibility
    // tolerance admits its slack, and a model without one is read exactly. Null when the check stays undecided.
    // Factors in `enforced` are left to the peer that enforces them.
    fun violatedBy(
        sample: Sample,
        cancellation: ExecutionControl,
        enforced: Set<Int> = emptySet(),
    ): IntArray? {
        if (isEmpty) return factorIds
        val policy = problem.semantics.effective.feasibilityTolerance
        val measured = if (policy == null || policy.isExact) null else {
            val rowScale = problem.toleranceRowScale(cancellation) ?: return null
            MeasuredToleranceWitness(sample, emptyList(), policy, cancellation, rowScale)
        }
        val exact = if (measured == null) ExactRealPoint(sample, emptyList()) else null
        val violated = IntArrayList()
        var undecided = false
        for (id in factorIds) {
            if (cancellation()) return null
            if (id in enforced) continue
            val factor = problem.factors[id] as Linear
            val verdict = if (measured == null) {
                checkExactRealRows(id, factor, checkNotNull(exact), cancellation)
            } else {
                measured.rows(id, factor, exact = false)
            }
            when (verdict) {
                null, is Verification.Accepted -> Unit
                is Verification.Rejected -> violated.add(id)
                is Verification.Indeterminate -> undecided = true
            }
        }
        return if (cancellation() || (undecided && violated.isEmpty())) null else violated.toIntArray()
    }
}

// The verdict of the binary64 rows over discrete columns on `candidate`, whose reals they leave open.
@InternalKlauseApi
fun DiscreteFloatRows.decide(candidate: Sample, cancellation: ExecutionControl): Completion {
    var work = 0L
    val violated = violatedBy(candidate, cancellation.counting { work += it })
    return when {
        violated == null -> Completion.Undecided(work)
        violated.isEmpty() -> Completion.Witness(candidate, work)
        else -> Completion.Refuted(violated, work)
    }
}
