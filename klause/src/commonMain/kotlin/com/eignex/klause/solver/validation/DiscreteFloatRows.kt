package com.eignex.klause.solver.validation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.authoredSize
import com.eignex.klause.lp.ExactColumnValues
import com.eignex.klause.lp.exactComparison
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

// The rows of `problem` with binary64 constants over integers and Booleans alone. They have no propagator, and an LP
// states a strict one as its closure, so each point an engine completes is checked against them.
internal class DiscreteFloatRows(private val problem: Problem) {
    private val factorIds = problem.factors.indices.filter { id ->
        val factor = problem.factors[id]
        factor is Linear && factor.hasRealStorage && factor.realVars.isEmpty()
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
        val violated = IntArrayList()
        var undecided = false
        for (id in factorIds) {
            if (cancellation()) return null
            if (id in enforced) continue
            val factor = problem.factors[id] as Linear
            if (measured == null) {
                if (!factor.holdsExactly(sample, cancellation)) violated.add(id)
            } else when (measured.rows(id, factor, exact = false)) {
                null, is Verification.Accepted -> Unit
                is Verification.Rejected -> violated.add(id)
                is Verification.Indeterminate -> undecided = true
            }
        }
        return if (cancellation() || (undecided && violated.isEmpty())) null else violated.toIntArray()
    }
}

private fun Linear.holdsExactly(sample: Sample, cancellation: ExecutionControl): Boolean {
    val rows = if (isImplied) {
        if (!Lit.evaluate(activatorLit, sample.boolValue(Lit.variable(activatorLit)))) return true
        checkNotNull(guardedForm).rows
    } else {
        checkNotNull(linearForm).rows
    }
    val values = object : ExactColumnValues {
        override fun at(column: Int): BigFraction = BigFraction.of(sample.exactIntValue(column), BIG_ONE)
    }
    return rows.all { row ->
        cancellation.charge(row.authoredSize.toLong() + 1L)
        val active = row.activator == LinearRow.ALWAYS || sample.boolValue(row.activator)
        row.exactComparison(0, active, sample::boolValue).holdsAt(values)
    }
}
