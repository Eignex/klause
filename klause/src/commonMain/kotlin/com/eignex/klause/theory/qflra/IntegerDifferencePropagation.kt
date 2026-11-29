package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.arithmetic.difference.Potentials
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.differenceFragmentOf
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.theory.difference.DifferenceGuardPropagation
import com.eignex.klause.util.ExecutionControl

// A scoped difference check can discharge partial integer propagation before opening a numerical query.
internal class IntegerDifferencePropagation private constructor(
    private val fragment: DifferenceFragment,
    private val guards: DifferenceGuardPropagation,
) {
    private val graph = fragment.graph()
    private val active = BooleanArray(fragment.edges.size)
    private var seed: LongArray? = null

    fun propagate(context: SearchContext, stop: ExecutionControl): ComponentResult? {
        fun stopped() = context.executionControls.exhausted || stop()
        for (index in active.indices) {
            stop.charge(1)
            if (stopped()) return ComponentResult.Indeterminate
            val guard = fragment.edges[index].guard
            active[index] = guard == DifferenceEdge.ALWAYS ||
                context.boolValue(Lit.variable(guard)) == Lit.isPositive(guard)
        }
        var conflict: IntArray? = null
        val result = graph.potentials(active, ::stopped, seed, { conflict = it }, stop::charge)
        if (stopped()) return ComponentResult.Indeterminate
        return when (result) {
            is Potentials.Found -> {
                seed = result.values
                guards.propagate(fragment, result.values, context, stop)
            }
            Potentials.Infeasible -> conflict?.let { cycle ->
                stop.charge(cycle.size.toLong())
                val premises = cycle.map { edge -> fragment.edges[edge].guard }
                    .filter { it != DifferenceEdge.ALWAYS }.distinct().map(Lit::negate).toIntArray()
                if (stopped()) ComponentResult.Indeterminate
                else ComponentResult.Conflict(SearchExplanation(premises))
            }
            Potentials.Abandoned -> {
                seed = null
                null
            }
        }
    }

    fun retract() = guards.retract()

    companion object {
        fun prepare(model: Problem, stop: ExecutionControl): IntegerDifferencePropagation? {
            if (model.numBoolVars == 0 || model.numIntVars == 0 || model.numRealVars != 0) return null
            val fragment = differenceFragmentOf(model.factors, model.numIntVars, model.intBounds,
                complete = true, stop = stop) ?: return null
            val guards = DifferenceGuardPropagation.create(fragment, model.numBoolVars, stop) ?: return null
            stop.charge(fragment.edges.size.toLong() * 5L + fragment.numNodes)
            return if (stop()) null else IntegerDifferencePropagation(fragment, guards)
        }
    }
}
