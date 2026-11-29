package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.arithmetic.difference.Potentials
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.differenceFragmentOf
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.theory.difference.DifferenceGuardPropagation
import com.eignex.klause.theory.difference.DifferenceRelativeBranches
import com.eignex.klause.util.ExecutionControl

// A scoped difference check can discharge partial integer propagation before opening a numerical query.
internal class IntegerDifferencePropagation private constructor(
    private var fragment: DifferenceFragment,
    private var guards: DifferenceGuardPropagation?,
    private val relative: DifferenceRelativeBranches?,
) {
    private var graph = fragment.graph()
    private var active = BooleanArray(fragment.edges.size)
    private var seed: LongArray? = null

    val hasRelativeBranches: Boolean get() = relative != null

    fun covers(bound: SourceBoundAtom): Boolean = relative?.covers(bound) == true

    fun nextBranch(context: SearchContext, stop: ExecutionControl): List<SearchDecision>? =
        relative?.nextBranch(context, stop)

    fun propagate(context: SearchContext, stop: ExecutionControl): ComponentResult? {
        fun stopped() = context.executionControls.exhausted || stop()
        if (relative != null && relative.fragment !== fragment) {
            val extended = relative.fragment
            stop.charge(extended.edges.size.toLong() * 5L + extended.numNodes)
            if (stopped()) return ComponentResult.Indeterminate
            val guardPropagation = DifferenceGuardPropagation.create(extended, relative.numBools, stop)
            if (stopped()) return ComponentResult.Indeterminate
            fragment = extended
            graph = extended.graph()
            active = BooleanArray(extended.edges.size)
            seed = null
            guards = guardPropagation
        }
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
                guards?.propagate(fragment, result.values, context, stop) ?: ComponentResult.Consistent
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

    fun retract() {
        guards?.retract()
    }

    fun close() {
        relative?.close()
    }

    companion object {
        fun prepare(model: Problem, stop: ExecutionControl): IntegerDifferencePropagation? {
            if (model.numBoolVars == 0 || model.numIntVars == 0 || model.numRealVars != 0) return null
            val fragment = differenceFragmentOf(model.factors, model.numIntVars, model.intBounds,
                complete = true, stop = stop) ?: return null
            val guards = DifferenceGuardPropagation.create(fragment, model.numBoolVars, stop)
            val relative = DifferenceRelativeBranches.create(fragment, model.numBoolVars, stop, linearAtoms = true)
            if (guards == null && relative == null) return null
            stop.charge(fragment.edges.size.toLong() * 5L + fragment.numNodes)
            return if (stop()) null else IntegerDifferencePropagation(fragment, guards, relative)
        }
    }
}
