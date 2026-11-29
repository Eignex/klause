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
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.subExactOrNull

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

    fun decision(literal: Int): SearchDecision.Theory? =
        relative?.decision(literal)?.let { SearchDecision.Theory(it) }

    fun nextBranch(context: SearchContext, stop: ExecutionControl): List<SearchDecision>? =
        relative?.nextBranch(context, stop)

    fun propagate(
        context: SearchContext,
        stop: ExecutionControl,
        imply: ((Int, SearchExplanation) -> ComponentResult)?,
    ): ComponentResult? {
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
                if (imply == null) ComponentResult.Consistent
                else guards?.propagate(fragment, result.values, context, stop, imply) ?: ComponentResult.Consistent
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

    fun sourcePoint(model: Problem, context: SearchContext, stop: ExecutionControl): List<BigFraction>? {
        val point = seed ?: return null
        val candidate = ArrayList<BigFraction>(model.numIntVars)
        val zero = point[fragment.zeroNode]
        var node = 0
        for (variable in 0 until model.numIntVars) {
            stop.charge(2)
            if (stop()) return null
            val lower = context.intLowerBound(variable)
                ?: if (model.intBounds.hasLower(variable)) model.intBounds.lower(variable) else null
            val upper = context.intUpperBound(variable)
                ?: if (model.intBounds.hasUpper(variable)) model.intBounds.upper(variable) else null
            val value = if (fragment.nodes.getOrNull(node) == variable) {
                subExactOrNull(point[node++], zero) ?: return null
            } else
                lower ?: upper ?: 0L
            if ((lower != null && value < lower) || (upper != null && value > upper)) return null
            candidate += BigFraction.ofLong(value)
        }
        return candidate
    }

    fun retract() {
        guards?.retract()
    }

    fun close() {
        relative?.close()
    }

    companion object {
        fun prepare(model: Problem, stop: ExecutionControl): IntegerDifferencePropagation? {
            if (model.numIntVars == 0 || model.numRealVars != 0) return null
            val fragment = differenceFragmentOf(model.factors, model.numIntVars, model.intBounds,
                complete = true, stop = stop) ?: return null
            if (!fragment.carriesAPotential()) return null
            val guards = DifferenceGuardPropagation.create(fragment, model.numBoolVars, stop)
            val relative = if (model.numBoolVars > 0)
                DifferenceRelativeBranches.create(fragment, model.numBoolVars, stop, linearAtoms = true) else null
            stop.charge(fragment.edges.size.toLong() * 5L + fragment.numNodes)
            return if (stop()) null else IntegerDifferencePropagation(fragment, guards, relative)
        }
    }
}
