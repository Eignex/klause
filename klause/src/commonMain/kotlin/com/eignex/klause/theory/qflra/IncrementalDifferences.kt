package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceDisequality
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.arithmetic.difference.appendRealDifferenceEdges
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList

// A query's difference subgraph can refute guards before the LP has to certify a conflict.
// The LP still owns every row, including those introduced after the snapshot by theory splits.
internal class IncrementalDifferences {
    private val edges = ArrayList<RealDifferenceEdge>()
    private val disequalities = ArrayList<RealDifferenceDisequality>()
    private var mixed = false
    private var variables = 0
    private var graph: DifferencePropagation? = null
    private val trail = IntArrayList()
    private var values = IntArray(0)
    private var levels = IntArray(0)

    val active: Boolean get() = graph != null

    fun register(row: NormalizedLinearRelation, guard: Int = RealDifferenceEdge.ALWAYS) {
        val added = appendRealDifferenceEdges(
            row.ordered.columns, row.ordered::coefficientAt, row.op, row.rhs, row.strict,
            RealDifferenceFragment.ZERO, guard, edges, disequalities,
        )
        if (!added && row.ordered.columns.isNotEmpty()) mixed = true
        if (added && guard != RealDifferenceEdge.ALWAYS) {
            variables = maxOf(variables, Lit.variable(guard) + 1)
        }
    }

    fun beginQuery(context: SearchContext, stop: ExecutionControl, enabled: Boolean): Boolean {
        graph = null
        trail.clear()
        if (!enabled || variables == 0) {
            values = IntArray(0)
            levels = IntArray(0)
            return true
        }
        if (stop.stoppedAfter(edges.size.toLong() + disequalities.size + variables)) return false
        val fragment = RealDifferenceFragment(edges.toList(), disequalities.toList())
        val prepared = DifferencePropagation.prepare(fragment, variables, stop) ?: return !stop()
        values = IntArray(variables) { LIRA_UNASSIGNED }
        levels = IntArray(variables)
        for (variable in values.indices) {
            if (stop.stoppedAfter()) return false
            val value = context.boolValue(variable) ?: continue
            assign(Lit.make(variable, value), context.decisionLevel)
        }
        graph = prepared
        context.requestPropagation()
        return true
    }

    fun assign(literal: Int, level: Int) {
        val variable = Lit.variable(literal)
        if (variable >= values.size || values[variable] != LIRA_UNASSIGNED) return
        values[variable] = if (Lit.isPositive(literal)) LIRA_TRUE else 0
        levels[variable] = level
        trail.add(variable)
    }

    fun retract(level: Int) {
        while (trail.size > 0 && levels[trail.last()] > level) {
            values[trail.last()] = LIRA_UNASSIGNED
            trail.truncateTo(trail.size - 1)
        }
        graph?.retract(level, trail.size)
    }

    fun propagate(context: SearchContext, stop: ExecutionControl): ComponentResult {
        // In a difference system, activating an edge already catches negative cycles. In a mixed
        // system, implications can also prune branches that would need a full LP certificate.
        val sweep = mixed || context.decisionLevel == 0
        return graph?.propagate(
            trail, values, levels, context, stop, if (sweep) context::imply else null,
        ) ?: ComponentResult.Consistent
    }
}
