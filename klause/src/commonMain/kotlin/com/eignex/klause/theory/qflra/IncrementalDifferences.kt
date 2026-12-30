package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceDisequality
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.arithmetic.difference.appendRealDifferenceEdges
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.holds
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.retractLate
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Difference subgraph for an incremental arithmetic component. Pure difference queries stay inside
// the graph (including dynamic shared interface equalities and disequality splits) and extract exact
// witnesses directly from its potentials; mixed queries still use the graph to refute guards early.
@Suppress("TooManyFunctions")
internal class IncrementalDifferences {
    private val edges = ArrayList<RealDifferenceEdge>()
    private val disequalities = ArrayList<RealDifferenceDisequality>()
    var mixed: Boolean = false
        private set
    private var variables = 0
    private var graph: DifferencePropagation? = null
    private var syncedEdges = 0
    private var syncedDisequalities = 0
    private val trail = IntArrayList()
    private var values = IntArray(0)
    private var levels = IntArray(0)
    private val lateItems = ArrayList<LateItem>()
    private val pendingLate = ArrayList<LateItem>()

    val active: Boolean get() = graph != null

    fun isAssigned(literal: Int): Boolean {
        val variable = Lit.variable(literal)
        return variable < values.size && values[variable] != LIRA_UNASSIGNED
    }

    val hasPendingWork: Boolean
        get() = syncedEdges < edges.size || syncedDisequalities < disequalities.size ||
            pendingLate.isNotEmpty() || (graph?.hasPendingTrail(trail.size) == true)

    fun registerDeclaredBounds(
        column: Int,
        lower: BigFraction?,
        upper: BigFraction?,
        context: SearchContext? = null,
    ) {
        val before = edges.size
        if (upper != null) {
            edges.add(
                RealDifferenceEdge(
                    RealDifferenceFragment.ZERO, column, upper, strict = false, domainBound = true,
                ),
            )
        }
        if (lower != null) {
            edges.add(
                RealDifferenceEdge(
                    column, RealDifferenceFragment.ZERO, lower.negated(), strict = false, domainBound = true,
                ),
            )
        }
        if (graph != null && edges.size > before) {
            val depth = context?.decisionLevel ?: 0
            for (index in before until edges.size) {
                enqueueLate(index, isDiseq = false, guard = RealDifferenceEdge.ALWAYS, level = depth)
            }
        }
    }

    fun register(
        row: NormalizedLinearRelation,
        guard: Int = RealDifferenceEdge.ALWAYS,
        context: SearchContext? = null,
    ): Boolean {
        val beforeEdges = edges.size
        val beforeDiseqs = disequalities.size
        val added = if (row.ordered.columns.isEmpty()) {
            val holds = row.op.holds(-row.rhs.signum(), row.strict)
            if (!holds) {
                edges.add(
                    RealDifferenceEdge(
                        RealDifferenceFragment.ZERO,
                        RealDifferenceFragment.ZERO,
                        BigFraction.MINUS_ONE,
                        strict = false,
                        guard = guard,
                    ),
                )
            }
            true
        } else {
            appendRealDifferenceEdges(
                row.ordered.columns, row.ordered::coefficientAt, row.op, row.rhs, row.strict,
                RealDifferenceFragment.ZERO, guard, edges, disequalities,
            )
        }
        if (!added) {
            mixed = true
            return false
        }
        if (guard != RealDifferenceEdge.ALWAYS && (edges.size > beforeEdges || disequalities.size > beforeDiseqs)) {
            variables = maxOf(variables, Lit.variable(guard) + 1)
        }
        if (graph != null && (edges.size > beforeEdges || disequalities.size > beforeDiseqs)) {
            val alreadyActive = guard == RealDifferenceEdge.ALWAYS || context?.litTruth(guard) == true
            if (alreadyActive) {
                val depth = context?.decisionLevel ?: 0
                for (index in beforeEdges until edges.size) {
                    enqueueLate(index, isDiseq = false, guard = guard, level = depth)
                }
                for (index in beforeDiseqs until disequalities.size) {
                    enqueueLate(index, isDiseq = true, guard = guard, level = depth)
                }
            }
        }
        return true
    }

    @Suppress("ReturnCount")
    fun beginQuery(
        context: SearchContext,
        stop: ExecutionControl,
        enabled: Boolean,
        structuralCount: Int = 0,
        marginColumn: Int = -1,
    ): Boolean {
        graph = null
        trail.clear()
        lateItems.clear()
        pendingLate.clear()
        syncedEdges = 0
        syncedDisequalities = 0
        val hasPureStructure = !mixed && (edges.isNotEmpty() || disequalities.isNotEmpty() || structuralCount > 1)
        if (!enabled || (mixed && variables == 0) || (!mixed && !hasPureStructure)) {
            values = IntArray(0)
            levels = IntArray(0)
            return true
        }
        val extraNodes = extraNodesFor(structuralCount, marginColumn)
        if (stop.stoppedAfter(edges.size.toLong() + disequalities.size + variables + extraNodes.size)) return false
        val fragment = RealDifferenceFragment(edges.toList(), disequalities.toList(), extraNodes)
        val prepared = DifferencePropagation.prepare(fragment, variables, stop) ?: return !stop()
        values = IntArray(variables) { LIRA_UNASSIGNED }
        levels = IntArray(variables)
        for (variable in values.indices) {
            if (stop.stoppedAfter()) return false
            val value = context.boolValue(variable) ?: continue
            assignRaw(Lit.make(variable, value), context.decisionLevel)
        }
        graph = prepared
        syncedEdges = edges.size
        syncedDisequalities = disequalities.size
        context.requestPropagation()
        return true
    }

    fun assign(literal: Int, level: Int) {
        if (graph == null) return
        val variable = Lit.variable(literal)
        ensureBoolCapacity(variable + 1)
        assignRaw(literal, level)
    }

    fun retract(level: Int) {
        while (trail.size > 0 && levels[trail.last()] > level) {
            values[trail.last()] = LIRA_UNASSIGNED
            trail.truncateTo(trail.size - 1)
        }
        graph?.retract(level, trail.size)
        lateItems.retractLate(level) { item ->
            if (item.minSeenLevel == 0) item.tracked = false
            if (!item.pending) {
                item.pending = true
                pendingLate.add(item)
            }
        }
    }

    fun propagate(
        context: SearchContext,
        stop: ExecutionControl,
        structuralCount: Int = 0,
        marginColumn: Int = -1,
    ): ComponentResult {
        val current = sync(stop, structuralCount, marginColumn) ?: return if (stop()) {
            ComponentResult.Indeterminate
        } else {
            ComponentResult.Consistent
        }
        // Root-level sweeps refute contradicted difference guards once for the query. Below the
        // root, edge activation and active-disequality checks catch conflicts along the trail
        // without repeating open-guard shortest-path sweeps on every propagation.
        val sweep = context.decisionLevel == 0
        if (!sweep && !hasPendingWork) {
            return if (stop()) ComponentResult.Indeterminate else ComponentResult.Consistent
        }
        return current.propagateWithLate(
            trail,
            values,
            levels,
            context,
            stop,
            if (sweep) context::imply else null,
            activateLate = if (pendingLate.isNotEmpty()) { localStop ->
                drainPendingLate(current, context, localStop)
            } else {
                null
            },
        )
    }

    fun extractStructuralPoint(
        core: IncrementalLiraCore,
        integralOnly: Boolean,
        stop: ExecutionControl,
    ): List<BigFraction>? {
        val current = graph ?: return null
        return current.sourcePoint(
            count = core.structuralCount,
            lower = core::declaredLower,
            upper = core::declaredUpper,
            stop = stop,
            marginColumn = core.marginColumnIndex,
            integralOnly = integralOnly,
        )
    }

    @Suppress("ReturnCount")
    private fun sync(
        stop: ExecutionControl,
        structuralCount: Int,
        marginColumn: Int,
    ): DifferencePropagation? {
        val current = graph ?: return null
        if (syncedEdges == edges.size && syncedDisequalities == disequalities.size) return current
        while (syncedEdges < edges.size) {
            if (stop.stoppedAfter()) return null
            val edge = edges[syncedEdges]
            val appended = current.appendEdge(edge)
            if (appended < 0) return rebuild(stop, structuralCount, marginColumn)
            if (edge.guard != RealDifferenceEdge.ALWAYS) {
                ensureBoolCapacity(Lit.variable(edge.guard) + 1)
            }
            syncedEdges++
        }
        while (syncedDisequalities < disequalities.size) {
            if (stop.stoppedAfter()) return null
            val diseq = disequalities[syncedDisequalities]
            val appended = current.appendDisequality(diseq)
            if (appended < 0) return rebuild(stop, structuralCount, marginColumn)
            if (diseq.guard != RealDifferenceEdge.ALWAYS) {
                ensureBoolCapacity(Lit.variable(diseq.guard) + 1)
            }
            syncedDisequalities++
        }
        return current
    }

    @Suppress("ReturnCount")
    private fun rebuild(
        stop: ExecutionControl,
        structuralCount: Int,
        marginColumn: Int,
    ): DifferencePropagation? {
        val extraNodes = extraNodesFor(structuralCount, marginColumn)
        if (stop.stoppedAfter(edges.size.toLong() + disequalities.size + variables + extraNodes.size)) return null
        val fragment = RealDifferenceFragment(edges.toList(), disequalities.toList(), extraNodes)
        val prepared = DifferencePropagation.prepare(fragment, variables, stop)
        if (prepared == null) {
            if (!stop()) graph = null
            return null
        }
        ensureBoolCapacity(variables)
        graph = prepared
        syncedEdges = edges.size
        syncedDisequalities = disequalities.size
        for (item in lateItems) {
            if (!item.pending) {
                item.pending = true
                pendingLate.add(item)
            }
        }
        return prepared
    }

    @Suppress("ReturnCount")
    private fun drainPendingLate(
        current: DifferencePropagation,
        context: SearchContext,
        stop: ExecutionControl,
    ): ComponentResult? {
        val level = context.decisionLevel
        while (pendingLate.isNotEmpty()) {
            if (stop.stoppedAfter()) return ComponentResult.Indeterminate
            val item = pendingLate.last()
            if (item.guard != RealDifferenceEdge.ALWAYS && context.litTruth(item.guard) != true) {
                pendingLate.removeAt(pendingLate.lastIndex)
                item.pending = false
                item.minSeenLevel = 0
                continue
            }
            if (item.isDiseq) {
                current.activateLateDisequality(item.index, level)
            } else {
                current.activateLateEdge(item.index, level, stop)?.let { return it }
            }
            pendingLate.removeAt(pendingLate.lastIndex)
            item.pending = false
            if (level > 0) {
                item.minSeenLevel = level
                if (!item.tracked) {
                    item.tracked = true
                    lateItems.add(item)
                }
            } else {
                item.minSeenLevel = 0
                if (item.guard != RealDifferenceEdge.ALWAYS) {
                    ensureBoolCapacity(Lit.variable(item.guard) + 1)
                    assignRaw(item.guard, 0)
                }
            }
        }
        return null
    }

    private fun enqueueLate(index: Int, isDiseq: Boolean, guard: Int, level: Int) {
        val item = LateItem(index, isDiseq, guard, minSeenLevel = level)
        if (level > 0) {
            item.tracked = true
            lateItems.add(item)
        }
        pendingLate.add(item)
    }

    private fun extraNodesFor(structuralCount: Int, marginColumn: Int): IntArray {
        if (mixed || structuralCount <= 0) return IntArray(0)
        val count = if (marginColumn in 0 until structuralCount) structuralCount - 1 else structuralCount
        val extra = IntArray(count)
        var write = 0
        for (col in 0 until structuralCount) {
            if (col != marginColumn) extra[write++] = col
        }
        return extra
    }

    private fun ensureBoolCapacity(needed: Int) {
        if (needed <= values.size) return
        val oldSize = values.size
        val nextSize = maxOf(needed, maxOf(16, oldSize * 2))
        values = IntArray(nextSize) { if (it < oldSize) values[it] else LIRA_UNASSIGNED }
        levels = levels.copyOf(nextSize)
    }

    private fun assignRaw(literal: Int, level: Int) {
        val variable = Lit.variable(literal)
        if (variable >= values.size || values[variable] != LIRA_UNASSIGNED) return
        values[variable] = if (Lit.isPositive(literal)) LIRA_TRUE else 0
        levels[variable] = level
        trail.add(variable)
    }

    private class LateItem(
        val index: Int,
        val isDiseq: Boolean,
        val guard: Int,
        override var minSeenLevel: Int,
    ) : LateEntry {
        var pending: Boolean = true
        var tracked: Boolean = false
    }
}
