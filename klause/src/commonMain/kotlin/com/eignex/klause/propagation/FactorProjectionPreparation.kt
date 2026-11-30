package com.eignex.klause.propagation

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.internals.MddTransitionIndex
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.difference.DifferenceExtentLink
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.propagation.difference.IncrementalDifferenceGraph
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.subExactOrNull

internal class FactorProjectionPreparation(private val stableSource: Problem?) {
    private val tables = HashMap<TableRelation, TableGroupCache>()
    private val diagrams = HashMap<DiagramRelation, MddTransitionIndex>()
    private var diffnEndIndex: DiffnEndIndex? = null
    private var diffnExtentLinks: List<DifferenceExtentLink> = emptyList()
    private val linkedMinimumEdges = HashMap<DifferenceSystem, List<DifferenceEdge>>()

    fun prepareDiffnEndIndex(): Sequence<Unit> = sequence {
        val problem = stableSource ?: return@sequence
        if (diffnEndIndex != null) return@sequence
        val index = DiffnEndIndex()
        val differenceSystems = ArrayList<DifferenceSystem>()
        val variableRectangles = ArrayList<Diffn>()
        for ((id, factor) in problem.factors.withIndex()) {
            when (factor) {
                is Diffn -> {
                    index.addRectangles(factor)
                    if (factor.varSize) variableRectangles.add(factor)
                }
                is DifferenceSystem -> if (!factor.privateVertices) differenceSystems.add(factor)
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (variableRectangles.isEmpty()) {
            diffnEndIndex = index
            return@sequence
        }
        for ((id, factor) in problem.factors.withIndex()) {
            if (factor is Linear) index.addRow(id, factor)
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (differenceSystems.isNotEmpty()) {
            val extents = LinkedHashSet<DifferenceExtentLink>()
            for ((id, factor) in variableRectangles.withIndex()) {
                index.links(factor)?.let { ends ->
                    appendExtents(extents, factor.xs, factor.widthVars, ends.x)
                    appendExtents(extents, factor.ys, factor.heightVars, ends.y)
                }
                if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            yieldAll(index.prepareExtentAliases(problem, extents))
            diffnExtentLinks = extents.toList()
            if (extents.isNotEmpty()) {
                for (system in differenceSystems) yieldAll(prepareLinkedMinima(problem, system))
            }
        }
        diffnEndIndex = index
    }

    private fun prepareLinkedMinima(problem: Problem, system: DifferenceSystem): Sequence<Unit> = sequence {
        val vertices = IntHashSet()
        val unconditional = HashMap<Pair<Int, Int>, Long>()
        for ((index, edge) in system.edges.withIndex()) {
            if (edge.source != DifferenceFragment.ZERO) vertices.add(edge.source)
            if (edge.target != DifferenceFragment.ZERO) vertices.add(edge.target)
            if (edge.source != DifferenceFragment.ZERO && edge.target != DifferenceFragment.ZERO &&
                edge.guard == DifferenceEdge.ALWAYS && index !in system.indexGuards
            ) {
                val key = edge.source to edge.target
                unconditional[key] = minOf(unconditional[key] ?: Long.MAX_VALUE, edge.bound)
            }
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        val room = IncrementalDifferenceGraph.weightRoom(vertices.size + 1)
        val tighter = LinkedHashMap<Pair<Int, Int>, DifferenceEdge>()
        val bounds = problem.intBounds
        for ((index, link) in diffnExtentLinks.withIndex()) {
            if ((index + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            if (link.finish !in vertices || link.origin !in vertices) continue
            if (!bounds.hasLower(link.dimension)) continue
            val minimum = bounds.lower(link.dimension)
            val bound = subExactOrNull(link.offset, minimum) ?: continue
            if (bound < -room || bound > room) continue
            val key = link.finish to link.origin
            val previous = tighter[key]?.bound ?: unconditional[key] ?: Long.MAX_VALUE
            if (bound < previous) tighter[key] = DifferenceEdge(link.finish, link.origin, bound)
        }
        if (tighter.isNotEmpty()) {
            val edges = ArrayList<DifferenceEdge>(system.edges.size + tighter.size)
            for (edge in system.edges) {
                edges.add(edge)
                if (edges.size % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            for (edge in tighter.values) {
                edges.add(edge)
                if (edges.size % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            linkedMinimumEdges[system] = edges
        }
    }

    private fun appendExtents(
        out: MutableSet<DifferenceExtentLink>,
        origins: IntArray,
        dimensions: IntArray?,
        ends: Array<DiffnEndBounds?>,
    ) {
        if (dimensions == null) return
        for (slot in ends.indices) {
            val end = ends[slot]?.linked ?: continue
            out.add(DifferenceExtentLink(
                origins[slot], end.variable, dimensions[slot], end.cellOffset + 1, end.sumFactor, end.offsetFactor,
            ))
        }
    }

    fun diffnExtents(): List<DifferenceExtentLink> {
        if (diffnEndIndex == null) prepareDiffnEndIndex().forEach { }
        return diffnExtentLinks
    }

    fun differenceEdges(system: DifferenceSystem): List<DifferenceEdge> {
        if (diffnEndIndex == null) prepareDiffnEndIndex().forEach { }
        return linkedMinimumEdges[system] ?: system.edges
    }

    fun diffnEnds(factor: Diffn): DiffnEnds? {
        if (stableSource == null || !factor.varSize) return null
        if (diffnEndIndex == null) prepareDiffnEndIndex().forEach { }
        return checkNotNull(diffnEndIndex).links(factor)
    }

    fun tableCache(table: Table): TableGroupCache = tables.getOrPut(
        TableRelation(table.arity, table.tuples, table.hi),
    ) { TableGroupCache(table.arity, table.tuples, table.hi) }

    fun mddIndex(mdd: Mdd): MddTransitionIndex = diagrams.getOrPut(
        DiagramRelation(
            mdd.transitions, mdd.layerStarts, mdd.numStatesPerLayer, mdd.recordStride, mdd.initial, mdd.accepting,
        ),
    ) {
        MddTransitionIndex.build(mdd.transitions, mdd.layerStarts, mdd.numStatesPerLayer, mdd.recordStride)
    }

    // Arrays use reference identity: equal contents alone do not declare shared immutable relation data.
    @Suppress("AvoidReferentialEquality")
    private class TableRelation(val arity: Int, val tuples: LongArray, val hi: LongArray?) {
        override fun equals(other: Any?): Boolean =
            other is TableRelation && arity == other.arity && tuples === other.tuples && hi === other.hi

        override fun hashCode(): Int = arity xor tuples.hashCode() xor (hi?.hashCode() ?: 0)
    }

    @Suppress("AvoidReferentialEquality")
    private class DiagramRelation(
        val transitions: LongArray,
        val layerStarts: IntArray,
        val states: IntArray,
        val stride: Int,
        val initial: Int,
        val accepting: IntArray,
    ) {
        override fun equals(other: Any?): Boolean = other is DiagramRelation &&
            transitions === other.transitions && layerStarts === other.layerStarts && states === other.states &&
            stride == other.stride && initial == other.initial && accepting === other.accepting

        override fun hashCode(): Int = transitions.hashCode() xor layerStarts.hashCode() xor states.hashCode() xor
            stride xor initial xor accepting.hashCode()
    }
}
