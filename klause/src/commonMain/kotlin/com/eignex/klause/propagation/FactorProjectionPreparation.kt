package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.factor.table.internals.MddTransitionIndex

internal class FactorProjectionPreparation(private val problem: Problem) {
    private val tables = HashMap<TableRelation, TableGroupCache>()
    private val diagrams = HashMap<DiagramRelation, MddTransitionIndex>()
    private var diffnEndIndex: DiffnEndIndex? = null

    fun prepareDiffnEndIndex(): Sequence<Unit> = sequence {
        if (diffnEndIndex != null) return@sequence
        val index = DiffnEndIndex()
        var hasVariableRectangles = false
        for ((id, factor) in problem.factors.withIndex()) {
            if (factor is Diffn) {
                index.addRectangles(factor)
                if (factor.varSize) hasVariableRectangles = true
            }
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (!hasVariableRectangles) {
            diffnEndIndex = index
            return@sequence
        }
        for ((id, factor) in problem.factors.withIndex()) {
            if (factor is Linear && factor.isPlainIntegerRow) index.addRow(id, factor)
            if ((id + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        diffnEndIndex = index
    }

    fun diffnEnds(factor: Diffn): DiffnEnds? {
        if (!factor.varSize) return null
        if (diffnEndIndex == null) prepareDiffnEndIndex().forEach { }
        return checkNotNull(diffnEndIndex).links(factor)
    }

    fun tableCache(table: Table): TableGroupCache = tables.getOrPut(
        TableRelation(table.arity, table.tuples, table.hi),
    ) { TableGroupCache(table.arity, table.tuples, table.hi) }

    fun mddIndex(mdd: Mdd): MddTransitionIndex =
        diagrams.getOrPut(DiagramRelation(mdd)) { MddTransitionIndex.build(mdd) }

    // Arrays use reference identity: equal contents alone do not declare shared immutable relation data.
    @Suppress("AvoidReferentialEquality")
    private class TableRelation(val arity: Int, val tuples: LongArray, val hi: LongArray?) {
        override fun equals(other: Any?): Boolean =
            other is TableRelation && arity == other.arity && tuples === other.tuples && hi === other.hi

        override fun hashCode(): Int = arity xor tuples.hashCode() xor (hi?.hashCode() ?: 0)
    }

    @Suppress("AvoidReferentialEquality")
    private class DiagramRelation(private val diagram: Mdd) {
        override fun equals(other: Any?): Boolean = other is DiagramRelation && with(diagram) {
            val that = other.diagram
            transitions === that.transitions && symbolHi === that.symbolHi &&
                layerStarts === that.layerStarts && numStatesPerLayer === that.numStatesPerLayer &&
                recordStride == that.recordStride && initial == that.initial && accepting === that.accepting
        }

        override fun hashCode(): Int = with(diagram) {
            transitions.hashCode() xor (symbolHi?.hashCode() ?: 0) xor layerStarts.hashCode() xor
                numStatesPerLayer.hashCode() xor recordStride xor initial xor accepting.hashCode()
        }
    }
}
