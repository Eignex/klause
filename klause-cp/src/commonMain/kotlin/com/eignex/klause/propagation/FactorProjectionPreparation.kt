package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.factor.table.internals.MddTransitionIndex

@InternalKlauseApi
class FactorProjectionPreparation(private val problem: Problem) {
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

    internal fun diffnEnds(factor: Diffn): DiffnEnds? {
        if (!factor.varSize) return null
        if (diffnEndIndex == null) prepareDiffnEndIndex().forEach { }
        return checkNotNull(diffnEndIndex).links(factor)
    }

    internal fun tableCache(table: Table): TableGroupCache = tables.getOrPut(
        TableRelation(table.arity, table.tuples, table.hi),
    ) { TableGroupCache(table.arity, table.tuples, table.hi) }

    internal fun mddIndex(mdd: Mdd): MddTransitionIndex = diagrams.getOrPut(
        DiagramRelation(
            mdd.transitions, mdd.symbolHi, mdd.layerStarts, mdd.numStatesPerLayer, mdd.recordStride, mdd.initial,
            mdd.accepting,
        ),
    ) {
        MddTransitionIndex.build(
            mdd.transitions, mdd.layerStarts, mdd.numStatesPerLayer, mdd.recordStride, mdd.symbolHi,
        )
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
        val symbolHi: LongArray?,
        val layerStarts: IntArray,
        val states: IntArray,
        val stride: Int,
        val initial: Int,
        val accepting: IntArray,
    ) {
        override fun equals(other: Any?): Boolean = other is DiagramRelation &&
            transitions === other.transitions && symbolHi === other.symbolHi &&
            layerStarts === other.layerStarts && states === other.states &&
            stride == other.stride && initial == other.initial && accepting === other.accepting

        override fun hashCode(): Int = transitions.hashCode() xor (symbolHi?.hashCode() ?: 0) xor
            layerStarts.hashCode() xor states.hashCode() xor stride xor initial xor accepting.hashCode()
    }
}
