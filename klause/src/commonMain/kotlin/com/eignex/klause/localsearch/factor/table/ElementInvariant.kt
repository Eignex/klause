package com.eignex.klause.localsearch.factor.table

import com.eignex.klause.factor.table.ELEMENT_MAX_EXTRA_POSITIONS
import com.eignex.klause.factor.table.ELEMENT_MAX_EXTRA_REPAIRS
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.util.numbers.saturatedDistance
import com.eignex.util.numbers.saturatedSub

internal class ElementInvariant(
    private val idx: Int,
    private val result: Int,
    private val arr: LongArray,
    private val arrIsVars: Boolean,
    private val indexOffset: Int,
) : Invariant {

    override fun initialize(state: LocalSearchState, factorId: Int) {
        // Preserve the state's matching-index cursor across cost recomputation.
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val first = indexOffset.toLong()
        val idxVal = state.assignment.intValue(idx)
        if (idxVal < first || idxVal > first + arr.size - 1L) return true
        val p = (idxVal - first).toInt()
        return state.assignment.intValue(result) != entry(state, p)
    }

    private fun entry(state: LocalSearchState, position: Int): Long =
        if (arrIsVars) state.assignment.intValue(arr[position].toInt()) else arr[position]

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val len = arr.size
        val idxVal = state.assignment.intValue(idx)
        val resultVal = state.assignment.intValue(result)
        val cap = state.violationSoftCap
        return elementDegreeAt(idxVal, resultVal, len, indexOffset, cap) { entry(state, it) }
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val len = arr.size
        val curIdx = state.assignment.intValue(idx)
        val curResult = state.assignment.intValue(result)
        val newIdx = if (intVar == idx) newValue else curIdx
        val newResult = if (intVar == result) newValue else curResult
        val cap = state.violationSoftCap
        val newDeg = elementDegreeAt(newIdx, newResult, len, indexOffset, cap) { pos ->
            if (arrIsVars && arr[pos].toInt() == intVar) newValue else entry(state, pos)
        }
        val oldDeg = elementDegreeAt(curIdx, curResult, len, indexOffset, cap) { entry(state, it) }
        return newDeg - oldDeg
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val len = arr.size
        val idxVal = state.assignment.intValue(idx)
        val first = indexOffset.toLong()
        val last = first + len - 1L
        val idxDom = state.rootDomains[idx]
        val resultVal = state.assignment.intValue(result)
        val inRange = idxVal in first..last
        val ev = if (inRange) entry(state, (idxVal - first).toInt()) else Long.MIN_VALUE
        if (inRange && resultVal == ev) return

        if (inRange) {
            if (ev in state.rootDomains[result]) sink.addChannelingIntSet(state, result, ev)
            if (arrIsVars) {
                val sel = arr[(idxVal - first).toInt()].toInt()
                if (resultVal in state.rootDomains[sel]) sink.addChannelingIntSet(state, sel, resultVal)
            }
        } else {
            val target = idxDom.clamp(if (idxVal < first) first else last)
            if (target in idxDom && target != idxVal) sink.addElementIndexSet(state, idx, target)
        }
        var firstMatch = -1
        for (p in 0 until len) {
            state.checkScoringWork()
            if (entry(state, p) == resultVal) {
                val cand = indexOffset.toLong() + p
                if (cand != idxVal && cand in idxDom && sink.addElementIndexSet(state, idx, cand)) {
                    firstMatch = p
                    break
                }
            }
        }
        if (firstMatch >= 0) proposeAlternativeIndexes(state, factorId, sink, firstMatch)
    }

    private fun proposeAlternativeIndexes(
        state: LocalSearchState,
        factorId: Int,
        sink: MoveSink,
        firstMatch: Int,
    ) {
        val network = state.invariants
        if (network?.isDefinedInt(idx) == true &&
            network.linearDefinition(idx) == null && !network.hasExtremumRepair(idx)
        ) return
        val alternatives = sink.alternativeRepairs ?: sink
        alternatives.proposer = sink.proposer
        val idxVal = state.assignment.intValue(idx)
        val resultVal = state.assignment.intValue(result)
        var attempts = 0
        for (i in 0 until minOf(arr.size, ELEMENT_MAX_EXTRA_POSITIONS)) {
            val position = state.intPayload[factorId]
            state.intPayload[factorId] = if (position + 1 == arr.size) 0 else position + 1
            if (position == firstMatch) continue
            val target = indexOffset.toLong() + position
            if (entry(state, position) != resultVal || target == idxVal || target !in state.rootDomains[idx]) continue
            alternatives.addElementIndexSet(state, idx, target)
            attempts++
            if (attempts >= ELEMENT_MAX_EXTRA_REPAIRS) return
        }
    }
}

private inline fun elementDegreeAt(
    idxVal: Long,
    resultVal: Long,
    len: Int,
    indexOffset: Int,
    softCap: Int,
    elemAt: (pos: Int) -> Long,
): Int {
    val first = indexOffset.toLong()
    val last = first + len - 1L
    if (idxVal < first) return compressViolation(saturatedSub(first, idxVal), softCap)
    if (idxVal > last) return compressViolation(saturatedSub(idxVal, last), softCap)
    val ev = elemAt((idxVal - first).toInt())
    return compressViolation(saturatedDistance(resultVal, ev), softCap)
}
