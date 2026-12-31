package com.eignex.klause.localsearch.factor.scheduling

import com.eignex.klause.factor.scheduling.DIFFN_RELOCATION_AFFECTED_CAP
import com.eignex.klause.factor.scheduling.DIFFN_RELOCATION_PROBE_CAP
import com.eignex.klause.factor.scheduling.DIFFN_RELOCATION_RECTANGLE_CAP
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.scheduling.RELOCATION_MOVE_CAP
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.solution.Move
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull

internal class DiffnRelocations(
    private val boxes: Diffn,
    factorId: Int,
    private val state: LocalSearchState,
    private val sink: MoveSink,
) {
    private var emitted = 0
    private var probes = 0
    private val boundCompletion = EnvelopeCompletion(state, sink, factorId)

    fun propose() {
        val start = state.rng.nextInt(boxes.n)
        val axis = state.rng.nextBoolean()
        repeat(DIFFN_RELOCATION_RECTANGLE_CAP.coerceAtMost(boxes.n)) { offset ->
            if (emitted >= RELOCATION_MOVE_CAP || probes >= DIFFN_RELOCATION_PROBE_CAP) return
            val i = (start + offset) % boxes.n
            val j = state.rng.nextInt(boxes.n)
            proposeAxis(i, j, axis)
            proposeAxis(i, j, !axis)
        }
    }

    private fun proposeAxis(i: Int, j: Int, horizontal: Boolean) {
        val positions = if (horizontal) boxes.xs else boxes.ys
        val sizes = if (horizontal) boxes.widths else boxes.heights
        val variables = if (horizontal) boxes.widthVars else boxes.heightVars
        fun size(k: Int) = if (variables == null) sizes[k] else state.assignment.intValue(variables[k])
        val vi = positions[i]
        if (!sink.allowsInt(vi)) return
        val ci = state.assignment.intValue(vi)
        offer(Move.IntSet(vi, state.rootDomains[vi].min))
        if (i == j) return
        val vj = positions[j]
        val cj = state.assignment.intValue(vj)
        val si = size(i)
        val sj = size(j)
        addExactOrNull(cj, sj)?.let { offer(Move.IntSet(vi, it)) }
        subExactOrNull(cj, si)?.let { offer(Move.IntSet(vi, it)) }
        offer(Move.IntSet(vi, cj))
        // Reorder unequal footprints as one transition; either independent write can overlap.
        val lower = minOf(ci, cj)
        addExactOrNull(lower, si)?.let { offer(Move.IntSet(vi, lower), Move.IntSet(vj, it)) }
        addExactOrNull(lower, sj)?.let { offer(Move.IntSet(vj, lower), Move.IntSet(vi, it)) }
        // Translate the pair without closing its internal gap.
        val roomI = subExactOrNull(ci, state.rootDomains[vi].min)
        val roomJ = subExactOrNull(cj, state.rootDomains[vj].min)
        if (roomI != null && roomJ != null) {
            val shift = minOf(roomI, roomJ)
            if (shift > 0L) {
                subExactOrNull(ci, shift)?.let { ti ->
                    subExactOrNull(cj, shift)?.let { tj -> offer(Move.IntSet(vi, ti), Move.IntSet(vj, tj)) }
                }
            }
        }
    }

    private fun offer(first: Move.IntSet, second: Move.IntSet? = null) {
        if (emitted >= RELOCATION_MOVE_CAP || probes >= DIFFN_RELOCATION_PROBE_CAP) return
        if (second != null && first.varId == second.varId && first.newValue != second.newValue) return
        val parts = ArrayList<Move.IntSet>(2)
        fun add(part: Move.IntSet): Boolean {
            if (state.assignment.intValue(part.varId) == part.newValue) return true
            if (!sink.allowsInt(part.varId) || part.newValue !in state.rootDomains[part.varId]) return false
            return parts.add(part)
        }
        if (!add(first) || (second != null && first.varId != second.varId && !add(second))) return
        if (parts.isEmpty()) return
        probes++
        if (!feasible(parts)) return
        val completed = boundCompletion.complete(parts)
        sink.addCompound(if (completed === parts || feasible(completed)) completed else parts)
        emitted++
    }

    // Every rectangle reading a changed position or size needs checking against the same final
    // compound assignment. Bounded affected-set admission prevents partial geometry grading.
    private fun feasible(parts: List<Move.IntSet>): Boolean {
        val affected = IntArray(DIFFN_RELOCATION_AFFECTED_CAP)
        var count = 0
        for (i in 0 until boxes.n) {
            if (parts.none { boxes.uses(i, it.varId) }) continue
            if (count == DIFFN_RELOCATION_AFFECTED_CAP) return false
            affected[count++] = i
        }
        fun read(v: Int) = parts.firstOrNull { it.varId == v }?.newValue ?: state.assignment.intValue(v)
        for (index in 0 until count) {
            val i = affected[index]
            boxes.rectangle(i, ::read) { x, y, w, h ->
                for (j in 0 until boxes.n) {
                    if (j == i) continue
                    boxes.rectangle(j, ::read) { xj, yj, wj, hj ->
                        if (boxes.overlaps(x, y, w, h, xj, yj, wj, hj)) return false
                    }
                }
            }
        }
        return true
    }

    private fun Diffn.uses(i: Int, v: Int): Boolean =
        v == xs[i] || v == ys[i] || v == widthVars?.get(i) || v == heightVars?.get(i)
}
