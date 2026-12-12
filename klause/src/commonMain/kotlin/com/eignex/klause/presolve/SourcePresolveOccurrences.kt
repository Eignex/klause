package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList

// The source host replaces immutable models. Stable slots translate each delta's dense factor indices.
internal class SourcePresolveOccurrences private constructor(
    private val slots: ArrayList<Factor?>,
    private val liveIds: IntArrayList,
    val index: PresolveOccurrenceIndex,
) {
    // The host discards this owner if the change cannot be installed completely.
    fun apply(delta: SourceDelta, cancellation: ExecutionControl): Boolean {
        if (delta.droppedIndices.isEmpty() && delta.addedFactors.isEmpty()) return true
        return metered(cancellation) { scan ->
            val visit = { visit(scan) }
            for (position in delta.droppedIndices) {
                visit()
                val slot = liveIds[position]
                val removed = slots[slot] ?: continue
                index.dropped(slot, removed, visit)
                slots[slot] = null
            }
            if (delta.droppedIndices.isNotEmpty()) {
                var kept = 0
                for (i in 0 until liveIds.size) {
                    visit()
                    val slot = liveIds[i]
                    if (slots[slot] != null) liveIds[kept++] = slot
                }
                liveIds.truncateTo(kept)
            }
            for (factor in delta.addedFactors) {
                visit()
                val id = slots.size
                slots.add(factor)
                liveIds.add(id)
                index.added(id, factor, visit)
            }
            true
        } ?: false
    }

    companion object {
        fun build(problem: Problem, cancellation: ExecutionControl): SourcePresolveOccurrences? =
            metered(cancellation) { scan ->
                visit(scan, 2L * problem.numFactors + problem.numIntVars)
                val slots = ArrayList<Factor?>(problem.numFactors)
                val liveIds = IntArrayList(problem.numFactors)
                for (id in problem.factors.indices) {
                    visit(scan)
                    slots.add(problem.factors[id])
                    liveIds.add(id)
                }
                val index = PresolveOccurrenceIndex(problem.numIntVars, problem.numBoolVars, slots) { visit(scan) }
                SourcePresolveOccurrences(slots, liveIds, index)
            }

        private class Interrupted : RuntimeException()

        private fun visit(scan: ScanMeter, work: Long = 1L) {
            if (!scan.visit(work)) throw Interrupted()
        }

        private fun <T> metered(cancellation: ExecutionControl, run: (ScanMeter) -> T): T? {
            val scan = ScanMeter(cancellation)
            return try {
                if (!scan.check()) null else run(scan).takeIf { scan.check() }
            } catch (_: Interrupted) {
                null
            } finally {
                scan.flush()
                if (scan.stopped) cancellation()
            }
        }
    }
}
