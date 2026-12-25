package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.linear.AffineSingletons.AffineCandidate
import com.eignex.klause.presolve.linear.AffineSingletons.PivotScan
import com.eignex.klause.presolve.linear.AffineSingletons.candidateInSlot
import com.eignex.klause.util.siftHeapDown
import com.eignex.klause.util.siftHeapUp
import com.eignex.util.collections.LongArrayList

// Cheapest fill-in first, by the Markowitz count (degree(x) - 1) * partners (H. M. Markowitz, "The
// Elimination Form of the Inverse and Its Application to Linear Programming", Management Science
// 1957, https://doi.org/10.1287/mnsc.3.3.255). Heap keys go stale as folds change degrees, so a popped
// candidate whose current cost exceeds its key is re-queued.
internal class AffinePivotQueue(private val pivots: PivotScan) {
    private val state = pivots.state
    private val scan = pivots.scan
    private val workWeight = state.matrix.tuning.affineWorkWeight
    private val scanAbort = state.matrix.tuning.affineScanAbort
    private val heap = PivotHeap()
    private var seeded = false
    private var promotionsQueued = 0

    fun next(): AffineCandidate? {
        if (!seeded) {
            if (!seed()) return null
            seeded = true
        }
        if (!queuePromotions()) return null
        var rejected = 0
        while (!heap.isEmpty()) {
            if (scan.poll()) return null
            scan.charge(workWeight)
            if (rejected >= scanAbort) return null
            val key = heap.peekCost()
            val id = heap.popId()
            val cand = pivots.candidateInSlot(id)
            if (scan.stopped) return null
            if (cand == null) {
                rejected++
                continue
            }
            val cost = markowitzCost(state, cand)
            if (cost > key) {
                heap.push(cost, id)
                continue
            }
            rejected = 0
            return cand
        }
        return null
    }

    fun requeue(definitionId: Int) {
        val est = estimatedCost(definitionId) ?: return
        heap.push(est, definitionId)
    }

    private fun seed(): Boolean {
        var count = 0
        var id = state.nextEqId(0)
        while (id < state.size) {
            scan.charge(1L)
            if (scan.poll()) return false
            count++
            id = state.nextEqId(id + 1)
        }
        heap.reserve(count)
        id = state.nextEqId(0)
        while (id < state.size) {
            if (scan.poll()) return false
            val est = estimatedCost(id) ?: return false
            heap.push(est, id)
            id = state.nextEqId(id + 1)
        }
        promotionsQueued = state.promotedCount()
        return true
    }

    private fun queuePromotions(): Boolean {
        val n = state.promotedCount()
        while (promotionsQueued < n) {
            if (scan.poll()) return false
            val id = state.promotedAt(promotionsQueued++)
            val est = estimatedCost(id) ?: return false
            heap.push(est, id)
        }
        return true
    }

    private fun estimatedCost(id: Int): Long? {
        val row = state.readDefinition(id, scan) ?: return 0L
        var minDegree = Int.MAX_VALUE
        for (xi in 0 until row.size) {
            scan.charge(1L)
            if (scan.poll()) return null
            if (!pivots.admits(row, xi)) continue
            val degree = state.degreeOf(Term.intVar(row.refs[xi]))
            if (degree < minDegree) minDegree = degree
            val cx = row.coeffs[xi]
            if (cx != 1L && cx != -1L) continue
            return (degree - 1).coerceAtLeast(0).toLong() * (row.size - 1)
        }
        if (minDegree == Int.MAX_VALUE) return 0L
        return (minDegree - 1).coerceAtLeast(0).toLong() * (row.size - 1)
    }
}

private fun markowitzCost(state: MatrixAffineState, cand: AffineCandidate): Long =
    (state.degreeOf(cand.x) - 1).coerceAtLeast(0).toLong() * cand.termVars.size

private class PivotHeap {
    private var entries = LongArrayList(0)

    fun isEmpty(): Boolean = entries.size == 0

    fun reserve(n: Int) {
        if (n > 0 && entries.size == 0) entries = LongArrayList(n)
    }

    fun push(cost: Long, id: Int) {
        entries.add(pack(cost, id))
        siftHeapUp(entries.size - 1, { a, b -> entries[a] < entries[b] }, { a, b -> swap(a, b) })
    }

    fun peekCost(): Long = entries[0] ushr ID_BITS

    fun popId(): Int {
        val top = entries[0]
        val last = entries.size - 1
        entries[0] = entries[last]
        entries.truncateTo(last)
        siftHeapDown(0, last, { a, b -> entries[a] < entries[b] }, { a, b -> swap(a, b) })
        return (top and ID_MASK).toInt()
    }

    private fun swap(a: Int, b: Int) {
        val t = entries[a]
        entries[a] = entries[b]
        entries[b] = t
    }

    private fun pack(cost: Long, id: Int): Long = (cost.coerceIn(0L, MAX_COST) shl ID_BITS) or id.toLong()

    private companion object {
        const val ID_BITS = 32
        const val ID_MASK = 0xFFFFFFFFL
        const val MAX_COST = Int.MAX_VALUE.toLong()
    }
}
