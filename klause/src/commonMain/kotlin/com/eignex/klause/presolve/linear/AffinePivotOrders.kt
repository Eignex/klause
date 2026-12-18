package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.AffinePivotOrder
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveScan
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList

internal object AffinePivotOrders {

    fun new(
        policy: AffinePivotOrder,
        state: MatrixAffineState,
        eliminated: BooleanArray,
        objectiveIntVars: IntHashSet,
        capWide: Boolean,
        pivotable: ((MatrixRow.LongRow, Int) -> Boolean)?,
        scan: PresolveScan,
    ): AffineSingletons.PivotOrder = when (policy) {
        AffinePivotOrder.STABLE_ID ->
            StableIdOrder(state, eliminated, objectiveIntVars, capWide, pivotable, scan)

        AffinePivotOrder.MARKOWITZ ->
            MarkowitzOrder(state, eliminated, objectiveIntVars, capWide, pivotable, scan)

        AffinePivotOrder.REWRITE_COST ->
            MarkowitzOrder(state, eliminated, objectiveIntVars, capWide, pivotable, scan, minimizeRewrite = true)
    }

    private class StableIdOrder(
        private val state: MatrixAffineState,
        private val eliminated: BooleanArray,
        private val objectiveIntVars: IntHashSet,
        private val capWide: Boolean,
        private val pivotable: ((MatrixRow.LongRow, Int) -> Boolean)?,
        private val scan: PresolveScan,
    ) : AffineSingletons.PivotOrder {
        private var scanFrom = 0

        override fun next(): AffineSingletons.AffineCandidate? = AffineSingletons.findAffineCandidate(
            state,
            scanFrom,
            eliminated,
            objectiveIntVars,
            capWide,
            pivotable,
            scan,
        )

        override fun onFolded(minRewrittenId: Int) {
            scanFrom = minRewrittenId
        }

        override fun onRejected(definitionId: Int) {
            scanFrom = definitionId
        }
    }

    // Cheapest fill-in first, by the Markowitz count (degree(x) - 1) * partners (H. M. Markowitz, "The
    // Elimination Form of the Inverse and Its Application to Linear Programming", Management Science
    // 1957, https://doi.org/10.1287/mnsc.3.3.255). Heap keys go stale as folds change degrees, so a popped
    // candidate whose current cost exceeds its key is re-queued.
    private class MarkowitzOrder(
        private val state: MatrixAffineState,
        private val eliminated: BooleanArray,
        private val objectiveIntVars: IntHashSet,
        private val capWide: Boolean,
        private val pivotable: ((MatrixRow.LongRow, Int) -> Boolean)?,
        private val scan: PresolveScan,
        private val minimizeRewrite: Boolean = false,
    ) : AffineSingletons.PivotOrder {
        private val heap = PivotHeap()
        private var seeded = false
        private var promotionsQueued = 0

        override fun next(): AffineSingletons.AffineCandidate? {
            if (!seeded) {
                if (!seed()) return null
                seeded = true
            }
            if (!queuePromotions()) return null
            var rejected = 0
            while (!heap.isEmpty()) {
                if (scan.poll()) return null
                scan.charge(AFFINE_WORK_WEIGHT)
                if (rejected >= AFFINE_SCAN_ABORT) return null
                val key = heap.peekCost()
                val id = heap.popId()
                val cand = AffineSingletons.candidateInSlot(
                    state,
                    id,
                    eliminated,
                    objectiveIntVars,
                    capWide,
                    pivotable,
                    scan,
                    minimizeRewrite,
                )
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

        override fun onFolded(minRewrittenId: Int) = Unit

        override fun onRejected(definitionId: Int) {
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
                val x = Term.intVar(row.refs[xi])
                if (eliminated[x] || x in objectiveIntVars) continue
                if (pivotable != null && !pivotable(row, xi)) continue
                val degree = state.degreeOf(x)
                if (degree < minDegree) minDegree = degree
                val cx = row.coeffs[xi]
                if (cx != 1L && cx != -1L) continue
                return (degree - 1).coerceAtLeast(0).toLong() * (row.size - 1)
            }
            if (minDegree == Int.MAX_VALUE) return 0L
            return (minDegree - 1).coerceAtLeast(0).toLong() * (row.size - 1)
        }
    }

    private fun markowitzCost(state: MatrixAffineState, cand: AffineSingletons.AffineCandidate): Long =
        (state.degreeOf(cand.x) - 1).coerceAtLeast(0).toLong() * cand.termVars.size

    private class PivotHeap {
        private var entries = LongArrayList(0)

        fun isEmpty(): Boolean = entries.size == 0

        fun reserve(n: Int) {
            if (n > 0 && entries.size == 0) entries = LongArrayList(n)
        }

        fun push(cost: Long, id: Int) {
            entries.add(pack(cost, id))
            var i = entries.size - 1
            while (i > 0) {
                val parent = (i - 1) / 2
                if (entries[parent] <= entries[i]) break
                swap(i, parent)
                i = parent
            }
        }

        fun peekCost(): Long = entries[0] ushr ID_BITS

        fun popId(): Int {
            val top = entries[0]
            val last = entries.size - 1
            entries[0] = entries[last]
            entries.truncateTo(last)
            siftDown()
            return (top and ID_MASK).toInt()
        }

        private fun siftDown() {
            var i = 0
            while (true) {
                val left = 2 * i + 1
                if (left >= entries.size) break
                val right = left + 1
                val child = if (right < entries.size && entries[right] < entries[left]) right else left
                if (entries[i] <= entries[child]) break
                swap(i, child)
                i = child
            }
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

    private const val AFFINE_SCAN_ABORT = 200_000
}
