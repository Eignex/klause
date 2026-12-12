package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet

// Each pass retains the input of its last completed miss. New factor slots and readers of changed
// root domains are the only rows whose local rules can yield a different result.
internal class ChangedPresolveRows(private val session: PresolveSession) {
    class Selection(val denseRows: IntArray?, internal val mark: PresolveSession.ChangeMark)

    private class Miss(val pass: PresolvePass, var factors: PresolveSession.ChangeMark) {
        val columns = IntHashSet()
    }

    private val misses = ArrayList<Miss>()

    fun select(pass: PresolvePass, token: ExecutionControl): Selection? =
        PresolveScan(token).use { scan -> selectWithin(pass, scan)?.takeUnless { scan() } }

    private fun selectWithin(pass: PresolvePass, scan: PresolveScan): Selection? {
        val current = session.changeMark()
        val before = misses.firstOrNull { it.pass == pass } ?: return Selection(null, current)
        // A conflicted session exposes its saved pre-conflict domains instead of the propagation array.
        if (session.markStale(before.factors) || session.infeasible) return Selection(null, current)

        if (pass == PresolvePass.REDUCE_DIOPHANTINE) {
            val unitsChanged = session.changedBooleanUnitsSince(before.factors, scan) ?: return null
            if (unitsChanged) return Selection(null, current)
        }
        val dirty = IntHashSet()
        session.forEachAddedIdSince(before.factors) { id ->
            if (!visit(scan)) return null
            if (session.factorAt(id) != null) dirty.add(id)
        }
        before.columns.forEach { v ->
            if (!visit(scan)) return null
            session.occurrences.forEachIntReader(v, { if (!visit(scan)) return null }) { id, _ ->
                dirty.add(id)
            }
        }
        val live = session.passFactorIds()
        if (dirty.isEmpty()) return Selection(intArrayOf(), current)
        val searchWork = (Int.SIZE_BITS - live.size.countLeadingZeroBits()).toLong()
        val lookup = dirty.size * searchWork
        if (lookup > live.size) return Selection(null, current)
        if (scan.poll()) return null
        if (scan.admission?.quotaAvailable?.let { 2L * lookup >= it } == true) return Selection(null, current)
        val stable = dirty.toIntArray()
        stable.sort()
        scan.charge(lookup)
        val dense = IntArray(stable.size) { i ->
            if (scan.poll()) return null
            scan.charge(searchWork)
            live.binarySearchInt(stable[i])
        }
        return Selection(dense, current)
    }

    fun complete(pass: PresolvePass, selection: Selection) {
        if (session.infeasible) return
        if (misses.isEmpty()) {
            session.observeRootIntChanges { v ->
                for (i in misses.indices) misses[i].columns.add(v)
            }
        }
        val miss = misses.firstOrNull { it.pass == pass }
        if (miss == null) {
            misses.add(Miss(pass, selection.mark))
        } else {
            miss.factors = selection.mark
            miss.columns.clear()
        }
    }

    private fun visit(scan: PresolveScan): Boolean {
        if (scan.poll()) return false
        scan.charge(1L)
        return true
    }
}

// An invocation without a budget can still stop on a one-shot execution predicate.
internal class RowScanStop(private val parent: ExecutionControl) : ExecutionControl(parent) {
    var stopped: Boolean = false
        private set

    override val containingStop get() = parent

    override fun isCancelled(): Boolean {
        if (!stopped) stopped = parent()
        return stopped
    }
}
