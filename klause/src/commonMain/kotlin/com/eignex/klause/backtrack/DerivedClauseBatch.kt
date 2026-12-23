package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.storage.borrowBackingArray
import com.eignex.util.collections.storage.primitiveCapacityBytes

// Root-derived clauses waiting to take the place of the learned clauses in `dropped`.
internal class DerivedClauseBatch {
    val dropped = IntHashSet()
    private val rows = ArrayList<IntArray>()
    private val lbds = IntArrayList()
    private val origins = IntArrayList()
    private var attached = 0

    fun replace(session: PropagationSession, index: Int, literals: IntArray) {
        rows.add(literals)
        lbds.add(minOf(session.learnedClauseLbd(index), literals.size))
        origins.add(session.learnedClauseOrigin(index))
        dropped.add(index)
    }

    fun retainedMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.ownedReferences(rows, rows.size.toLong(), protected)
        for (row in rows) {
            sample.step()
            sample.owned(row, row.size.toLong() * Int.SIZE_BYTES, protected)
        }
        val lbdData = lbds.borrowBackingArray()
        val originData = origins.borrowBackingArray()
        sample.owned(lbdData, lbdData.size.toLong() * Int.SIZE_BYTES, protected)
        sample.owned(originData, originData.size.toLong() * Int.SIZE_BYTES, protected)
        sample.owned(dropped, dropped.primitiveCapacityBytes, protected)
    }

    // Retires nothing until every replacement is attached. False when the budget ran out first; a later call resumes.
    fun install(session: PropagationSession, budget: InprocessingBudget): Boolean {
        while (attached < rows.size) {
            val row = rows[attached]
            if (!budget.visit(row.size * 2 + 1)) return false
            val before = session.work
            session.addRootDerivedClause(Clause(row), lbds[attached], origins[attached], false)
            budget.note("AttachmentWork", session.work - before + row.size * 2 + 1L)
            budget.note("Shortened")
            attached++
        }
        if (dropped.isEmpty()) return true
        if (budget.stopped()) return false
        val before = session.work
        session.forgetLearnedClauses { index, _ -> index !in dropped }
        budget.note("RetirementWork", session.work - before)
        return true
    }
}
