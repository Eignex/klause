package com.eignex.klause.portfolio

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.factorAt

// Keep one receipt per identified unit. Factor ids can move during compaction, so match reasons by portable content.
internal class SelectorSharedUnitTrace {
    private val units = ArrayList<UnitReceipt>(4)
    private val awaitingBranch = ArrayList<UnitReceipt>(4)
    private val awaitingCommit = ArrayList<UnitReceipt>(4)

    fun imported(session: PropagationSession, slice: Int, drain: Long, clause: SharedClause, origin: Int) {
        val atom = clause.atomQuads
        if (clause.boolLits.isNotEmpty() || atom.size != SharedClause.QUAD ||
            atom[1] != 0L || atom[2] != 1L || atom[3] != 1L
        ) return
        val column = atom[0].toInt()
        if (column !in trackedColumns || units.any { it.column == column }) return
        val state = session.explanationState
        val factor = state.totalFactorCount - 1
        val pending = state.learned.pendingAttach
        val queued = (0 until pending.size).any { pending[it] == factor }
        val unit = UnitReceipt(session, column, slice, drain, clause.key, origin, queued, reading(session, column))
        units.add(unit)
        awaitingBranch.add(unit)
    }

    fun beforeBranch(session: PropagationSession?, slice: Int, level: Int) {
        if (session == null || awaitingBranch.isEmpty()) return
        for (unit in awaitingBranch) {
            if (unit.session !== session) continue
            unit.before = BranchReading(slice, level, reading(session, unit.column))
            awaitingCommit.add(unit)
        }
        awaitingBranch.clear()
    }

    fun afterCommit(session: PropagationSession?, slice: Int, level: Int) {
        if (session == null || awaitingCommit.isEmpty()) return
        for (unit in awaitingCommit) {
            if (unit.session !== session) continue
            unit.after = BranchReading(slice, level, reading(session, unit.column))
        }
        awaitingCommit.clear()
    }

    fun stats(): Map<String, Long> = buildMap {
        for (unit in units) {
            val key = "selectorUnitTrace" + unit.column
            put(key + "Slice", unit.slice.toLong())
            put(key + "Drain", unit.drain)
            put(key + "Key", unit.key)
            put(key + "Origin", unit.origin.toLong())
            put(key + "Queued", if (unit.queued) 1L else 0L)
            record(key + "Import", unit.imported)
            unit.before?.let { recordBranch(key + "Before", it) }
            unit.after?.let { recordBranch(key + "After", it) }
        }
    }

    private fun MutableMap<String, Long>.recordBranch(key: String, branch: BranchReading) {
        put(key + "Slice", branch.slice.toLong())
        put(key + "SharedLevel", branch.level.toLong())
        record(key, branch.reading)
    }

    private fun MutableMap<String, Long>.record(key: String, reading: Reading) {
        put(key + "Lower", reading.lower)
        put(key + "Upper", reading.upper)
        put(key + "NativeLevel", reading.level.toLong())
        put(key + "UpperLevel", reading.upperLevel.toLong())
        put(key + "UpperReason", reading.upperReason.toLong())
        reading.upperKey?.let { put(key + "UpperKey", it) }
    }

    private fun reading(session: PropagationSession, column: Int): Reading {
        val state = session.explanationState
        val domain = state.intDomains[column]
        val upper = state.intMaxReason[column]
        val clause = if (upper in state.baseFactorCount until state.totalFactorCount) {
            state.factorAt(upper) as? ClausePropagator
        } else null
        val reasonKey = clause?.let { session.asSharedClause(it.literals, lbd = 0).key }
        return Reading(domain.min, domain.max, state.intLevel[column], state.intMaxLevel[column], upper, reasonKey)
    }

    private class UnitReceipt(
        val session: PropagationSession,
        val column: Int,
        val slice: Int,
        val drain: Long,
        val key: Long,
        val origin: Int,
        val queued: Boolean,
        val imported: Reading,
    ) {
        var before: BranchReading? = null
        var after: BranchReading? = null
    }

    private class BranchReading(val slice: Int, val level: Int, val reading: Reading)

    private class Reading(
        val lower: Long,
        val upper: Long,
        val level: Int,
        val upperLevel: Int,
        val upperReason: Int,
        val upperKey: Long?,
    )

    private companion object {
        val trackedColumns = setOf(933, 990, 1194, 1267)
    }
}
