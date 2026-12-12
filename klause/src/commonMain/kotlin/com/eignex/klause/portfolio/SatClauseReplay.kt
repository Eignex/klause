package com.eignex.klause.portfolio

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long

internal class SatClauseReplay private constructor(
    val integers: Int,
    val factors: Int,
    val seed: Long,
    val slices: List<Slice>,
    private val drains: List<Drain>,
    private val offer: Prefix,
) : SearchBranchAttemptObserver {
    internal class Slice(
        val grant: Long,
        val millis: Long,
        val repaid: Long,
        val start: Prefix,
        val end: Prefix,
    )

    private class Drain(
        val slice: Int,
        val cursorBefore: Long,
        val cursorAfter: Long,
        val inspected: Int,
        val sessionWork: Long,
        val branches: Long,
        val branchHash: Long,
        val entries: Map<Int, Input>,
    )

    private class Input(val origin: Int, val clause: SharedClause)

    private class DrainWork(val archived: Long, val raw: Long, val publication: Long)

    internal class Prefix(
        val work: Long,
        val branches: Long,
        val branchHash: Long,
        val clauses: Long,
        val clauseHash: Long,
        val models: Long,
    )

    private var ordinal = 0
    private var drain = 0
    private var branches = 0L
    private var branchHash = 1L
    private var clauses = 0L
    private var clauseHash = 1L
    private var models = 0L
    private var offerWork = -1L
    private var verification = 0L
    private var inspected = 0L
    private var publicationWork = 0L
    private val drainWork = ArrayList<DrainWork>()
    private var failure: SatReplayMismatch? = null

    fun begin(index: Int, work: Long) {
        ordinal = index + 1
        checkPrefix(slices[index].start, work)
    }

    fun finish(work: Long, repaid: Long) {
        val slice = slices[ordinal - 1]
        expect(ReplayCheck.Repaid, slice.repaid, repaid)
        checkPrefix(slice.end, work)
    }

    fun nextDrain(session: PropagationSession, cursor: Long, pool: SharedClausePool): SharedClausePool.Drained {
        expect(ReplayCheck.DrainAvailable, 1, if (drain < drains.size) 1 else 0)
        val item = drains[drain]
        expect(ReplayCheck.DrainSlice, item.slice.toLong(), ordinal.toLong())
        expect(ReplayCheck.Cursor, item.cursorBefore, cursor)
        expect(ReplayCheck.Branches, item.branches, branches)
        expect(ReplayCheck.BranchHash, item.branchHash, branchHash)
        drainWork.add(DrainWork(item.sessionWork, session.work, publicationWork))
        val present = pool.drainSince(cursor)
        if (present.clauses.size > item.inspected) {
            expect(ReplayCheck.Inspected, item.inspected.toLong(), present.clauses.size.toLong())
        }
        // Unrecorded duplicate bodies must come from the receiver's own prior exports.
        for (index in present.clauses.size until item.inspected) {
            val input = item.entries[index]
            expect(ReplayCheck.MissingPoolInput, 1, if (input != null) 1 else 0)
            val added = checkNotNull(input).let { pool.publish(listOf(it.clause), it.origin) }
            expect(ReplayCheck.PeerPublication, 1, added.toLong())
        }
        val replay = pool.drainSince(cursor)
        expect(ReplayCheck.Inspected, item.inspected.toLong(), replay.clauses.size.toLong())
        expect(ReplayCheck.Cursor, item.cursorAfter, replay.cursor)
        drain++
        inspected += item.inspected
        return replay
    }

    fun imported(index: Int, clause: SharedClause, origin: Int, admitted: Boolean) {
        val expected = drains[drain - 1].entries[index]
        expect(ReplayCheck.ClauseAdmission, if (expected != null) 1 else 0, if (admitted) 1 else 0)
        if (expected == null) return
        expect(ReplayCheck.InputOrigin, expected.origin.toLong(), origin.toLong())
        expect(ReplayCheck.InputKey, expected.clause.key, clause.key)
        val same = expected.clause.lbd == clause.lbd && expected.clause.boolLits.contentEquals(clause.boolLits) &&
            expected.clause.atomQuads.contentEquals(clause.atomQuads)
        expect(ReplayCheck.InputBody, 1, if (same) 1 else 0)
        clauses++
        clauseHash = mix(mix(clauseHash, clause.key), origin.toLong())
    }

    fun publishedWork() {
        publicationWork++
    }

    override fun onAttempt(decision: SearchDecision, context: SearchContext) = Unit

    override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
        branches++
        val prefix = mix(branchHash, decisionLevel.toLong())
        branchHash = when (decision) {
            is SearchDecision.Bool -> mix(mix(prefix, 0), decision.literal.toLong())
            is SearchDecision.IntAtMost -> mix(mix(mix(prefix, 1), decision.variable.toLong()), decision.upper)
            is SearchDecision.IntAtLeast -> mix(mix(mix(prefix, 2), decision.variable.toLong()), decision.lower)
            is SearchDecision.IntEqual -> mix(mix(mix(prefix, 3), decision.variable.toLong()), decision.value)
            is SearchDecision.Theory -> mix(prefix, 4)
        }
    }

    override fun onModel(model: AssembledSearchModel) {
        models++
    }

    fun offered(work: Long) {
        offerWork = work
        checkPrefix(offer, work)
        expect(ReplayCheck.DrainsConsumed, drains.size.toLong(), drain.toLong())
    }

    fun finishOfferSlice(repaid: Long) {
        expect(ReplayCheck.Repaid, slices[ordinal - 1].repaid, repaid)
    }

    fun checked(status: Long) {
        verification = status
    }

    fun stats(): Map<String, Long> = buildMap {
        put("satReplaySlice", ordinal.toLong())
        put("satReplayDrains", drain.toLong())
        put("satReplayInspected", inspected)
        put("satReplayBranches", branches)
        put("satReplayBranchHash", branchHash)
        put("satReplayClauses", clauses)
        put("satReplayClauseHash", clauseHash)
        put("satReplayModels", models)
        put("satReplayOfferWork", offerWork)
        put("satReplayVerification", verification)
        put("satReplayMismatch", (failure?.check?.ordinal?.plus(1)?.toLong() ?: 0L))
        put("satReplayExpected", (failure?.expected ?: 0L))
        put("satReplayActual", (failure?.actual ?: 0L))
        put("satReplayPublicationWork", publicationWork)
        put("satReplayDrainWorkRows", drainWork.size.toLong())
        for ((index, work) in drainWork.withIndex()) {
            val key = "satReplayDrainWork" + index
            put(key + "Archived", work.archived)
            put(key + "Raw", work.raw)
            put(key + "Publication", work.publication)
        }
    }

    private fun checkPrefix(prefix: Prefix, work: Long) {
        expect(ReplayCheck.Work, prefix.work, work)
        expect(ReplayCheck.Branches, prefix.branches, branches)
        expect(ReplayCheck.BranchHash, prefix.branchHash, branchHash)
        expect(ReplayCheck.Clauses, prefix.clauses, clauses)
        expect(ReplayCheck.ClauseHash, prefix.clauseHash, clauseHash)
        expect(ReplayCheck.Models, prefix.models, models)
    }

    private fun expect(check: ReplayCheck, expected: Long, actual: Long) {
        if (expected != actual) {
            val mismatch = SatReplayMismatch(check, expected, actual)
            failure = mismatch
            throw mismatch
        }
    }

    private fun mix(hash: Long, value: Long): Long = (hash xor value) * 1_099_511_628_211L

    internal companion object {
        fun parse(source: String): SatClauseReplay {
            require(source.length <= 110_000) { "SAT replay input is too large" }
            val record = Json.parseToJsonElement(source).jsonArray
            val slices = record[3].jsonArray.map {
                val row = it.jsonArray
                Slice(row.number(0), row.number(1), row.number(2), prefix(row[3].jsonArray),
                    prefix(row[4].jsonArray))
            }
            require(slices.isNotEmpty() && slices.size <= 64)
            val drains = record[4].jsonArray.map { parseDrain(it.jsonArray) }
            require(drains.size <= 1_024 && drains.sumOf { it.inspected } <= 64_000)
            return SatClauseReplay(record.number(0).toInt(), record.number(1).toInt(), record.number(2), slices,
                drains, prefix(record[5].jsonArray))
        }

        private fun prefix(values: JsonArray): Prefix = Prefix(values.number(0), values.number(1), values.number(2),
            values.number(3), values.number(4), values.number(5))

        private fun parseDrain(row: JsonArray): Drain {
            val input = row[7].jsonArray
            val inspected = row.number(3).toInt()
            require(inspected >= input.size && input.size <= 1_024)
            val entries = input.associate { item ->
                val data = item.jsonArray
                val index = data.number(0).toInt()
                require(index in 0 until inspected)
                val bools = data[4].jsonArray.map { it.jsonPrimitive.long.toInt() }.toIntArray()
                val atoms = data[5].jsonArray.map { it.jsonPrimitive.long }.toLongArray()
                require(atoms.size % SharedClause.QUAD == 0)
                val clause = SharedClause(bools, atoms, data.number(2).toInt())
                check(clause.key == data.number(3))
                index to Input(data.number(1).toInt(), clause)
            }
            require(entries.size == input.size)
            return Drain(row.number(0).toInt(), row.number(1), row.number(2), inspected, row.number(4),
                row.number(5), row.number(6), entries)
        }

        private fun JsonArray.number(index: Int): Long = this[index].jsonPrimitive.long
    }
}

internal enum class ReplayCheck {
    Work,
    Branches,
    BranchHash,
    Clauses,
    ClauseHash,
    Models,
    Repaid,
    DrainAvailable,
    DrainSlice,
    Cursor,
    SessionWork,
    ClauseAdmission,
    DrainsConsumed,
    Inspected,
    MissingPoolInput,
    PeerPublication,
    InputOrigin,
    InputKey,
    InputBody,
}

internal class SatReplayMismatch(val check: ReplayCheck, val expected: Long, val actual: Long) :
    IllegalStateException("SAT replay ${check.name} expected $expected and observed $actual")
