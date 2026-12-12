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

    internal class Drain(
        val slice: Int,
        val cursorBefore: Long,
        val inspected: Int,
        val sessionWork: Long,
        val branches: Long,
        val branchHash: Long,
        val entries: SharedClausePool.Drained,
    )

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

    fun nextDrain(session: PropagationSession, cursor: Long): Drain {
        expect(ReplayCheck.DrainAvailable, 1, if (drain < drains.size) 1 else 0)
        val item = drains[drain]
        expect(ReplayCheck.DrainSlice, item.slice.toLong(), ordinal.toLong())
        expect(ReplayCheck.Cursor, item.cursorBefore, cursor)
        expect(ReplayCheck.Branches, item.branches, branches)
        expect(ReplayCheck.BranchHash, item.branchHash, branchHash)
        expect(ReplayCheck.SessionWork, item.sessionWork, session.work)
        drain++
        inspected += item.inspected
        return item
    }

    fun imported(clause: SharedClause, origin: Int, admitted: Boolean) {
        expect(ReplayCheck.ClauseAdmission, 1, if (admitted) 1 else 0)
        clauses++
        clauseHash = mix(mix(clauseHash, clause.key), origin.toLong())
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

    fun offered(work: Long, repaid: Long) {
        offerWork = work
        expect(ReplayCheck.Repaid, slices[ordinal - 1].repaid, repaid)
        checkPrefix(offer, work)
        expect(ReplayCheck.DrainsConsumed, drains.size.toLong(), drain.toLong())
    }

    fun checked(status: Long) {
        verification = status
    }

    fun stats(): Map<String, Long> = mapOf(
        "satReplaySlice" to ordinal.toLong(),
        "satReplayDrains" to drain.toLong(),
        "satReplayInspected" to inspected,
        "satReplayBranches" to branches,
        "satReplayBranchHash" to branchHash,
        "satReplayClauses" to clauses,
        "satReplayClauseHash" to clauseHash,
        "satReplayModels" to models,
        "satReplayOfferWork" to offerWork,
        "satReplayVerification" to verification,
        "satReplayMismatch" to (failure?.check?.ordinal?.plus(1)?.toLong() ?: 0L),
        "satReplayExpected" to (failure?.expected ?: 0L),
        "satReplayActual" to (failure?.actual ?: 0L),
    )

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
            val clauses = input.map { item ->
                val data = item.jsonArray
                val bools = data[3].jsonArray.map { it.jsonPrimitive.long.toInt() }.toIntArray()
                val atoms = data[4].jsonArray.map { it.jsonPrimitive.long }.toLongArray()
                require(atoms.size % SharedClause.QUAD == 0)
                SharedClause(bools, atoms, data.number(1).toInt()).also { check(it.key == data.number(2)) }
            }
            val origins = IntArray(input.size) { input[it].jsonArray.number(0).toInt() }
            val after = row.number(2)
            return Drain(row.number(0).toInt(), row.number(1), inspected, row.number(4), row.number(5),
                row.number(6), SharedClausePool.Drained(clauses, origins, after))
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
}

internal class SatReplayMismatch(val check: ReplayCheck, val expected: Long, val actual: Long) :
    IllegalStateException("SAT replay ${check.name} expected $expected and observed $actual")
