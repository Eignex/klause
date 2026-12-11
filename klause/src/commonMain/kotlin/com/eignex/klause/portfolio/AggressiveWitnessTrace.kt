package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.RootWorkBoundary
import com.eignex.klause.backtrack.SliceLimit
import com.eignex.klause.backtrack.SlicePauseObserver
import com.eignex.klause.backtrack.WitnessOrigin
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision

// Experimental LP-aggressive witness trace. Keep references to immutable portable clauses and encode them after the run.
internal class AggressiveWitnessTrace : SearchBranchAttemptObserver, SlicePauseObserver {
    private val slices = ArrayList<Slice>(SLICE_LIMIT)
    private val imports = ArrayList<Import>(CLAUSE_LIMIT)
    private var active: Slice? = null
    private var session: PropagationSession? = null
    private var generation = 0L
    private var drain = 0L
    private var cursor = 0L
    private var drainWork = 0L
    private var attempts = 0L
    private var commits = 0L
    private var attemptHash = 1L
    private var commitHash = 1L
    private var payloadWords = 0
    private var skippedClauses = 0L
    private var theoryDecisions = 0L

    fun begin(segment: Long, offer: Long, work: Long) {
        if (slices.size == SLICE_LIMIT) return
        val slice = Slice(segment, offer, work, attempts, commits, attemptHash, commitHash)
        slices.add(slice)
        active = slice
        slice.rootBefore = root()
        drain = 0L
    }

    fun beginDrain(session: PropagationSession, nextCursor: Long, sessionWork: Long) {
        val slice = active ?: return
        if (this.session?.sharingIdentity !== session.sharingIdentity) generation++
        this.session = session
        if (slice.drains == 0L) slice.rootAtFirstDrain = root()
        drain++
        slice.drains = drain
        slice.drainHash = mix(mix(slice.drainHash, nextCursor), sessionWork)
        cursor = nextCursor
        drainWork = sessionWork
    }

    fun imported(clause: SharedClause, origin: Int) {
        val slice = active ?: return
        slice.imported++
        var digest = mix(mix(mix(slice.importHash, origin.toLong()), clause.key), clause.lbd.toLong())
        digest = mix(digest, clause.boolLits.size.toLong())
        for (lit in clause.boolLits) digest = mix(digest, lit.toLong())
        digest = mix(digest, clause.atomQuads.size.toLong())
        for (word in clause.atomQuads) digest = mix(digest, word)
        slice.importHash = digest
        val words = clause.boolLits.size + clause.atomQuads.size
        if (imports.size == CLAUSE_LIMIT || words > PAYLOAD_WORD_LIMIT - payloadWords) {
            skippedClauses++
            slice.skipped++
            return
        }
        payloadWords += words
        imports.add(Import(slices.size, drain, cursor, drainWork, attempts, commits, attemptHash, commitHash,
            clause, origin))
    }

    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
        if (active == null) return
        attempts++
        attemptHash = digest(attemptHash, decision, context.decisionLevel)
    }

    override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
        if (active == null) return
        commits++
        commitHash = digest(commitHash, decision, decisionLevel)
    }

    override fun onModel(model: AssembledSearchModel) {
        val slice = active ?: return
        if (slice.models++ == 0L) {
            slice.firstModelAttempts = attempts
            slice.firstModelCommits = commits
            slice.firstModelAttemptHash = attemptHash
            slice.firstModelCommitHash = commitHash
            slice.rootAtFirstModel = root()
        }
    }

    override fun onWitnessOrigin(origin: WitnessOrigin) {
        val slice = active ?: return
        if (slice.firstOrigin < 0L) slice.firstOrigin = origin.ordinal.toLong()
    }

    override fun onRootWork(boundary: RootWorkBoundary, settled: Long, lp: Long, cp: Long, roundingPending: Boolean) {
        val slice = active ?: return
        slice.rootWork[boundary.ordinal] = RootWork(settled, lp, cp, roundingPending)
    }

    fun offered(work: Long) {
        val slice = active ?: return
        if (slice.offers++ == 0L) {
            slice.firstOfferWork = work
            slice.firstOfferImports = slice.imported
            slice.firstOfferDrains = slice.drains
            slice.firstOfferAttempts = attempts
            slice.firstOfferCommits = commits
            slice.firstOfferAttemptHash = attemptHash
            slice.firstOfferCommitHash = commitHash
        }
    }

    fun checked(work: Long, accepted: Boolean) {
        val slice = active ?: return
        if (slice.checks++ == 0L) {
            slice.firstCheckWork = work
            slice.rootAtFirstCheck = root()
        }
        if (accepted) slice.acceptedChecks++
    }

    override fun onSlicePause(limit: SliceLimit?) {
        active?.pauseLimit = when (limit) {
            null -> 0L
            SliceLimit.WORK -> 1L
            SliceLimit.ELAPSED -> 2L
            SliceLimit.UNADMITTED -> 3L
        }
    }

    fun finish(work: Long, millis: Long?, repaid: Long?) {
        val slice = active ?: return
        slice.end = work
        slice.millis = millis ?: -1L
        slice.repaid = repaid ?: -1L
        slice.attemptEnd = attempts
        slice.commitEnd = commits
        slice.attemptEndHash = attemptHash
        slice.commitEndHash = commitHash
        slice.rootAfter = root()
        active = null
    }

    private fun root(): Root? {
        val current = session ?: return null
        val state = current.explanationState
        val columns = IntArray(ROOT_ENTRY_LIMIT)
        val values = LongArray(ROOT_ENTRY_LIMIT)
        var fixed = 0
        var fixedBooleans = 0
        for (v in 0 until current.problem.numBoolVars) {
            if (state.boolValues[v] != null && state.boolLevel[v] <= 0) fixedBooleans++
        }
        for (v in 0 until current.problem.numIntVars) {
            val domain = state.intDomains[v]
            if (state.intLevel[v] > 0 || !domain.isFixed) continue
            if (fixed < ROOT_ENTRY_LIMIT) {
                columns[fixed] = v
                values[fixed] = domain.min
            }
            fixed++
        }
        return Root(generation, current.work, fixed, fixedBooleans, columns, values)
    }

    private fun MutableMap<String, Long>.recordRoot(key: String, root: Root?) {
        if (root == null) return
        put(key + "Generation", root.generation)
        put(key + "Work", root.work)
        put(key + "Ints", root.fixed.toLong())
        put(key + "Bools", root.fixedBooleans.toLong())
        for (i in 0 until minOf(root.fixed, ROOT_ENTRY_LIMIT)) {
            put(key + "Column$i", root.columns[i].toLong())
            put(key + "Value$i", root.values[i])
        }
    }

    fun stats(): Map<String, Long> = buildMap {
        put("aggressiveWitnessTraceSlices", slices.size.toLong())
        put("aggressiveWitnessTracePayloads", imports.size.toLong())
        put("aggressiveWitnessTraceSkipped", skippedClauses)
        put("aggressiveWitnessTraceTheoryDecisions", theoryDecisions)
        for ((index, slice) in slices.withIndex()) {
            val key = "aggressiveWitnessTraceSlice${index + 1}"
            put(key + "Segment", slice.segment)
            put(key + "Offer", slice.offer)
            put(key + "Before", slice.before)
            put(key + "End", slice.end)
            put(key + "Millis", slice.millis)
            put(key + "Repaid", slice.repaid)
            put(key + "PauseLimit", slice.pauseLimit)
            put(key + "AttemptStart", slice.attemptStart)
            put(key + "CommitStart", slice.commitStart)
            put(key + "AttemptStartHash", slice.attemptStartHash)
            put(key + "CommitStartHash", slice.commitStartHash)
            put(key + "AttemptEnd", slice.attemptEnd)
            put(key + "CommitEnd", slice.commitEnd)
            put(key + "AttemptEndHash", slice.attemptEndHash)
            put(key + "CommitEndHash", slice.commitEndHash)
            put(key + "Drains", slice.drains)
            put(key + "DrainHash", slice.drainHash)
            put(key + "Imports", slice.imported)
            put(key + "ImportHash", slice.importHash)
            put(key + "Skipped", slice.skipped)
            put(key + "Models", slice.models)
            put(key + "FirstModelAttempts", slice.firstModelAttempts)
            put(key + "FirstModelCommits", slice.firstModelCommits)
            put(key + "FirstModelAttemptHash", slice.firstModelAttemptHash)
            put(key + "FirstModelCommitHash", slice.firstModelCommitHash)
            put(key + "Offers", slice.offers)
            put(key + "FirstOrigin", slice.firstOrigin)
            put(key + "FirstOfferWork", slice.firstOfferWork)
            put(key + "FirstOfferImports", slice.firstOfferImports)
            put(key + "FirstOfferDrains", slice.firstOfferDrains)
            put(key + "FirstOfferAttempts", slice.firstOfferAttempts)
            put(key + "FirstOfferCommits", slice.firstOfferCommits)
            put(key + "FirstOfferAttemptHash", slice.firstOfferAttemptHash)
            put(key + "FirstOfferCommitHash", slice.firstOfferCommitHash)
            put(key + "Checks", slice.checks)
            put(key + "FirstCheckWork", slice.firstCheckWork)
            put(key + "AcceptedChecks", slice.acceptedChecks)
            for (boundary in RootWorkBoundary.entries) {
                val reading = slice.rootWork[boundary.ordinal] ?: continue
                val stem = key + "RootWork" + boundary.name
                put(stem + "Settled", reading.settled)
                put(stem + "Lp", reading.lp)
                put(stem + "Cp", reading.cp)
                put(stem + "RoundingPending", if (reading.roundingPending) 1L else 0L)
            }
            recordRoot(key + "RootBefore", slice.rootBefore)
            recordRoot(key + "RootDrain", slice.rootAtFirstDrain)
            recordRoot(key + "RootModel", slice.rootAtFirstModel)
            recordRoot(key + "RootCheck", slice.rootAtFirstCheck)
            recordRoot(key + "RootAfter", slice.rootAfter)
        }
        for ((index, entry) in imports.withIndex()) {
            val key = "aggressiveWitnessTracePayload$index"
            put(key + "Slice", entry.slice.toLong())
            put(key + "Drain", entry.drain)
            put(key + "Cursor", entry.cursor)
            put(key + "SessionWork", entry.sessionWork)
            put(key + "Attempts", entry.attempts)
            put(key + "Commits", entry.commits)
            put(key + "AttemptHash", entry.attemptHash)
            put(key + "CommitHash", entry.commitHash)
            put(key + "Origin", entry.origin.toLong())
            put(key + "Key", entry.clause.key)
            put(key + "Lbd", entry.clause.lbd.toLong())
            put(key + "Bools", entry.clause.boolLits.size.toLong())
            put(key + "Atoms", entry.clause.atomQuads.size.toLong())
            for ((word, value) in entry.clause.boolLits.withIndex()) put(key + "Bool$word", value.toLong())
            for ((word, value) in entry.clause.atomQuads.withIndex()) put(key + "Atom$word", value)
        }
    }

    private fun digest(hash: Long, decision: SearchDecision, level: Int): Long {
        val prefix = mix(hash, level.toLong())
        return when (decision) {
            is SearchDecision.Bool -> mix(mix(prefix, 0), decision.literal.toLong())
            is SearchDecision.IntAtMost -> mix(mix(mix(prefix, 1), decision.variable.toLong()), decision.upper)
            is SearchDecision.IntAtLeast -> mix(mix(mix(prefix, 2), decision.variable.toLong()), decision.lower)
            is SearchDecision.IntEqual -> mix(mix(mix(prefix, 3), decision.variable.toLong()), decision.value)
            is SearchDecision.Theory -> {
                theoryDecisions++
                mix(prefix, 4)
            }
        }
    }

    private fun mix(hash: Long, value: Long): Long = (hash xor value) * 1_099_511_628_211L

    private class Slice(
        val segment: Long,
        val offer: Long,
        val before: Long,
        val attemptStart: Long,
        val commitStart: Long,
        val attemptStartHash: Long,
        val commitStartHash: Long,
    ) {
        var end = -1L
        var millis = -1L
        var repaid = -1L
        var pauseLimit = -1L
        var attemptEnd = 0L
        var commitEnd = 0L
        var attemptEndHash = 0L
        var commitEndHash = 0L
        var drains = 0L
        var drainHash = 1L
        var imported = 0L
        var importHash = 1L
        var skipped = 0L
        var models = 0L
        var firstModelAttempts = -1L
        var firstModelCommits = -1L
        var firstModelAttemptHash = 0L
        var firstModelCommitHash = 0L
        var offers = 0L
        var firstOrigin = -1L
        var firstOfferWork = -1L
        var firstOfferImports = -1L
        var firstOfferDrains = -1L
        var firstOfferAttempts = -1L
        var firstOfferCommits = -1L
        var firstOfferAttemptHash = 0L
        var firstOfferCommitHash = 0L
        var checks = 0L
        var firstCheckWork = -1L
        var acceptedChecks = 0L
        val rootWork = arrayOfNulls<RootWork>(RootWorkBoundary.entries.size)
        var rootBefore: Root? = null
        var rootAtFirstDrain: Root? = null
        var rootAtFirstModel: Root? = null
        var rootAtFirstCheck: Root? = null
        var rootAfter: Root? = null
    }

    private class RootWork(val settled: Long, val lp: Long, val cp: Long, val roundingPending: Boolean)

    private class Root(
        val generation: Long,
        val work: Long,
        val fixed: Int,
        val fixedBooleans: Int,
        val columns: IntArray,
        val values: LongArray,
    )

    private class Import(
        val slice: Int,
        val drain: Long,
        val cursor: Long,
        val sessionWork: Long,
        val attempts: Long,
        val commits: Long,
        val attemptHash: Long,
        val commitHash: Long,
        val clause: SharedClause,
        val origin: Int,
    )

    private companion object {
        const val SLICE_LIMIT = 10
        const val CLAUSE_LIMIT = 1_024
        const val PAYLOAD_WORD_LIMIT = 16_384
        const val ROOT_ENTRY_LIMIT = 64
    }
}
