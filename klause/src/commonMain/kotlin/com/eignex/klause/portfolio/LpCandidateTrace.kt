package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.SliceCandidateOrigin
import com.eignex.klause.backtrack.SliceLimit
import com.eignex.klause.backtrack.SlicePauseObserver
import com.eignex.klause.backtrack.SliceRootFixingPoint
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.lp.bounding.RootOpeningLpObserver
import com.eignex.klause.lp.bounding.RootOpeningLpTrace
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision

// Experimental LP-aggressive trace. Keep references to immutable portable clauses and encode them after the run.
internal class LpCandidateTrace : SearchBranchAttemptObserver, SlicePauseObserver, RootOpeningLpObserver {
    override val openingLpTrace = RootOpeningLpTrace()
    private val slices = ArrayList<Slice>(SLICE_LIMIT)
    private val imports = ArrayList<Import>(CLAUSE_LIMIT)
    private val firstRootChanges = ArrayList<RootChange>(WATCHED_INTEGERS.size)
    private var active: Slice? = null
    private var observedRootState: PropagationState? = null
    private var observedFifthSlice = false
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
        drain = 0L
    }

    fun beginDrain(nextCursor: Long, sessionWork: Long) {
        val slice = active ?: return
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
        if (slices.size != PAYLOAD_SLICE) return
        val words = clause.boolLits.size + clause.atomQuads.size
        if (imports.size == CLAUSE_LIMIT || words > PAYLOAD_WORD_LIMIT - payloadWords) {
            skippedClauses++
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
        }
    }

    fun checked(work: Long, accepted: Boolean) {
        val slice = active ?: return
        if (slice.checks++ == 0L) slice.firstCheckWork = work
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

    override fun onSliceCandidate(origin: SliceCandidateOrigin) {
        val slice = active ?: return
        if (slice.candidates++ == 0L) slice.firstCandidateOrigin = origin.ordinal.toLong()
    }

    override fun onRootFixingPoint(point: SliceRootFixingPoint, session: PropagationSession, work: Long) {
        val slice = active ?: return
        if (slice.fixings[point.ordinal] != null || session.problem.numBoolVars != 0) return
        val state = session.explanationState
        val variables = IntArray(ROOT_FIXING_LIMIT)
        val values = LongArray(ROOT_FIXING_LIMIT)
        var count = 0
        for (variable in 0 until session.problem.numIntVars) {
            val domain = state.intDomains[variable]
            if (state.intLevel[variable] > 0 || !domain.isFixed) continue
            if (count < ROOT_FIXING_LIMIT) {
                variables[count] = variable
                values[count] = domain.min
            }
            count++
        }
        slice.fixings[point.ordinal] = RootFixings(work, count, variables, values)
        if (slices.size == PAYLOAD_SLICE && point == SliceRootFixingPoint.ENTRY) {
            observedFifthSlice = true
            observedRootState = state
            state.onDiagnosticIntChange = { variable -> observeRootChange(session, slice, variable) }
        }
    }

    private fun observeRootChange(session: PropagationSession, slice: Slice, variable: Int) {
        if (variable !in WATCHED_INTEGERS || firstRootChanges.any { it.variable == variable }) return
        val state = session.explanationState
        val domain = state.intDomains[variable]
        if (state.intLevel[variable] > 0 || !domain.isFixed) return
        val entry = slice.fixings[SliceRootFixingPoint.ENTRY.ordinal] ?: return
        if ((0 until minOf(entry.count, ROOT_FIXING_LIMIT)).any { entry.variables[it] == variable }) return
        val lower = state.intMinReason[variable]
        val upper = state.intMaxReason[variable]
        firstRootChanges.add(RootChange(variable, domain.min, session.work, drain, slice.imported, attempts, commits,
            lower, upper, learnedClauseKey(session, lower), learnedClauseKey(session, upper)))
    }

    private fun learnedClauseKey(session: PropagationSession, factor: Int): Long? {
        val state = session.explanationState
        if (factor !in state.baseFactorCount until state.totalFactorCount) return null
        val clause = state.factorAt(factor) as? ClausePropagator ?: return null
        return session.asSharedClause(clause.literals, lbd = 0).key
    }

    fun finish(work: Long, millis: Long?, repaid: Long?) {
        val slice = active ?: return
        observedRootState?.onDiagnosticIntChange = null
        observedRootState = null
        slice.end = work
        slice.millis = millis ?: -1L
        slice.repaid = repaid ?: -1L
        slice.attemptEnd = attempts
        slice.commitEnd = commits
        slice.attemptEndHash = attemptHash
        slice.commitEndHash = commitHash
        active = null
    }

    fun stats(): Map<String, Long> = buildMap {
        openingLpTrace.record(this)
        put("lpCandidateTraceSlices", slices.size.toLong())
        put("lpCandidateTracePayloads", imports.size.toLong())
        put("lpCandidateTraceSkipped", skippedClauses)
        put("lpCandidateTraceTheoryDecisions", theoryDecisions)
        put("lpCandidateTraceFifthSliceObserved", if (observedFifthSlice) 1L else 0L)
        for (change in firstRootChanges) {
            val key = "lpCandidateTraceFifthRoot${change.variable}"
            put(key + "Value", change.value)
            put(key + "SessionWork", change.sessionWork)
            put(key + "Drain", change.drain)
            put(key + "Imports", change.imports)
            put(key + "Attempts", change.attempts)
            put(key + "Commits", change.commits)
            put(key + "LowerReason", change.lowerReason.toLong())
            put(key + "UpperReason", change.upperReason.toLong())
            change.lowerKey?.let { put(key + "LowerKey", it) }
            change.upperKey?.let { put(key + "UpperKey", it) }
        }
        for ((index, slice) in slices.withIndex()) {
            val key = "lpCandidateTraceSlice${index + 1}"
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
            put(key + "Models", slice.models)
            put(key + "Candidates", slice.candidates)
            put(key + "FirstCandidateOrigin", slice.firstCandidateOrigin)
            put(key + "FirstModelAttempts", slice.firstModelAttempts)
            put(key + "FirstModelCommits", slice.firstModelCommits)
            put(key + "FirstModelAttemptHash", slice.firstModelAttemptHash)
            put(key + "FirstModelCommitHash", slice.firstModelCommitHash)
            put(key + "Checks", slice.checks)
            put(key + "FirstCheckWork", slice.firstCheckWork)
            put(key + "AcceptedChecks", slice.acceptedChecks)
            for ((point, fixing) in slice.fixings.withIndex()) {
                fixing ?: continue
                val prefix = key + "RootFixing$point"
                put(prefix + "Work", fixing.work)
                put(prefix + "Count", fixing.count.toLong())
                for (entry in 0 until minOf(fixing.count, ROOT_FIXING_LIMIT)) {
                    put(prefix + "Variable$entry", fixing.variables[entry].toLong())
                    put(prefix + "Value$entry", fixing.values[entry])
                }
            }
        }
        for ((index, entry) in imports.withIndex()) {
            val key = "lpCandidateTracePayload$index"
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
        var models = 0L
        var candidates = 0L
        var firstCandidateOrigin = -1L
        var firstModelAttempts = -1L
        var firstModelCommits = -1L
        var firstModelAttemptHash = 0L
        var firstModelCommitHash = 0L
        var checks = 0L
        var firstCheckWork = -1L
        var acceptedChecks = 0L
        val fixings = arrayOfNulls<RootFixings>(SliceRootFixingPoint.entries.size)
    }

    private class RootFixings(val work: Long, val count: Int, val variables: IntArray, val values: LongArray)

    private class RootChange(
        val variable: Int,
        val value: Long,
        val sessionWork: Long,
        val drain: Long,
        val imports: Long,
        val attempts: Long,
        val commits: Long,
        val lowerReason: Int,
        val upperReason: Int,
        val lowerKey: Long?,
        val upperKey: Long?,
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

    companion object {
        val WATCHED_INTEGERS = setOf(1161, 1267, 1271, 1273)
        private const val SLICE_LIMIT = 8
        private const val PAYLOAD_SLICE = 5
        private const val CLAUSE_LIMIT = 512
        private const val PAYLOAD_WORD_LIMIT = 16_384
        private const val ROOT_FIXING_LIMIT = 32
    }
}
