package com.eignex.klause.presolve

import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.AtomicCells
import com.eignex.util.concurrent.ExecutionScope
import kotlin.time.TimeSource

// The coordinator owns the version, grants, dirty set, metrics and reconstruction stack. A pass
// can have at most one live analysis. A changed input wakes a pass without a round boundary.
internal class ContinuousPresolve(
    private val host: MatrixRoundHost,
    private val passes: List<PresolvePass>,
    private val base: BakedProblem?,
    private val parent: PresolveBudget,
    private val scope: ExecutionScope,
    private val stop: ExecutionControl,
    private val tuning: PresolveTuning,
    private val grant: Long,
) {
    private val lane = if (base == null) PresolveLane.SOURCE else PresolveLane.FINITE
    private val current get() = checkNotNull(host.matrix)
    private val published = AtomicCells.newReference(current)
    private val fired = linkedSetOf<PresolvePass>()
    private val pending = linkedSetOf<PresolvePass>()
    private val active = mutableSetOf<PresolvePass>()
    private val beforeProbing = mutableSetOf<PresolvePass>()
    private val states = mutableMapOf<PresolvePass, MatrixPassState>()
    private val visits = mutableMapOf<PresolvePass, Int>()
    private val cooldown = PresolveRoundEngine.Cooldown(tuning)
    private val retries = mutableSetOf<PresolvePass>()
    private var deferredElimination = false
    private var extendedElimination = false
    private var reserved = 0L
    private var deductionEpoch = 0L
    private var refuted = false
    private var tasksNs = 0L
    private var maxVisits = 0

    private fun key(pass: PresolvePass) = when (pass) {
        PresolvePass.BREAK_OBJECTIVE_SYMMETRIES -> PresolvePass.BREAK_SYMMETRIES
        else -> pass
    }

    private fun free(): Long = (minOf(parent.remaining(), stop.admission?.quotaAvailable ?: 0L) - reserved)
        .coerceAtLeast(0L)

    fun run(ready: List<PresolvePass>, maxRounds: Int): PresolveRoundEngine.Result {
        val start = TimeSource.Monotonic.markNow()
        val before = parent.lastInvocation
        current.freeze()
        parent.recordRound()
        maxVisits = maxRounds
        pending.addAll(ready)
        ready.filterTo(beforeProbing) { it.timing == PresolveTiming.FAST || it == PresolvePass.DUAL_FIX }
        PassQueue<Trial>(scope, stop).run(
            stopped = { refuted || stop.presolveStoppedImmediately() },
            next = ::next,
            short = { it.pass.timing == PresolveTiming.FAST },
            first = { it.pass == PresolvePass.SUBSTITUTE_BINARY_COLUMNS },
            analyze = { task, token -> task.run(token) },
            commit = ::commit,
            abandon = { settle(it, publish = false) },
        )
        check(reserved == 0L)
        parent.lastInvocation?.takeIf { it !== before }?.let {
            it.matrixAnalysis = it.matrixAnalysis + mapOf(
                "Windows" to 1L, "WindowNs" to start.elapsedNow().inWholeNanoseconds, "TaskNs" to tasksNs,
            )
        }
        return PresolveRoundEngine.Result(fired.toList(), refuted)
    }

    // Only the first cheap visits hold back expensive probing. Other passes can still fill the pool.
    private fun mayStart(pass: PresolvePass): Boolean {
        if (key(pass) in active || !cooldown.due(pass, host.changedUnits(), current.numBoolVars)) return false
        if (!host.isEligible(pass)) return false
        if (pass != PresolvePass.PROBE && pass != PresolvePass.PROBE_OPEN_RANGES) return true
        return beforeProbing.none { it in active || (it in pending && host.isEligible(it)) }
    }

    private fun next(): Trial? {
        // A source pass gets another opportunity on the finite root. There, protect the
        // final elimination retry from competing writers since resolvents cannot replay.
        val elimination = PresolvePass.ELIMINATE_BOOL_VARS
        val pass = pending.firstOrNull { !(deferredElimination && it == elimination) && mayStart(it) }
            ?: elimination.takeIf { deferredElimination && active.isEmpty() && host.isEligible(it) }
            ?: return null
        val share = minOf(grant, free())
        if (share <= current.snapshotWork()) return null
        if (pass == elimination) deferredElimination = false
        pending.remove(pass)
        active.add(key(pass))
        reserved += share
        parent.recordPass(pass)
        return Trial(pass, share)
    }

    private inner class Trial(val pass: PresolvePass, val share: Long) {
        val input = current
        val size = host.modelSize()
        val startUnits = host.changedUnits()
        val epoch = deductionEpoch
        val budget = PresolveBudget(share).also { it.tuning = tuning }
        val state = states.getOrPut(key(pass)) { MatrixPassState(base != null, passes, base) }
        private val recovered = state.recoveredIntegerStructure
        private val symmetry = state.clausalSymmetryPosted
        private val context = host.ctx
        var output: PresolveMatrix? = null
        var result: MatrixPassResult? = null
        var elapsed = 0L
        var copied = 0L
        var rowVisits = 0L
        var interrupted = false
        var obsolete = false

        fun reset() {
            states[key(pass)] = MatrixPassState(base != null, passes, base).also {
                it.recoveredIntegerStructure = recovered
                it.clausalSymmetryPosted = symmetry
            }
        }

        fun run(control: ExecutionControl) {
            val start = TimeSource.Monotonic.markNow()
            // Eliminations and restrictions cannot be replayed. Keep independent deductions
            // running, but stop a private rewrite as soon as its input has been superseded.
            val stop = if (pass.preservesSolutionSet) control else control or ExecutionControl {
                if (published.load() !== input) obsolete = true
                obsolete
            }
            val token = budget.orSpent(stop)
            val snapshot = input.fork(token) ?: run {
                if (obsolete) {
                    result = MatrixPassResult.INTERRUPTED
                    output = input
                }
                return
            }
            copied = budget.spent()
            if (pass == PresolvePass.SUBSUME_CLAUSES) snapshot.clauseEdits = mutableListOf()
            val local = context.withCancellation(token).withPresolveBudget(budget).also { it.passScope = null }
            val observation = PresolveInvocation(pass.id, lane, input.source.presolveSize())
            budget.activeInvocation = observation
            try {
                result = if (pass == PresolvePass.SUBSTITUTE_BINARY_COLUMNS) {
                    val sub = BinaryColumnSubstitution.substituteOnMatrix(snapshot, local.objectiveIntVars, token)
                    MatrixPassResult(sub.changed, snapshot.infeasible, sub.interrupted, sub)
                } else {
                    pass.applyMatrix(snapshot, state, local, token)
                }
                output = snapshot
            } finally {
                budget.activeInvocation = null
                rowVisits = observation.rowVisits
                interrupted = observation.interrupted
                elapsed = start.elapsedNow().inWholeNanoseconds
            }
        }
    }

    private fun commit(task: Trial) {
        settle(task, publish = true)
    }

    private fun settle(task: Trial, publish: Boolean) {
        reserved -= task.share
        active.remove(key(task.pass))
        beforeProbing.remove(task.pass)
        tasksNs += task.elapsed
        val pass = task.pass
        val result = task.result
        val output = task.output
        val previous = current
        val stale = task.input !== previous
        var retained = false
        var edits: MatrixReductions? = null
        var staleMiss = false
        var covered = false
        var retry = false
        parent.observe(pass, lane, host::currentSize) { observation ->
            val obs = checkNotNull(observation)
            obs.recordEntries(current.liveSlotCount.toLong() + current.liveTermCount)
            try {
                if (!publish || result == null || output == null) {
                    obs.record(PassOutcome.INTERRUPTED)
                    return@observe
                }
                val cursor = task.input.syncedCursor()
                val changed = result.changed ||
                    !output.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)
                val conflict = result.infeasible || output.infeasible
                staleMiss = stale && !changed && !conflict && !result.interrupted && !task.interrupted
                val next = when {
                    conflict -> null
                    !changed -> null
                    !stale -> output
                    else -> {
                        val reductions = MatrixReductions(pass, task.input, output)
                        edits = reductions
                        // A replay must not spend any other outstanding pass's grant.
                        val room = (free() - task.budget.spent()).coerceAtLeast(0L)
                        val token = parent.sliceWithoutStopObservation(room) or stop
                        reductions.replay(current, task.epoch == deductionEpoch, token)
                    }
                }
                if (stop.presolveStoppedImmediately()) {
                    obs.record(PassOutcome.INTERRUPTED)
                    return@observe
                }
                retained = !stale || next != null || conflict
                if (stale) task.reset()
                when {
                    conflict || next?.infeasible == true -> {
                        refuted = true
                        fired.add(pass)
                        obs.record(PassOutcome.INFEASIBLE)
                    }
                    next != null -> {
                        host.publish(next, obs)
                        published.store(next)
                        if (!stale) result.substitution?.let(host::rememberBinaryFixpoint)
                        if (!pass.keepsPriorDeductions(previous, next)) deductionEpoch++
                        fired.add(pass)
                        obs.record(PassOutcome.CHANGED)
                        wake(previous, pass)
                    }
                    stale || result.interrupted || task.interrupted -> obs.record(PassOutcome.INTERRUPTED)
                    else -> obs.record(PassOutcome.UNCHANGED)
                }
                // An intervening publication can also have queued this pass through wake. Once
                // all its edits are covered, wait for the next change before scheduling it again.
                covered = edits?.fullyApplied == true && !result.interrupted && !task.interrupted
                retry = stale && (changed || task.obsolete) && !covered && retries.add(pass)
                if (retry) {
                    pending.add(pass)
                    if (base != null && pass == PresolvePass.ELIMINATE_BOOL_VARS) deferredElimination = true
                } else {
                    visits[pass] = (visits[pass] ?: 0) + 1
                    if (covered || visits.getValue(pass) >= maxVisits) pending.remove(pass)
                    // A partial sweep that meets the normal rerun threshold can earn one
                    // continuation from the remaining root budget without another writer.
                    if (!stale && result.interrupted && canContinueElimination(task)) {
                        deferredElimination = true
                        extendedElimination = true
                    }
                }
            } finally {
                parent.settlePass(task.budget, retained)
                if (retained) {
                    obs.work += task.budget.spent() - task.budget.invocations.sumOf { it.work } -
                        task.budget.preparationStages.sumOf { it.work }
                    obs.rowVisits = task.rowVisits
                    obs.interrupted = obs.interrupted || task.interrupted
                }
                obs.matrixAnalysis = buildMap {
                    if (result != null) put("Tried-" + pass.id, 1L)
                    if (retained) {
                        put("Accepted", 1L)
                        put("TrialNs", task.elapsed)
                        put("SnapshotWork", task.copied)
                        // A worker can publish a completed prefix and still report an interruption.
                        // Compare against the coordinator's last version, never the worker's snapshot.
                        if (current !== previous) {
                            val origin = if (stale) "Replay" else "Fresh"
                            val partial = obs.interrupted || result?.interrupted == true
                            val prefix = if (partial) "PublishedPartial$origin" else "Published$origin"
                            put(prefix, 1L)
                            put(prefix + "Work", task.budget.spent())
                            put(prefix + "Fixed", obs.fixedColumns.toLong())
                            put(prefix + "Narrowed", obs.narrowedColumns.toLong())
                            put(prefix + "NetRows", previous.liveSlotCount.toLong() - current.liveSlotCount)
                        }
                    } else {
                        put("Discarded", 1L)
                        put("DiscardedWork", task.budget.spent())
                        if (staleMiss) put("DiscardedMissWork", task.budget.spent())
                        if (edits != null) put("DiscardedEditWork", task.budget.spent())
                    }
                    if (stale) put("Stale", 1L)
                    if (task.obsolete) put("Obsolete", 1L)
                    if (covered) put("Covered", 1L)
                    if (staleMiss) put("StaleMiss", 1L)
                    if (edits != null) put("StaleChange", 1L)
                    if (retained && edits != null) put("Rebased", 1L)
                    put("MergedEdits", if (retained) edits?.merged?.toLong() ?: 0L else 0L)
                    put("Conflicts", edits?.conflicts?.toLong() ?: 0L)
                }
            }
        }
        // A discarded edit has no recorded yield. Pricing it as a miss would suppress its
        // first attempt on the current matrix, especially for eliminations that cannot replay.
        if (!publish || refuted || (retry && !retained)) return
        val outcome = when {
            current !== previous -> PassOutcome.CHANGED
            !retained || task.interrupted || result?.interrupted == true -> PassOutcome.INTERRUPTED
            else -> PassOutcome.UNCHANGED
        }
        // Changes made while a discarded trial ran already count toward its next visit.
        // A successful writer must wait for changes by other passes.
        val after = if (retained) host.changedUnits() else task.startUnits
        cooldown.record(pass, outcome, parent.lastInvocation, task.share, task.size, after, task.input.numBoolVars)
    }

    private fun canContinueElimination(task: Trial): Boolean {
        if (base == null || task.pass != PresolvePass.ELIMINATE_BOOL_VARS || extendedElimination) return false
        if (!task.state.bveResume.hasPending || visits.getValue(task.pass) >= maxVisits) return false
        val removed = task.input.liveSlotCount - current.liveSlotCount
        return removed > 0 && removed >= tuning.rerunChangeFraction * task.size
    }

    private fun wake(previous: PresolveMatrix, writer: PresolvePass) {
        val cursor = previous.syncedCursor()
        val log = current.changeLog
        val rows = log.hasPendingSlots(cursor)
        val bools = log.hasPendingBoolCols(cursor) || current.numBoolVars != previous.numBoolVars
        val ints = log.hasPendingIntCols(cursor)
        val reals = log.hasPendingRealCols(cursor)
        for (pass in passes) {
            if (pass == writer || (visits[pass] ?: 0) >= maxVisits) continue
            if (pass == PresolvePass.REDUCE_DIOPHANTINE && PresolvePass.STRENGTHEN_COEFFICIENTS in passes) continue
            val relevant = when (pass) {
                PresolvePass.SUBSUME_CLAUSES, PresolvePass.ELIMINATE_BLOCKED_CLAUSES,
                PresolvePass.ELIMINATE_BOOL_VARS, PresolvePass.MERGE_AMO_CLIQUES,
                PresolvePass.IMPLICATION_GRAPH, -> rows || bools
                PresolvePass.SPARSIFY_LINEAR_ROWS, PresolvePass.DROP_DEPENDENT_EQUALITIES, -> rows
                else -> rows || bools || ints || reals || previous.objective !== current.objective
            }
            if (relevant && host.isEligible(pass)) pending.add(pass)
        }
    }
}

// A restriction keeps old necessary conditions even if it removes solutions. This is directional:
// it does not license replaying an old symmetry choice or dual fix on a more restricted model.
internal fun PresolvePass.keepsPriorDeductions(before: PresolveMatrix, after: PresolveMatrix): Boolean {
    if (before.numBoolVars != after.numBoolVars || before.objective !== after.objective ||
        after.columns.intColumnsWidened || after.hasNewRebuildSince(before)
    ) return false
    return when (this) {
        PresolvePass.DUAL_FIX, PresolvePass.BREAK_SYMMETRIES, PresolvePass.BREAK_OBJECTIVE_SYMMETRIES, -> true
        // Alias substitution adds a rebuild step. Without it only redundant implications are dropped.
        PresolvePass.IMPLICATION_GRAPH -> true
        PresolvePass.SUBSTITUTE_BINARY_COLUMNS -> false
        else -> preservesSolutionSet
    }
}
