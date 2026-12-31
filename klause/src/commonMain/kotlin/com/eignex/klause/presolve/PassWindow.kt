package com.eignex.klause.presolve

import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope
import kotlin.time.TimeSource

// A pass owns its incremental state across rounds. Discarding a stale trial resets its cursors
// for a fresh scan, retaining only decisions that predate the trial.
internal class PassWindow(
    private val passes: List<PresolvePass>,
    private val finite: Boolean,
    private val base: BakedProblem?,
    private val parent: PresolveBudget,
    private val scope: ExecutionScope,
    private val tuning: PresolveTuning,
) {
    var available = 0L
    var due: Set<PresolvePass>? = null
    private val states = mutableMapOf<PresolvePass, MatrixPassState>()
    private val pending = ArrayDeque<Trial>()

    private fun key(pass: PresolvePass) = when (pass) {
        PresolvePass.REDUCE_DIOPHANTINE -> PresolvePass.STRENGTHEN_COEFFICIENTS
        PresolvePass.BREAK_OBJECTIVE_SYMMETRIES -> PresolvePass.BREAK_SYMMETRIES
        else -> pass
    }

    fun state(pass: PresolvePass) = states.getOrPut(key(pass)) { MatrixPassState(finite, passes, base) }

    fun pending(pass: PresolvePass): Boolean = pending.firstOrNull()?.pass == pass

    private inner class Trial(val pass: PresolvePass, share: Long) {
        val budget = PresolveBudget(share).also { it.tuning = tuning }
        val state = this@PassWindow.state(pass)
        private val recovered = state.recoveredIntegerStructure
        private val symmetry = state.clausalSymmetryPosted

        fun invalidate() {
            states[key(pass)] = MatrixPassState(finite, passes, base).also {
                it.recoveredIntegerStructure = recovered
                it.clausalSymmetryPosted = symmetry
            }
        }

        var matrix: PresolveMatrix? = null
        var result: MatrixPassResult? = null
        var elapsed = 0L
        var copied = 0L
        var visits = 0L
        var stopped = false
        var invalidates = false

        fun run(input: PresolveMatrix, ctx: PresolveContext, stop: ExecutionControl) {
            val start = TimeSource.Monotonic.markNow()
            val token = budget.orSpent(stop)
            val snapshot = input.fork(token) ?: return
            copied = budget.spent()
            val cursor = snapshot.syncedCursor()
            val local = ctx.withCancellation(token).withPresolveBudget(budget).also { it.passScope = null }
            val lane = if (finite) PresolveLane.FINITE else PresolveLane.SOURCE
            val observation = PresolveInvocation(pass.id, lane, input.source.presolveSize())
            budget.activeInvocation = observation
            val outcome = try {
                if (pass == PresolvePass.SUBSTITUTE_BINARY_COLUMNS) {
                    val sub = BinaryColumnSubstitution.substituteOnMatrix(snapshot, local.objectiveIntVars, token)
                    MatrixPassResult(sub.changed, snapshot.infeasible, sub.interrupted, sub)
                } else {
                    pass.applyMatrix(snapshot, state, local, token)
                }
            } finally {
                budget.activeInvocation = null
            }
            result = outcome
            stopped = observation.interrupted
            visits = observation.rowVisits
            matrix = snapshot
            invalidates = outcome.changed || outcome.infeasible || outcome.interrupted || snapshot.infeasible ||
                !snapshot.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)
            elapsed = start.elapsedNow().inWholeNanoseconds
        }
    }

    fun finish() {
        while (pending.isNotEmpty()) pending.removeFirst().invalidate()
        available = 0
    }

    fun take(
        pass: PresolvePass,
        input: PresolveMatrix,
        ctx: PresolveContext,
        token: ExecutionControl,
        eligible: (PresolvePass) -> Boolean,
        publish: (PresolveMatrix) -> Unit,
    ): MatrixPassResult? {
        if (token.workScheduled || scope.parallelism < 2) return null
        if (pending.isNotEmpty() && pending.first().pass != pass) {
            finish()
            return null
        }
        if (pending.isEmpty()) {
            if (available <= 0L) return null
            val width = scope.parallelism
            val candidates = ArrayList<PresolvePass>()
            val start = if (pass == PresolvePass.SUBSTITUTE_BINARY_COLUMNS) {
                candidates.add(pass)
                0
            } else passes.indexOf(pass)
            for (i in start until passes.size) {
                val candidate = passes[i]
                if (candidate != pass && (due?.contains(candidate) == false || !eligible(candidate))) continue
                if (candidates.any { key(it) == key(candidate) }) break
                // The shared sweep already applied both reductions on a joint visit.
                if (candidate == PresolvePass.REDUCE_DIOPHANTINE &&
                    PresolvePass.STRENGTHEN_COEFFICIENTS in passes
                ) break
                candidates.add(candidate)
                if (candidates.size == width) break
            }
            if (candidates.size < 2) return null
            val share = minOf(token.admission?.quotaAvailable ?: return null, available / candidates.size)
            val copy = input.slotCount * 4L + input.numBoolVars * 2L + input.numIntVars * 4L +
                input.numRealVars * 3L + input.liveTermCount + input.changeLog.entries()
            if (share <= copy || token.presolveStoppedImmediately()) return null
            launch(candidates, share, input, ctx, token)
        }
        if (pending.isEmpty()) return MatrixPassResult.INTERRUPTED
        val trial = pending.removeFirst()
        check(trial.pass == pass)
        val obs = parent.activeInvocation
        if (obs != null) {
            obs.work += trial.budget.spent()
            obs.rowVisits += trial.visits
            obs.interrupted = obs.interrupted || trial.stopped
            obs.matrixAnalysis = obs.matrixAnalysis + mapOf(
                "Accepted" to 1L, "TrialNs" to trial.elapsed, "SnapshotWork" to trial.copied,
            )
        }
        if (trial.invalidates) publish(checkNotNull(trial.matrix))
        return checkNotNull(trial.result)
    }

    private fun launch(
        candidates: List<PresolvePass>,
        share: Long,
        input: PresolveMatrix,
        ctx: PresolveContext,
        token: ExecutionControl,
    ) {
        val trials = candidates.map { Trial(it, share) }
        val deadline = token.deadline()
        val start = TimeSource.Monotonic.markNow()
        var joined = false
        try {
            scope.forkJoin(trials.size) { i ->
                val stop = ExecutionControl { scope.isCancelled || deadline?.hasPassedNow() == true }
                if (!stop()) trials[i].run(input, ctx, stop)
            }
            joined = !token.presolveStoppedImmediately()
        } finally {
            var valid = joined
            var lost = 0L
            val stats = mutableMapOf(
                "Windows" to 1L, "WindowNs" to start.elapsedNow().inWholeNanoseconds,
                "TaskNs" to trials.sumOf { it.elapsed },
            )
            for (trial in trials) {
                if (trial.result != null) stats["Tried-" + trial.pass.id] = 1L
                if (valid && trial.result != null) {
                    pending.addLast(trial)
                    valid = !trial.invalidates
                } else {
                    valid = false
                    trial.invalidate()
                    lost += trial.budget.spent()
                }
                parent.settlePass(trial.budget, retainObservations = trial in pending)
            }
            stats["DiscardedWork"] = lost
            stats["Discarded"] = (trials.size - pending.size).toLong()
            parent.activeInvocation?.matrixAnalysis = stats
        }
    }
}
