package com.eignex.klause.backtrack

import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PROPAGATION_PREPARATION_BATCH_SIZE
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.stats.SearchStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import kotlin.time.TimeSource

// One scheduled in-search simplification pass, run per arm at a safe root boundary on a bounded slice so a
// single restart never stalls on a full database sweep.
//
// Every pass must preserve the variable set: the portfolio shares learned clauses across arms under globally
// stable variable ids, and the native-SAT lane reads the same immutable source clauses across arms. Variable
// elimination runs once in presolve, before the portfolio fork.
internal interface InprocessingPass {
    // True when the pass never adds, removes, or renames variables.
    val preservesVariables: Boolean
    val spending: InprocessingSpending? get() = null

    // Runs one bounded slice at the post-seed root, leaving the session there, and counts its work into stats
    // so a work-sliced search is charged for it.
    fun run(
        session: PropagationSession,
        params: BacktrackParams,
        stats: SearchStatsSink?,
        containingWork: Long = Long.MAX_VALUE,
    )

    // Called when the engine reseeds onto a fragment.
    fun reset()

    fun optionalWorkDue(nonInprocessingWork: Long, params: BacktrackParams): Boolean = true

    fun rootPublished() = Unit

    fun needsInitialRoot(session: PropagationSession): Boolean = false

    fun hasContinuation(session: PropagationSession): Boolean = false

    fun continueAtRoot(
        session: PropagationSession,
        params: BacktrackParams,
        stats: SearchStatsSink?,
        containingWork: Long,
    ) = Unit
}

// Per-arm safe-root scheduling under one containing work ceiling. Restart cadence, optional work and growth
// triggers share a cooldown that excludes the work the passes themselves spend.
internal class Inprocessing(
    private val passes: List<InprocessingPass>,
    private val cadence: Int,
    private var stats: SearchStatsSink? = null,
    private val tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) {
    init {
        require(cadence >= 1) { "inprocessing cadence must be >= 1, got $cadence" }
        val eliminating = passes.filter { !it.preservesVariables }
        require(eliminating.isEmpty()) {
            "variable-eliminating passes break the stable-id contract shared clauses rely on: $eliminating"
        }
    }

    private var restartsUntilRun = cadence
    private var nextPass = 0
    private var spent = 0L
    private var ordinarySpent = 0L
    private var debt = 0L
    private var lastWork = 0L
    private var lastCount = 0
    private var initialWork = -1L
    private var pendingRoot: InprocessingPass? = null
    private var remaining = 0L
    private var publication: Iterator<ComponentResult?>? = null
    private var publicationVisits = 0L
    private var needsPublication = false
    internal val retainsPublication: Boolean get() = pendingRoot != null || publication != null || needsPublication

    private fun <T> publishRoot(session: PropagationSession, operation: () -> T): T {
        val start = session.work
        val elapsed = TimeSource.Monotonic.markNow()
        try {
            return operation()
        } finally {
            val used = (session.work - start).coerceAtLeast(0L)
            spent = saturatedAdd(spent, used)
            addDebt((used - remaining).coerceAtLeast(0L))
            remaining = (remaining - used).coerceAtLeast(0L)
            stats?.noteInprocessing("inprocessPublicationWork", used)
            stats.noteInprocessingDuration("inprocessPublication", elapsed.elapsedNow().inWholeNanoseconds)
        }
    }

    fun refreshRoot(cp: CpSearchComponent, context: SearchContext, params: BacktrackParams): ComponentResult? {
        val session = cp.session
        if (session.fixpointCancelled || params.cancellation() || session.cancelRequested) return null
        if (publication == null) {
            publication = (context as SearchSession).prepareInitialization { component, shared ->
                if (component === cp) cp.prepareInitialization(shared)
                else sequenceOf(ComponentResult.Consistent).iterator()
            }
            publicationVisits = session.numBoolVars.toLong() + session.problem.numIntVars
        }
        var result: ComponentResult? = null
        while (result == null) {
            if (params.cancellation() || session.cancelRequested) return null
            val visits = minOf(publicationVisits, PROPAGATION_PREPARATION_BATCH_SIZE.toLong())
            result = publishRoot(session) {
                checkNotNull(publication).next().also { session.chargeInprocessingWork(visits) }
            }
            publicationVisits -= visits
        }
        publication = null
        needsPublication = result == ComponentResult.Indeterminate
        if (result == ComponentResult.Consistent) for (pass in passes) pass.rootPublished()
        return result
    }

    fun onRestart(session: PropagationSession, params: BacktrackParams, conflicts: Long = -1L): Boolean =
        atRoot(session, params, true, conflicts)

    fun onRoot(session: PropagationSession, params: BacktrackParams, conflicts: Long = -1L): Boolean =
        atRoot(session, params, false, conflicts)

    private fun atRoot(
        session: PropagationSession,
        params: BacktrackParams,
        restart: Boolean,
        conflicts: Long,
    ): Boolean {
        val beforeResume = session.work
        if (pendingRoot != null) {
            val elapsed = TimeSource.Monotonic.markNow()
            val limit = params.inprocessingWork - repayDebt(params.inprocessingWork)
            val token = ExecutionControl { params.cancellation() || session.work - beforeResume >= limit }
            session.withCancellation(params.cancellation) {
                session.withInprocessingCancellation(token) {
                    pendingRoot?.spending?.run(session, params, stats, resumingRoot = true,
                        containingWork = limit) {
                        session.resumeInprocessingRoot()
                    }
                }
            }
            val used = (session.work - beforeResume).coerceAtLeast(0L)
            remaining = (limit - used).coerceAtLeast(0L)
            spent = saturatedAdd(spent, used)
            ordinarySpent = saturatedAdd(ordinarySpent, used)
            addDebt((used - limit).coerceAtLeast(0L))
            stats?.noteInprocessing("inprocessContinuationWork", used)
            stats.noteInprocessingDuration("inprocessContinuation", elapsed.elapsedNow().inWholeNanoseconds)
            lastCount = session.learnedClauseCount
            if (!session.fixpointCancelled) pendingRoot = null
            needsPublication = true
            return true
        }
        if (needsPublication) {
            val repaid = repayDebt(params.inprocessingWork)
            remaining = params.inprocessingWork - repaid
            return true
        }
        if (!session.canSimplifyRoot || passes.isEmpty()) {
            stats?.noteInprocessing("inprocessGuardedRoots", 1L)
            return false
        }
        stats?.noteInprocessing("inprocessRootOpportunities", 1L)
        val work = (session.work - spent).coerceAtLeast(0L)
        if (initialWork < 0L) {
            initialWork = work
            if (params.inprocessingWarmupWork > 0L) {
                lastWork = work
                lastCount = session.learnedClauseCount
            }
        }
        val warming = (work - initialWork).coerceAtLeast(0L) < params.inprocessingWarmupWork
        if (warming) {
            stats?.noteInprocessing("inprocessWarmupRoots", 1L)
        }
        val restartDue = !warming && restart && --restartsUntilRun <= 0
        if (restartDue) restartsUntilRun = cadence
        val elapsed = (work - lastWork).coerceAtLeast(0L)
        val intervalDue = params.inprocessingInterval > 0L && elapsed >= params.inprocessingInterval
        val growthDue = params.inprocessingGrowth > 0 &&
            session.learnedClauseCount.toLong() - lastCount >= params.inprocessingGrowth
        val requestedOrdinary = !warming && (restartDue || intervalDue || growthDue) &&
            elapsed >= params.inprocessingCooldown
        val conflictAllowance = if (requestedOrdinary && conflicts >= 0L) {
            val earned = saturatedAdd(
                tuning.inprocessingInitialWork,
                saturatedMul(conflicts, tuning.inprocessingWorkPerConflict),
            )
            (earned - ordinarySpent).coerceAtLeast(0L)
        } else {
            Long.MAX_VALUE
        }
        val ordinaryDue = requestedOrdinary && conflictAllowance > 0L &&
            (ordinarySpent == 0L || conflictAllowance >= tuning.inprocessingMinConflictSliceWork)
        val initialDue = !ordinaryDue && passes.any { it.needsInitialRoot(session) }
        if (!ordinaryDue && !initialDue && passes.none { it.hasContinuation(session) }) return false
        if (ordinaryDue) {
            lastWork = work
            lastCount = session.learnedClauseCount
        }
        val repaid = repayDebt(params.inprocessingWork)
        val baseOffered = params.inprocessingWork - repaid
        val offered = if (ordinaryDue) minOf(baseOffered, conflictAllowance) else baseOffered
        if (offered == 0L || params.cancellation() || session.cancelRequested) return false
        val trigger = when {
            initialDue -> "inprocessInitialRootTriggers"
            !ordinaryDue -> "inprocessRetirementContinuationTriggers"
            restartDue -> "inprocessRestartTriggers"
            else -> "inprocessWorkTriggers"
        }
        stats?.noteInprocessing(trigger, 1L)
        val start = session.work
        val duration = TimeSource.Monotonic.markNow()
        val rootMark = session.explanationState.undoTop
        val token = ExecutionControl { params.cancellation() || session.work - start >= offered }
        try {
            session.withCancellation(params.cancellation) {
                session.withInprocessingCancellation(token) {
                    repeat(passes.size) {
                        if (session.cancelRequested || session.fixpointCancelled || session.isUnsatAtRoot) {
                            return@withInprocessingCancellation
                        }
                        val containingWork = (offered - (session.work - start)).coerceAtLeast(0L)
                        if (containingWork == 0L) return@withInprocessingCancellation
                        val pass = if (initialDue) passes[it] else passes[nextPass].also {
                            nextPass = (nextPass + 1) % passes.size
                        }
                        if (ordinaryDue && pass.optionalWorkDue(work, params)) {
                            pass.run(session, params, stats, containingWork)
                        } else if (pass.needsInitialRoot(session)) {
                            pass.run(session, params, stats, containingWork)
                        } else if (pass.hasContinuation(session)) {
                            pass.continueAtRoot(session, params, stats, containingWork)
                        }
                        if (session.fixpointCancelled) pendingRoot = pass
                    }
                }
            }
        } finally {
            val used = (session.work - start).coerceAtLeast(0L)
            remaining = (offered - used).coerceAtLeast(0L)
            spent = saturatedAdd(spent, used)
            if (ordinaryDue) ordinarySpent = saturatedAdd(ordinarySpent, used)
            addDebt((used - offered).coerceAtLeast(0L))
            lastCount = session.learnedClauseCount
            stats.noteInprocessingDuration("inprocessSlice", duration.elapsedNow().inWholeNanoseconds)
        }
        needsPublication = session.fixpointCancelled || session.isUnsatAtRoot ||
            session.explanationState.undoTop != rootMark
        if (!needsPublication) for (pass in passes) pass.rootPublished()
        return needsPublication
    }

    private fun repayDebt(allowance: Long): Long {
        val repaid = minOf(debt, allowance)
        debt -= repaid
        if (repaid > 0L) stats?.noteInprocessing("inprocessDebtRepaid", repaid)
        return repaid
    }

    private fun addDebt(amount: Long) {
        debt = saturatedAdd(debt, amount)
        if (amount > 0L) stats?.noteInprocessing("inprocessDebtAdded", amount)
    }

    fun reset(stats: SearchStatsSink? = this.stats) {
        this.stats = stats
        restartsUntilRun = cadence
        nextPass = 0
        ordinarySpent = 0L
        lastWork = 0L
        lastCount = 0
        initialWork = -1L
        pendingRoot = null
        remaining = 0L
        publication = null
        publicationVisits = 0L
        needsPublication = false
        for (pass in passes) pass.reset()
    }

    companion object {
        // Seeded searches get no loop: a pass derives clauses by propagating at the current root, and under
        // assumption pins those derivations would be stored as unconditional learned clauses.
        fun from(
            params: BacktrackParams,
            stats: SearchStatsSink? = null,
            tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
        ): Inprocessing? {
            if (!params.assumptions.isEmpty || !params.assumptions.deductions.isEmpty) return null
            val passes = buildList {
                // Parity recovery runs first so GF(2) root units and GaussianXor systems exist before other passes.
                if (params.inprocessingWork > 0L && params.inprocessingRootWork > 0L) {
                    add(ParityInprocessingPass(tuning))
                }
                // Subsumption before vivification: it only shrinks the database, so vivification probes the
                // surviving clauses instead of ones about to be dropped.
                if (params.rootProbeBatch > 0) add(RootProbingPass(tuning))
                if (params.rootSimplification) add(RootSimplificationPass(tuning))
                if (params.subsumption) add(Subsumption(tuning))
                if (params.vivification) add(VivificationPass(tuning = tuning))
            }
            if (passes.isEmpty()) return null
            return Inprocessing(passes, params.inprocessingCadence, stats, tuning)
        }
    }
}
