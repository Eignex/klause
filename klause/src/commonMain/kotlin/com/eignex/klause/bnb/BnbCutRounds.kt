package com.eignex.klause.bnb

import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RootCutDeferred
import com.eignex.klause.lp.cut.RootCutInfeasible
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.RootCutProgress
import com.eignex.klause.lp.cut.RootCutRound
import com.eignex.klause.lp.cut.RootCutStep
import com.eignex.klause.lp.cut.separateRootCuts
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.ModelCut
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.lp
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.sqrt

// Depth-and-cadence gate for non-root tree-node cut separation shared by finite and linear B&B adapters.
internal class BnbNodeCutSchedule(private val tuning: BnbTuning) {
    private var opportunities: Long = 0L

    fun isDepthEligible(depth: Int): Boolean =
        depth > 0 && depth <= tuning.nodeCutMaxDepth && tuning.nodeCutMaxCuts > 0

    fun shouldSeparate(depth: Int): Boolean {
        if (!isDepthEligible(depth)) return false
        val opportunity = opportunities++
        return depth <= tuning.nodeCutFullDepth || (opportunity % tuning.nodeCutCadence) == 0L
    }
}

// Depth-and-cadence gate for periodic node heuristics (runs at every node up to `fullDepth`, then every `cadence`).
internal class BnbDepthCadence(
    private val fullDepth: Int,
    private val cadence: Long,
) {
    private var attempts: Long = 0L

    fun shouldRun(depth: Int): Boolean = depth <= fullDepth || attempts++ % cadence == 0L
}

internal fun isCutTailingOff(
    previousObjective: Double,
    nextObjective: Double,
    relativeTolerance: Double,
): Boolean = previousObjective.isFinite() &&
    nextObjective.isFinite() &&
    nextObjective - previousObjective <= relativeTolerance * maxOf(1.0, abs(previousObjective))

// Drives multi-round node/spatial cut separation over a `BnbNodeLpDriver`, keeping the latest
// non-fallback optimum along with the strongest certified float and exact bounds proved by any round.
internal class BnbNodeCutRounds(
    private val driver: BnbNodeLpDriver,
    private val sink: SolveStatsSink,
    private val initial: BnbNodeLpResult.Optimal,
    private val minPrimalSize: Int,
    private val numericalMode: Boolean,
) {
    var current: BnbNodeLpResult.Optimal = initial
        private set
    var iterations: Int = 0
        private set
    var finished: Boolean = false
        private set
    private var bestBound = initial.certifiedBound
    private var bestExactBound = initial.exactBound
    private var refined = false

    // Appends `cuts`, re-solves warm-started through `solve`, and returns a terminal result if the node ends.
    fun resolve(
        cuts: List<BnbLocalRow>,
        stop: ExecutionControl,
        solve: (Basis?) -> BnbNodeLpResult,
    ): BnbNodeLpResult? {
        driver.applyNodeEdits(emptyList(), cuts, stop).lpRejection(stop)
            ?.let { return it.toRejectedLp(exactCertified = !numericalMode, iterations) }
        sink.lp.observeCuts(cuts.size)
        return absorb(solve(current.basis), stop)
    }

    fun absorb(next: BnbNodeLpResult, stop: ExecutionControl): BnbNodeLpResult? {
        when (next) {
            is BnbNodeLpResult.Infeasible -> return BnbNodeLpResult.Infeasible(
                exactCertified = next.exactCertified,
                evidence = next.evidence,
                iterations = iterations + next.iterations,
            )
            is BnbNodeLpResult.Indeterminate -> {
                iterations += next.iterations
                if (stop() || next.paused) {
                    return BnbNodeLpResult.Indeterminate(
                        paused = next.paused,
                        reason = next.reason,
                        iterations = iterations,
                    )
                }
                finished = true
            }
            is BnbNodeLpResult.Optimal -> {
                val exact = next.exactBound
                val best = bestExactBound
                if (exact != null && (best == null || exact > best)) bestExactBound = exact
                if (next.isFallback || next.primal.size < minPrimalSize) {
                    iterations += next.iterations
                    raiseBound(next.certifiedBound)
                    finished = true
                } else {
                    adopt(next)
                }
            }
            is BnbNodeLpResult.Unbounded -> {
                iterations += next.iterations
                finished = true
            }
        }
        return null
    }

    fun adopt(next: BnbNodeLpResult.Optimal) {
        iterations += next.iterations
        raiseBound(next.certifiedBound)
        current = next
        refined = true
    }

    private fun raiseBound(bound: Double) {
        if (bound.isFinite() && bound > bestBound) bestBound = bound
    }

    fun result(): BnbNodeLpResult.Optimal {
        if (!refined && bestBound == initial.certifiedBound && bestExactBound == initial.exactBound) return initial
        return BnbNodeLpResult.Optimal(
            objective = current.objective,
            certifiedBound = bestBound,
            exactBound = bestExactBound,
            primal = current.primal,
            duals = current.duals,
            basis = current.basis,
            iterations = iterations,
            exactEvidence = current.exactEvidence,
            isFallback = current.isFallback,
        )
    }
}

// Manages cooperative multi-slice root cut rounds and in-root restart cut rounds over `BnbNodeLpDriver`.
// Preserves pending progress across slice preemptions and stalled deferrals so slow root LPs neither
// starve portfolio peers nor permanently abandon root cuts.
internal class BnbRootCutDriver(
    private val driver: BnbNodeLpDriver,
    private val sink: SolveStatsSink,
    private val tuning: BnbTuning,
    private val cutTuning: CutTuning,
    private val numericalMode: Boolean,
    private val feasibilityTolerance: Double,
    private val hasObjective: Boolean,
    private val baseRowCount: Int = Int.MAX_VALUE,
) {
    private var applied = false
    private val progress = RootCutProgress()
    private var stalledDeferrals = 0
    private var needsCutResolve = false
    private var pendingResolveObjective = Double.NaN
    private var lastCutResult: BnbNodeLpResult.Optimal? = null

    var lastRootBasis: Basis? = null
    var roundsRun: Int = 0
        private set
    var cutsAddedCount: Int = 0
        private set
    private var inRootCutRoundsUsed: Int = 0

    fun clearPendingResult() {
        lastCutResult = null
    }

    fun onRootLpSolved(term: LpFloatTermination?, basis: Basis?, stopped: Boolean) {
        needsCutResolve = false
        if (term == LpFloatTermination.OPTIMAL_CANDIDATE && !stopped) {
            lastRootBasis = basis ?: lastRootBasis
        }
    }

    fun effectiveMaxRootCuts(): Int = cutTuning.effectiveRootCutCap(baseRowCount)

    fun effectiveMaxRootCutsPerRound(): Int = cutTuning.effectiveRootCutsPerRound(baseRowCount)

    fun hasPendingInitialCuts(cutsEnabled: Boolean, maxRounds: Int): Boolean =
        !applied && !progress.completed && cutsEnabled &&
            (needsCutResolve || (progress.rounds < maxRounds && cutsAddedCount < effectiveMaxRootCuts()))

    fun deferForNextSlice(cutsEnabled: Boolean, maxRounds: Int): Boolean {
        if (applied || !cutsEnabled || progress.completed) return false
        if (!needsCutResolve && (progress.rounds >= maxRounds || cutsAddedCount >= effectiveMaxRootCuts())) {
            finish()
            return false
        }
        if (stalledDeferrals >= tuning.rootCutMaxStalledDeferrals) {
            // Yield to branching without abandoning pending progress; later slices or in-root restarts resume it.
            stalledDeferrals = 0
            return false
        }
        stalledDeferrals++
        return true
    }

    fun remainingInRootExtraRounds(): Int {
        if (cutsAddedCount >= effectiveMaxRootCuts()) return 0
        return minOf(
            tuning.inRootCutRoundsPerRestart,
            (tuning.inRootMaxCutRounds - inRootCutRoundsUsed).coerceAtLeast(0),
        )
    }

    fun finish() {
        applied = true
        progress.completed = true
        pendingResolveObjective = Double.NaN
        lastCutResult = null
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
    fun separateInitial(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        cutsEnabled: Boolean,
        maxRounds: Int,
        allDiscreteFixed: Boolean,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
        nextRowId: () -> Long,
        separateStructure: (RootCutRound, RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Unit,
        admit: (ModelCut) -> Boolean,
        stopBeforeRound: (RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Boolean,
        resolvePendingRootLp: (BnbNode, Basis?, ExecutionControl, () -> Boolean) -> BnbNodeLpResult,
        resolveRootPausable: (BnbNode, Basis?, ExecutionControl, () -> Boolean) -> BnbNodeLpResult,
        resolveRootSync: (BnbNode, Basis?, ExecutionControl) -> BnbNodeLpResult,
        onGlobalRowsAppended: (List<LpScopedRow>) -> Unit,
        onExchangeCuts: (ExecutionControl) -> Unit,
    ): BnbNodeLpResult {
        if (applied || !cutsEnabled) return initial
        if (allDiscreteFixed && !needsCutResolve) {
            finish()
            return initial
        }
        if (maxRounds <= 0 && !needsCutResolve) {
            finish()
            return initial
        }
        if (stop()) return initial
        if (sliceStop()) {
            return if (deferForNextSlice(cutsEnabled, maxRounds)) cancelledNodeLp(0, paused = true) else initial
        }
        // Cap root cut separation to a fraction of remaining slice time so rounding heuristics and branching
        // still get budget inside portfolio slices.
        val cutStop = sliceStop.shorten(tuning.rootCutSliceFraction)
        var startPoint = lastCutResult?.also { lastCutResult = null } ?: initial
        if (needsCutResolve) {
            when (val resumed = resolvePendingRootLp(node, lastRootBasis, stop) { cutStop() }) {
                is BnbNodeLpResult.Optimal -> if (resumed.isFallback) {
                    pendingResolveObjective = Double.NaN
                    return if (startPoint.isFallback) resumed else startPoint
                } else {
                    startPoint = resumed
                }
                is BnbNodeLpResult.Infeasible -> {
                    finish()
                    return resumed
                }
                is BnbNodeLpResult.Indeterminate -> return resumed
                is BnbNodeLpResult.Unbounded -> {
                    finish()
                    return resumed
                }
            }
        }
        if (pendingResolveObjective.isFinite()) {
            val previous = pendingResolveObjective
            pendingResolveObjective = Double.NaN
            if (hasObjective) {
                progress.observeObjective(previous, startPoint.objective, cutTuning)
            }
        }
        if (progress.completed || progress.rounds >= maxRounds) {
            finish()
            if (!sliceStop()) onExchangeCuts(sliceStop)
            return startPoint
        }
        val roundsBefore = progress.rounds
        val result = runRounds(
            node = node,
            initial = startPoint,
            maxRounds = maxRounds,
            cutStop = cutStop,
            globalStop = stop,
            progress = progress,
            deferOnStop = true,
            nextRowId = nextRowId,
            separateStructure = separateStructure,
            admit = admit,
            stopBeforeRound = stopBeforeRound,
            resolveRootPausable = resolveRootPausable,
            resolveRootSync = resolveRootSync,
            onGlobalRowsAppended = onGlobalRowsAppended,
        )
        val madeRoundProgress = progress.rounds > roundsBefore
        if (madeRoundProgress) stalledDeferrals = 0
        if (result is BnbNodeLpResult.Infeasible) {
            finish()
            return result
        }
        val needsDeferral = needsCutResolve || !progress.completed
        if (needsDeferral) {
            if (!stop()) {
                val canDefer = needsCutResolve || madeRoundProgress ||
                    stalledDeferrals < tuning.rootCutMaxStalledDeferrals
                if (canDefer) {
                    if (!madeRoundProgress && !needsCutResolve) stalledDeferrals++
                    if (!needsCutResolve && result is BnbNodeLpResult.Optimal && !result.isFallback) {
                        lastCutResult = result
                    }
                    return cancelledNodeLp(0, paused = true)
                }
                // Yield to branching while retaining pending progress for later slices or in-root restarts.
                stalledDeferrals = 0
                if (!needsCutResolve && result is BnbNodeLpResult.Optimal && !result.isFallback) {
                    lastCutResult = result
                }
            }
            if (!sliceStop()) onExchangeCuts(sliceStop)
            return result
        }
        finish()
        if (!sliceStop()) onExchangeCuts(sliceStop)
        return result
    }

    @Suppress("LongParameterList")
    fun resumeInitialAtRestart(
        syntheticRoot: BnbNode,
        rootLp: BnbNodeLpResult.Optimal,
        maxRounds: Int,
        cutStop: ExecutionControl,
        nextRowId: () -> Long,
        separateStructure: (RootCutRound, RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Unit,
        admit: (ModelCut) -> Boolean,
        stopBeforeRound: (RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Boolean,
        resolveRootPausable: (BnbNode, Basis?, ExecutionControl, () -> Boolean) -> BnbNodeLpResult,
        resolveRootSync: (BnbNode, Basis?, ExecutionControl) -> BnbNodeLpResult,
        onGlobalRowsAppended: (List<LpScopedRow>) -> Unit,
    ): BnbNodeLpResult {
        if (pendingResolveObjective.isFinite()) {
            val previous = pendingResolveObjective
            pendingResolveObjective = Double.NaN
            if (hasObjective) {
                progress.observeObjective(previous, rootLp.objective, cutTuning)
            }
        }
        needsCutResolve = false
        if (progress.completed || progress.rounds >= maxRounds) {
            finish()
            return rootLp
        }
        val cutResult = runRounds(
            node = syntheticRoot,
            initial = rootLp,
            maxRounds = maxRounds,
            cutStop = cutStop,
            globalStop = cutStop,
            progress = progress,
            deferOnStop = false,
            nextRowId = nextRowId,
            separateStructure = separateStructure,
            admit = admit,
            stopBeforeRound = stopBeforeRound,
            resolveRootPausable = resolveRootPausable,
            resolveRootSync = resolveRootSync,
            onGlobalRowsAppended = onGlobalRowsAppended,
        )
        if (progress.completed || cutResult is BnbNodeLpResult.Infeasible) {
            finish()
        }
        return cutResult
    }

    @Suppress("LongParameterList")
    fun separateExtraAtRestart(
        syntheticRoot: BnbNode,
        rootLp: BnbNodeLpResult.Optimal,
        maxExtraRounds: Int,
        cutStop: ExecutionControl,
        nextRowId: () -> Long,
        separateStructure: (RootCutRound, RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Unit,
        admit: (ModelCut) -> Boolean,
        stopBeforeRound: (RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Boolean,
        resolveRootPausable: (BnbNode, Basis?, ExecutionControl, () -> Boolean) -> BnbNodeLpResult,
        resolveRootSync: (BnbNode, Basis?, ExecutionControl) -> BnbNodeLpResult,
        onGlobalRowsAppended: (List<LpScopedRow>) -> Unit,
    ): BnbNodeLpResult {
        if (cutsAddedCount >= effectiveMaxRootCuts()) return rootLp
        val roundsBefore = roundsRun
        // Share the cumulative permanent root-cut ceiling across initial and restart rounds, and start with
        // `stalledRounds = 1` so a non-improving restart round exits immediately while an improving round
        // resets the stall counter and earns a follow-up round.
        val result = runRounds(
            node = syntheticRoot,
            initial = rootLp,
            maxRounds = maxExtraRounds,
            cutStop = cutStop,
            globalStop = cutStop,
            progress = RootCutProgress(totalCuts = cutsAddedCount, stalledRounds = 1),
            deferOnStop = false,
            nextRowId = nextRowId,
            separateStructure = separateStructure,
            admit = admit,
            stopBeforeRound = stopBeforeRound,
            resolveRootPausable = resolveRootPausable,
            resolveRootSync = resolveRootSync,
            onGlobalRowsAppended = onGlobalRowsAppended,
        )
        inRootCutRoundsUsed += (roundsRun - roundsBefore)
        return result
    }

    @Suppress("LongParameterList")
    private fun runRounds(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        maxRounds: Int,
        cutStop: ExecutionControl,
        globalStop: ExecutionControl,
        progress: RootCutProgress,
        deferOnStop: Boolean,
        nextRowId: () -> Long,
        separateStructure: (RootCutRound, RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Unit,
        admit: (ModelCut) -> Boolean,
        stopBeforeRound: (RootCutPoint<BnbNodeLpResult>, ExecutionControl) -> Boolean,
        resolveRootPausable: (BnbNode, Basis?, ExecutionControl, () -> Boolean) -> BnbNodeLpResult,
        resolveRootSync: (BnbNode, Basis?, ExecutionControl) -> BnbNodeLpResult,
        onGlobalRowsAppended: (List<LpScopedRow>) -> Unit,
    ): BnbNodeLpResult = driver.solver.separateRootCuts(
        initial = rootCutPoint(initial),
        maxRounds = maxRounds,
        numericalMode = numericalMode,
        feasibilityTolerance = feasibilityTolerance,
        stop = cutStop,
        nextRowId = nextRowId,
        separateStructure = { round, point -> separateStructure(round, point, cutStop) },
        admit = admit,
        tuning = cutTuning,
        maxRootCuts = effectiveMaxRootCuts(),
        maxRootCutsPerRound = effectiveMaxRootCutsPerRound(),
        checkTailingOff = hasObjective,
        progress = progress,
        stopBeforeRound = { point -> stopBeforeRound(point, cutStop) },
        resolve = { round, point ->
            resolveRound(
                node,
                round,
                point,
                cutStop,
                globalStop,
                deferOnStop,
                resolveRootPausable,
                resolveRootSync,
                onGlobalRowsAppended,
            )
        },
    )

    @Suppress("LongParameterList", "ReturnCount")
    private fun resolveRound(
        node: BnbNode,
        round: RootCutRound,
        current: RootCutPoint<BnbNodeLpResult>,
        cutStop: ExecutionControl,
        globalStop: ExecutionControl,
        deferOnStop: Boolean,
        resolveRootPausable: (BnbNode, Basis?, ExecutionControl, () -> Boolean) -> BnbNodeLpResult,
        resolveRootSync: (BnbNode, Basis?, ExecutionControl) -> BnbNodeLpResult,
        onGlobalRowsAppended: (List<LpScopedRow>) -> Unit,
    ): RootCutStep<BnbNodeLpResult>? {
        val appendStop = if (deferOnStop) globalStop else cutStop
        val appended = driver.solver.append(emptyList(), round.rows, scoped = false, token = appendStop)
        if (!appended || appendStop()) return null
        onGlobalRowsAppended(round.rows)
        cutsAddedCount += round.rows.size
        roundsRun++
        sink.lp.observeCuts(round.rows.size)
        sink.lp.observeCutAccounting(round.candidates, round.rows.size, round.totalCuts)
        if (deferOnStop) {
            lastRootBasis = current.basis
            if (cutStop()) {
                needsCutResolve = true
                pendingResolveObjective = current.objective
                return RootCutDeferred(current.result)
            }
            return when (val next = resolveRootPausable(node, current.basis, globalStop) { cutStop() }) {
                is BnbNodeLpResult.Infeasible -> RootCutInfeasible(next)
                is BnbNodeLpResult.Optimal -> if (next.isFallback) null else {
                    lastRootBasis = next.basis
                    rootCutPoint(next)
                }
                is BnbNodeLpResult.Indeterminate -> if (next.paused || cutStop()) {
                    needsCutResolve = true
                    pendingResolveObjective = current.objective
                    RootCutDeferred(current.result)
                } else {
                    null
                }
                is BnbNodeLpResult.Unbounded -> null
            }
        }
        return when (val next = resolveRootSync(node, current.basis, cutStop)) {
            is BnbNodeLpResult.Infeasible -> RootCutInfeasible(next)
            is BnbNodeLpResult.Optimal -> if (next.isFallback) null else rootCutPoint(next)
            else -> null
        }
    }

    private fun rootCutPoint(result: BnbNodeLpResult.Optimal): RootCutPoint<BnbNodeLpResult> =
        RootCutPoint(result, result.objective, result.primal, result.basis)
}

// Separates a single bounded round of local `ModelCutSeparator` cuts on a non-root node using the live
// basis, appends them as scoped rows, and re-solves warm-started.
@Suppress("LongParameterList", "ReturnCount")
internal inline fun separateLocalNodeModelCuts(
    driver: BnbNodeLpDriver,
    initial: BnbNodeLpResult.Optimal,
    baseRowCount: Int,
    numericalMode: Boolean,
    maxCuts: Int,
    feasibilityTolerance: Double,
    cutTuning: CutTuning,
    sink: SolveStatsSink,
    stop: ExecutionControl,
    nextRowId: () -> Long,
    noinline onWork: (Long) -> Unit,
    resolve: (Basis?) -> BnbNodeLpResult,
): BnbNodeLpResult {
    if (driver.solver.state.rows.activeCount > baseRowCount + cutTuning.nodeCutMaxActiveCuts) {
        return initial
    }
    val workingModel = driver.solver.state.ownerWorkingModel() ?: return initial
    val workLimit = cutTuning.nodeCutWorkLimit
    if (workLimit <= 0L) return initial
    val cuts = ModelCutSeparator.separate(
        exactModel = driver.solver.state.model,
        lpModel = workingModel,
        basis = initial.basis,
        primal = initial.primal,
        numericalMode = numericalMode,
        globalBoundsOnly = false,
        maxCuts = maxCuts,
        workLimit = workLimit,
        stop = stop,
        onWork = onWork,
        feasibilityTolerance = feasibilityTolerance,
        tuning = cutTuning,
        live = initial.basis?.let(driver.solver::liveTableauRowSource),
    )
    if (cuts.isEmpty() || stop()) return initial

    val localRows = cuts.map { cut -> BnbLocalRow(cut.toScopedRow(nextRowId())) }
    val applied = driver.applyNodeEdits(emptyList(), localRows, stop)
    if (applied == null || stop()) return initial
    if (!applied) return BnbNodeLpResult.Infeasible(exactCertified = false)
    sink.lp.observeCuts(localRows.size)
    return when (val next = resolve(initial.basis)) {
        is BnbNodeLpResult.Infeasible -> next
        is BnbNodeLpResult.Optimal -> if (next.isFallback) initial else next
        is BnbNodeLpResult.Indeterminate -> if (stop()) next else initial
        is BnbNodeLpResult.Unbounded -> initial
    }
}

internal fun cutToScopedRow(cut: Cut, id: Long): LpScopedRow? {
    val terms = cut.terms
    val size = terms.size
    if (size == 0) return null
    val flip = cut.rel == Relation.GE
    val cols = IntArray(size) { terms.columnAt(it) }
    val rowTerms = ExactLpRowTerms.fromColumns(cols) { idx ->
        val c = terms.coefficientAt(idx)
        if (flip) ExactLpNumber.of(BigFraction.ofLong(c).negated()) else ExactLpNumber.of(c)
    }
    val rhs = if (flip) ExactLpNumber.of(BigFraction.ofLong(cut.rhs).negated()) else ExactLpNumber.of(cut.rhs)
    val zero = ExactLpSide(ExactLpNumber.of(0L))
    val slackBounds = if (cut.rel == Relation.EQ) {
        ExactLpBounds(lower = zero, upper = zero)
    } else {
        ExactLpBounds(lower = zero)
    }
    val slack = ExactLpColumn(slackBounds, integral = false)
    return LpScopedRow(id, rowTerms, rhs, slack, ExactLpRow(global = cut.global))
}

internal fun cutEfficacyAt(cut: Cut, primal: DoubleArray): Double {
    val terms = cut.terms
    var lhs = 0.0
    var normSq = 0.0
    for (i in 0 until terms.size) {
        val col = terms.columnAt(i)
        val c = terms.coefficientAt(i).toDouble()
        if (col in primal.indices) lhs += c * primal[col]
        normSq += c * c
    }
    if (!(normSq > 0.0)) return 0.0
    val rhs = cut.rhs.toDouble()
    val violation = when (cut.rel) {
        Relation.LE -> lhs - rhs
        Relation.GE -> rhs - lhs
        Relation.EQ -> abs(lhs - rhs)
    }
    return if (violation > 0.0) violation / sqrt(normSq) else 0.0
}
