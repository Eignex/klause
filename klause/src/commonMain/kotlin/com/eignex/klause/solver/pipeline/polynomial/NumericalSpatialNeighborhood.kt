package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.NumericalSpatialBnbSearch
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialBnbGraphBuild
import com.eignex.klause.bnb.SpatialColumnSpec
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodRepair
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.pricedInstructions
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.round

// Adaptive large neighborhood search repair oracle for numerical nonlinear models: fixes unselected discrete
// columns (or tightens unselected continuous boxes into a widening trust region around the live incumbent) and
// runs a bounded float `NumericalSpatialBnbSearch` subproblem under the active cutoff, retaining unfinished
// repairs and initial bootstrap search across portfolio slice pauses.
@Suppress("LongParameterList")
internal class NumericalSpatialNeighborhood(
    private val build: SpatialBnbGraphBuild,
    private val bakedFinite: BakedProblem?,
    private val backtrack: BacktrackParams,
    private val config: SpatialBnbConfig,
    private val budget: NodeBudget?,
    private val stop: ExecutionControl,
    private val makeChecker: (SpatialBnbGraphBuild) -> SpatialWitnessChecker,
    private val readIncumbentWithObjective: () -> Pair<Sample, Double>?,
    private val readReducedIncumbent: () -> Sample?,
    private val readCutoff: () -> Double,
    private val readExactCutoff: () -> BigFraction?,
) : NeighborhoodRepair, AutoCloseable {
    private val eliminated: BooleanArray = BooleanArray(build.graph.numColumns).also { mask ->
        for (def in build.graph.eliminatedLinearDefs) {
            if (def.targetColumn in mask.indices) mask[def.targetColumn] = true
        }
        for ((_, _, colW) in build.graph.eliminatedProducts) {
            if (colW in mask.indices) mask[colW] = true
        }
    }

    private val discreteCols: IntArray = build.graph.columns.indices.filter { col ->
        if (eliminated[col]) return@filter false
        val spec = build.graph.columns[col]
        spec.kind != BnbColumnKind.REAL && spec.lower < spec.upper &&
            (spec.boolVarId in 0 until build.sourceBoolCount || spec.intVarId in 0 until build.sourceIntCount)
    }.toIntArray()

    private val decisionCols: IntArray = if (discreteCols.isNotEmpty()) {
        discreteCols
    } else {
        val nonlinearReals = build.graph.columns.indices.filter { col ->
            !eliminated[col] && build.graph.isNonlinearArgument[col] && isFreeSourceReal(col)
        }
        (nonlinearReals.ifEmpty {
            build.graph.columns.indices.filter { col -> !eliminated[col] && isFreeSourceReal(col) }
        }).toIntArray()
    }

    private val discreteMode: Boolean get() = discreteCols.isNotEmpty()
    private var selectedCols: Set<Int> = emptySet()
    private var activeRadius: Double = 1.0
    private var subproblemNodes: Long = 0L
    private var accumulatedStats: SolveStats = SolveStats.EMPTY
    private var activeSearch: NumericalSpatialBnbSearch? = null
    private var activeSearchStop: ExecutionControl = stop
    private var activeBootstrap: Boolean = false
    private var activeRemainingNodes: Long = 0L
    private var activeNodesCharged: Long = 0L
    private var activeWorkCharged: Long = 0L
    private var activeMeteredOps: Long = 0L
    private var activeMeteredWorkCharged: Long = 0L
    private var activeSliceHardStop: () -> Boolean = { false }
    private var activeHardLimitHit: Boolean = false
    private var alns: NeighborhoodAlns? = null
    private var alnsMaxInstructions: Long = Long.MAX_VALUE
    private var activeBeforeIncumbent: Sample? = null
    private var activeBeforeCutoff: Double = Double.POSITIVE_INFINITY
    private var pendingWitness: Sample? = null
    private var pendingObjective: Double = Double.POSITIVE_INFINITY
    private var acceptedWitness: Sample? = null
    private var acceptedObjective: Double = Double.POSITIVE_INFINITY

    var exhausted: Boolean = false
        private set

    private fun isFreeSourceReal(col: Int): Boolean {
        val spec = build.graph.columns[col]
        val realIdx = col - build.realOffset
        return spec.kind == BnbColumnKind.REAL && realIdx in 0 until build.sourceRealCount && spec.lower < spec.upper
    }

    fun objectiveOf(sample: Sample): Double {
        check(sample === acceptedWitness) { "requested objective for an unaccepted spatial ALNS witness" }
        return acceptedObjective
    }

    fun open(
        seed: Long,
        maximumMoves: Long,
        maximumInstructions: Long,
        stopOnFirstWitness: Boolean,
    ): NeighborhoodAlns {
        alnsMaxInstructions = maximumInstructions
        return NeighborhoodAlns(
            boolCount = 0,
            centers = emptyList(),
            repair = this,
            objective = null,
            seed = seed,
            nodeBudget = budget?.allowance,
            maximumMoves = maximumMoves,
            maximumInstructions = maximumInstructions,
            nativeWork = { subproblemNodes },
            completionStats = { accumulatedStats },
            onClose = ::close,
            coordinateCount = decisionCols.size,
            releaseFirst = true,
            releaseProposal = { selected, radius, _ ->
                selectedCols = selected
                activeRadius = radius.toDouble().coerceIn(1.0, config.tuning.spatialAlnsMaxRadius)
                NeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())
            },
            acceptWitness = { sample ->
                val accepted = sample === pendingWitness
                if (accepted) {
                    acceptedWitness = sample
                    acceptedObjective = pendingObjective
                    pendingWitness = null
                }
                accepted
            },
            stopOnFirstWitness = stopOnFirstWitness,
            completionExhausted = { exhausted },
            repairWithinWork = { _, cancellation, remainingWork ->
                repairWithin(cancellation, remainingWork)
            },
            statsBackend = "numerical-spatial-alns",
        ).also { alns = it }
    }

    override fun check(condition: NeighborhoodCondition, cancellation: ExecutionControl): NeighborhoodResult =
        repairWithin(cancellation) { Long.MAX_VALUE }

    @Suppress("ReturnCount")
    private fun repairWithin(
        cancellation: ExecutionControl,
        remainingWork: () -> Long,
    ): NeighborhoodResult {
        val budgetNodes = budget?.decisionsLeft() ?: Long.MAX_VALUE
        val remainingInstructions = remainingWork()
        if (stop() || cancellation() || budgetNodes <= 0L || remainingInstructions <= 0L) {
            return if (stop() || cancellation() || remainingInstructions <= 0L) {
                NeighborhoodResult.Paused
            } else {
                NeighborhoodResult.Undecided
            }
        }
        val sliceCap = minOf(budgetNodes, pricedInstructions(remainingInstructions))
        val budgetWorkLimit = budget?.let { pricedInstructions((it.movesLeft() - 1L).coerceAtLeast(0L)) }
            ?: Long.MAX_VALUE
        val search = activeSearch ?: openSubproblem()
        val subproblemNodesLeft = if (activeBootstrap) Long.MAX_VALUE else activeRemainingNodes
        val hardNodes = minOf(subproblemNodesLeft, budgetWorkLimit, remainingMaxInstructionNodes())
        val stepNodes = minOf(hardNodes, sliceCap)
        if (stepNodes <= 0L) {
            return finishOrPause(search, cancellation, spent = 0L, hardLimitHit = hardNodes <= 0L)
        }
        runBoundedSlice(search, cancellation, hardNodes, stepNodes)
        val spent = recordSliceWork(search)
        val after = readIncumbentWithObjective()
        val improved = after != null && (
            after.first !== activeBeforeIncumbent ||
                (!config.satisfactionOnly && after.second < activeBeforeCutoff)
            )
        if (improved) {
            val pair = checkNotNull(after)
            closeActiveSearch(ensureCharge = spent == 0L)
            pendingWitness = pair.first
            pendingObjective = pair.second
            return NeighborhoodResult.Witness(pair.first)
        }
        return finishOrPause(search, cancellation, spent, activeHardLimitHit || spent >= hardNodes)
    }

    private fun remainingMaxInstructionNodes(): Long {
        if (alnsMaxInstructions == Long.MAX_VALUE) return Long.MAX_VALUE
        val usedInstructions = alns?.work ?: 0L
        return pricedInstructions((alnsMaxInstructions - usedInstructions - 1L).coerceAtLeast(0L))
    }

    private fun runBoundedSlice(
        search: NumericalSpatialBnbSearch,
        cancellation: ExecutionControl,
        hardNodes: Long,
        stepNodes: Long,
    ) {
        val startNodes = search.nodesProcessed
        val startWork = search.work
        val startOps = activeMeteredOps
        activeHardLimitHit = false
        val sliceLimited = stepNodes < hardNodes
        // Bound every LP solve, OBBT probe, cut round and polish step inside the subproblem by the hard work
        // allowance so a single expensive spatial node cannot overrun the shared budget, while pausing cleanly
        // mid-LP when only the current slice allowance is narrower than the hard allowance.
        activeSliceHardStop = {
            val liveBudget = budget?.let { pricedInstructions((it.movesLeft() - 1L).coerceAtLeast(0L)) }
                ?: Long.MAX_VALUE
            val effectiveHard = minOf(hardNodes, liveBudget)
            (effectiveHard <= 0L || sliceUnitsReached(startNodes, startWork, startOps, effectiveHard)).also { hit ->
                if (hit) activeHardLimitHit = true
            }
        }
        val pause = Cancellation {
            cancellation() || (sliceLimited && sliceUnitsReached(startNodes, startWork, startOps, stepNodes))
        }
        try {
            search.runSlice(SliceAllowance(activeSearchStop, Long.MAX_VALUE, stepNodes, pause = pause)) {}
        } finally {
            activeSliceHardStop = { false }
        }
    }

    private fun recordSliceWork(search: NumericalSpatialBnbSearch): Long {
        val totalNodes = search.nodesProcessed
        val totalWork = search.work
        val totalMeteredWork = activeMeteredOps / config.tuning.bnbLpWorkPerNode
        val nodeDelta = (totalNodes - activeNodesCharged).coerceAtLeast(0L)
        val workDelta = (totalWork - activeWorkCharged).coerceAtLeast(0L)
        val meteredDelta = (totalMeteredWork - activeMeteredWorkCharged).coerceAtLeast(0L)
        activeNodesCharged = totalNodes
        activeWorkCharged = totalWork
        activeMeteredWorkCharged = totalMeteredWork
        val spent = maxOf(nodeDelta, workDelta, meteredDelta)
        if (spent > 0L) subproblemNodes += spent
        if (!activeBootstrap && spent > 0L) {
            activeRemainingNodes = (activeRemainingNodes - spent).coerceAtLeast(0L)
        }
        return spent
    }

    private fun sliceUnitsReached(
        startNodes: Long,
        startWork: Long,
        startOps: Long,
        limit: Long,
    ): Boolean {
        if (limit == Long.MAX_VALUE) return false
        val search = activeSearch
        val nodesSpent = if (search != null) (search.nodesProcessed - startNodes).coerceAtLeast(0L) else 0L
        val opsSpent = (activeMeteredOps - startOps).coerceAtLeast(0L)
        val lpUnits = opsSpent / config.tuning.bnbLpWorkPerNode
        // BnbEngine increments nodesProcessed before evaluating a node, so a 1-unit slice still grants the
        // first node its LP work unit while larger slices count started nodes alongside LP work units.
        val countedNodes = if (limit <= 1L) (nodesSpent - 1L).coerceAtLeast(0L) else nodesSpent
        if (saturatedAdd(countedNodes, lpUnits) >= limit) return true
        val reportedUnits = if (search != null) (search.work - startWork).coerceAtLeast(0L) else 0L
        return if (limit <= 1L) reportedUnits > 1L else reportedUnits >= limit
    }

    private fun openSubproblem(): NumericalSpatialBnbSearch {
        val center = readReducedIncumbent()
        val bootstrap = center == null
        val (subBuild, subAssumptions) = restrictedSubproblem(center)
        val before = readIncumbentWithObjective()
        activeBootstrap = bootstrap
        activeRemainingNodes = if (bootstrap) Long.MAX_VALUE else config.tuning.spatialAlnsSubproblemNodes
        activeNodesCharged = 0L
        activeWorkCharged = 0L
        activeMeteredOps = 0L
        activeMeteredWorkCharged = 0L
        activeHardLimitHit = false
        activeSliceHardStop = { false }
        activeBeforeIncumbent = before?.first
        activeBeforeCutoff = before?.second ?: Double.POSITIVE_INFINITY
        val parentAccounting = stop.accounting
        val subproblemStop = object : ExecutionControl(stop) {
            override val accounting: WorkMeter = WorkMeter { units ->
                if (units > 0L) activeMeteredOps = saturatedAdd(activeMeteredOps, units)
                parentAccounting?.charge(units)
            }

            override fun isCancelled(): Boolean = stop() || activeSliceHardStop()
        }
        activeSearchStop = subproblemStop
        // Pass `subproblemStop` as lifetime so ephemeral slice pauses keep the B&B tree and LP basis open for
        // resumption while hard work/budget exhaustion stops any active LP, OBBT, cut or polish phase immediately.
        val subBacktrack = backtrack.copy(
            assumptions = subAssumptions,
            nodeBudget = null,
            cancellation = subproblemStop,
        )
        return NumericalSpatialBnbSearch(
            build = subBuild,
            bakedFinite = bakedFinite,
            backtrack = subBacktrack,
            sink = SolveStatsSink("alns-spatial-repair", LpRoute.STANDALONE),
            config = config,
            witnessChecker = makeChecker(subBuild),
            checkUnboundedRay = null,
            extraPrimalProposals = null,
            lifetimeStop = subproblemStop,
            externalCutoff = readCutoff,
            externalExactCutoff = readExactCutoff,
            preemptOnSliceWork = true,
        ).also { activeSearch = it }
    }

    private fun finishOrPause(
        search: NumericalSpatialBnbSearch,
        cancellation: ExecutionControl,
        spent: Long,
        hardLimitHit: Boolean,
    ): NeighborhoodResult {
        val terminal = search.terminal
        val capped = (!activeBootstrap && activeRemainingNodes <= 0L) || hardLimitHit
        if (terminal == null && !search.isDone && !capped && !stop()) {
            return NeighborhoodResult.Paused
        }
        val wasBootstrap = activeBootstrap
        closeActiveSearch(ensureCharge = spent == 0L)
        return when {
            terminal is BnbTerminal.Infeasible || terminal is BnbTerminal.ExhaustedByCutoff -> {
                if (wasBootstrap) exhausted = true
                NeighborhoodResult.Refuted
            }
            wasBootstrap && terminal is BnbTerminal.Optimal -> {
                exhausted = true
                NeighborhoodResult.Refuted
            }
            stop() || cancellation() -> NeighborhoodResult.Paused
            else -> NeighborhoodResult.Undecided
        }
    }

    private fun closeActiveSearch(ensureCharge: Boolean = false) {
        val current = activeSearch ?: return
        activeSearch = null
        activeSearchStop = stop
        activeSliceHardStop = { false }
        if (ensureCharge) subproblemNodes += 1L
        accumulatedStats = accumulatedStats.mergedWith(current.stats)
        current.close()
    }

    override fun close() = closeActiveSearch()

    private fun restrictedSubproblem(center: Sample?): Pair<SpatialBnbGraphBuild, Assumptions> {
        if (center == null || decisionCols.isEmpty()) return build to backtrack.assumptions
        val cols = build.graph.columns.toMutableList()
        var assumptions = backtrack.assumptions
        var changed = false
        for (idx in decisionCols.indices) {
            if (idx in selectedCols) continue
            val colIdx = decisionCols[idx]
            val spec = cols[colIdx]
            if (discreteMode) {
                val fixed = fixedDiscreteColumn(spec, center) ?: continue
                cols[colIdx] = fixed.first
                assumptions = fixed.second(assumptions)
                changed = true
            } else {
                val tightened = tightenedRealColumn(colIdx, spec, center) ?: continue
                cols[colIdx] = tightened
                changed = true
            }
        }
        val restricted = if (changed) build.copy(graph = build.graph.withColumns(cols)) else build
        return restricted to assumptions
    }

    private fun fixedDiscreteColumn(
        spec: SpatialColumnSpec,
        center: Sample,
    ): Pair<SpatialColumnSpec, (Assumptions) -> Assumptions>? = when (spec.kind) {
        BnbColumnKind.BOOLEAN -> {
            val id = spec.boolVarId
            if (id !in 0 until center.numBoolVars) null
            else {
                val value = center.boolValue(id)
                val bound = if (value) 1.0 else 0.0
                if (bound < spec.lower || bound > spec.upper) null
                else {
                    val exact = if (value) BigFraction.ONE else BigFraction.ZERO
                    spec.copy(
                        lower = bound,
                        upper = bound,
                        exactLower = exact,
                        exactUpper = exact,
                        strictLower = false,
                        strictUpper = false,
                    ) to { current -> current.withBool(id, value) }
                }
            }
        }
        BnbColumnKind.INTEGER -> {
            val id = spec.intVarId
            if (id !in 0 until center.numIntVars) null
            else {
                val value = center.intValue(id)
                val bound = round(value.toDouble())
                if (bound < spec.lower || bound > spec.upper) null
                else {
                    val exact = BigFraction.ofLong(value)
                    spec.copy(
                        lower = bound,
                        upper = bound,
                        exactLower = exact,
                        exactUpper = exact,
                        strictLower = false,
                        strictUpper = false,
                    ) to { current -> current.withInt(id, value) }
                }
            }
        }
        BnbColumnKind.REAL -> null
    }

    private fun tightenedRealColumn(colIdx: Int, spec: SpatialColumnSpec, center: Sample): SpatialColumnSpec? {
        val realIdx = colIdx - build.realOffset
        val value = if (realIdx in 0 until center.numRealVars) center.approximateRealValue(realIdx) else Double.NaN
        if (!value.isFinite()) return null
        val span = spec.upper - spec.lower
        val baseHalfWidth = if (span.isFinite() && span > 0.0) {
            span * config.tuning.spatialAlnsInitialBoxFraction
        } else {
            maxOf(config.tuning.spatialAlnsUnboundedBoxFloor, abs(value))
        }
        val halfWidth = baseHalfWidth * activeRadius
        val newLo = maxOf(spec.lower, value - halfWidth)
        val newHi = minOf(spec.upper, value + halfWidth)
        if (!halfWidth.isFinite() || (span.isFinite() && halfWidth >= span) ||
            newLo > newHi || (newLo == spec.lower && newHi == spec.upper)
        ) {
            return null
        }
        return spec.copy(
            lower = newLo,
            upper = newHi,
            exactLower = newLo.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) } ?: spec.exactLower,
            exactUpper = newHi.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) } ?: spec.exactUpper,
            strictLower = if (newLo > spec.lower) false else spec.strictLower,
            strictUpper = if (newHi < spec.upper) false else spec.strictUpper,
        )
    }
}
