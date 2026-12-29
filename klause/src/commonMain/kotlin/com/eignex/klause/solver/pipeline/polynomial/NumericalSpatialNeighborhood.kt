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
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodRepair
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.round

// Adaptive large neighborhood search repair oracle for numerical nonlinear models: fixes unselected discrete
// columns (or tightens unselected continuous boxes into a widening trust region around the live incumbent) and
// runs a short, node-capped float `NumericalSpatialBnbSearch` subproblem under the active cutoff.
@Suppress("LongParameterList")
internal class NumericalSpatialNeighborhood(
    private val build: SpatialBnbGraphBuild,
    private val bakedFinite: BakedProblem?,
    private val backtrack: BacktrackParams,
    private val config: SpatialBnbConfig,
    private val budget: NodeBudget?,
    private val stop: ExecutionControl,
    private val makeChecker: (SpatialBnbGraphBuild) -> SpatialWitnessChecker,
    private val readIncumbent: () -> Sample?,
    private val readReducedIncumbent: () -> Sample?,
    private val readCutoff: () -> Double,
    private val readExactCutoff: () -> BigFraction?,
) : NeighborhoodRepair {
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
    private var lastWitness: Sample? = null

    private fun isFreeSourceReal(col: Int): Boolean {
        val spec = build.graph.columns[col]
        val realIdx = col - build.realOffset
        return spec.kind == BnbColumnKind.REAL && realIdx in 0 until build.sourceRealCount && spec.lower < spec.upper
    }

    fun open(
        seed: Long,
        maximumMoves: Long,
        maximumInstructions: Long,
        stopOnFirstWitness: Boolean,
    ): NeighborhoodAlns = NeighborhoodAlns(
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
        coordinateCount = decisionCols.size,
        releaseFirst = true,
        releaseProposal = { selected, radius, _ ->
            selectedCols = selected
            activeRadius = radius.toDouble().coerceIn(1.0, 1e18)
            NeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())
        },
        acceptWitness = { sample ->
            val accepted = sample === lastWitness
            if (accepted) lastWitness = null
            accepted
        },
        stopOnFirstWitness = stopOnFirstWitness,
        statsBackend = "numerical-spatial-alns",
    )

    override fun check(condition: NeighborhoodCondition, cancellation: ExecutionControl): NeighborhoodResult {
        val activeStop = stop or cancellation
        val remaining = budget?.decisionsLeft() ?: Long.MAX_VALUE
        if (activeStop() || remaining <= 0L) {
            return if (activeStop()) NeighborhoodResult.Paused else NeighborhoodResult.Undecided
        }
        val subLimit = minOf(config.tuning.spatialAlnsSubproblemNodes, remaining)
        val center = readReducedIncumbent()
        val (subBuild, subAssumptions) = restrictedSubproblem(center)
        // Use a local sub-budget capped by `subLimit` so `NeighborhoodAlns` bills `subproblemNodes` once.
        val subBacktrack = backtrack.copy(
            assumptions = subAssumptions,
            nodeBudget = NodeBudget(subLimit),
            cancellation = activeStop,
        )
        val beforeIncumbent = readIncumbent()
        val beforeCutoff = readCutoff()
        val workerSink = SolveStatsSink("alns-spatial-repair", LpRoute.STANDALONE)
        val terminal = NumericalSpatialBnbSearch(
            build = subBuild,
            bakedFinite = bakedFinite,
            backtrack = subBacktrack,
            sink = workerSink,
            config = config,
            witnessChecker = makeChecker(subBuild),
            checkUnboundedRay = null,
            extraPrimalProposals = null,
            lifetimeStop = activeStop,
            externalCutoff = readCutoff,
            externalExactCutoff = readExactCutoff,
        ).use { search ->
            val reached = search.runToEnd(subLimit)
            val spent = search.stats.search.nodes.sum.toLong().coerceAtLeast(1L)
            subproblemNodes += spent
            accumulatedStats = accumulatedStats.mergedWith(search.stats)
            reached
        }
        val afterIncumbent = readIncumbent()
        val afterCutoff = readCutoff()
        val improved = afterIncumbent != null && (
            afterIncumbent !== beforeIncumbent ||
                (!config.satisfactionOnly && afterCutoff < beforeCutoff)
            )
        return when {
            improved -> {
                lastWitness = afterIncumbent
                NeighborhoodResult.Witness(checkNotNull(afterIncumbent))
            }
            terminal is BnbTerminal.Infeasible || terminal is BnbTerminal.ExhaustedByCutoff ->
                NeighborhoodResult.Refuted
            activeStop() -> NeighborhoodResult.Paused
            else -> NeighborhoodResult.Undecided
        }
    }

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
            maxOf(1.0, abs(value))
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
