package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@Suppress("LongParameterList", "ReturnCount")
internal fun runNumericalSpatialBnb(
    build: SpatialBnbGraphBuild,
    bakedFinite: BakedProblem?,
    backtrack: BacktrackParams,
    sink: SolveStatsSink,
    config: SpatialBnbConfig,
    witnessChecker: SpatialWitnessChecker,
    checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)?,
    extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)?,
    stop: ExecutionControl,
    maxNodes: Long = Long.MAX_VALUE,
    externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    externalExactCutoff: () -> BigFraction? = { null },
): BnbTerminal? {
    val nodeBudget = backtrack.nodeBudget
    val remaining = minOf(maxNodes, nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
    if (remaining <= 0L) {
        return BnbTerminal.Stopped(
            TerminationReason.BudgetExhausted,
            null, null, null, Double.NEGATIVE_INFINITY, null,
        )
    }
    val session = if (bakedFinite != null) {
        val s = PropagationSession(bakedFinite, stop)
        if (s.isUnsatAtRoot || s.seed(backtrack.assumptions) is PropagationResult.Unsat) {
            s.releaseRetainedState()
            return BnbTerminal.Infeasible
        }
        s
    } else {
        null
    }
    val rootCpLevel = session?.decisionLevel ?: 0
    val simplexTolerance = simplexToleranceFor(config.feasibilityTolerance)
    val adapter = SpatialBnbAdapter.open(
        graph = build.graph,
        config = config,
        witnessChecker = witnessChecker,
        solveContext = LpSolveContext.finite(true, simplexTolerance, tuning = config.lpEngineTuning),
        sink = sink,
        session = session,
        rootCpLevel = rootCpLevel,
        checkUnboundedRay = checkUnboundedRay,
        extraPrimalProposals = extraPrimalProposals,
        externalCutoff = externalCutoff,
        externalExactCutoff = externalExactCutoff,
        stop = stop,
    ) ?: run {
        session?.releaseRetainedState()
        return null
    }
    return adapter.use {
        val boundPruningTolerance = when {
            // Exact BigFraction optimality-gap checks in SpatialBnbAdapter.closesGap govern all gap pruning.
            config.optimalityTolerance != null -> 0.0
            config.absoluteGap > 0.0 -> minOf(bnbBoundPruningTolerance(simplexTolerance), config.absoluteGap)
            else -> bnbBoundPruningTolerance(simplexTolerance)
        }
        val bnbConfig = BnbConfig(
            boundPruningTolerance = boundPruningTolerance,
            integralityTolerance = config.integralityTolerance,
            preIncumbentPlungeLimit = config.tuning.spatialPreIncumbentPlungeLimit,
            dfsTieBreak = true,
            tuning = config.tuning,
        )
        val engine = BnbEngine(it, bnbConfig)
        if (nodeBudget == null && maxNodes == Long.MAX_VALUE) {
            engine.run(stop)
        } else {
            var charged = engine.stats.nodesProcessed
            fun charge() {
                if (nodeBudget != null) {
                    nodeBudget.allowance.spendWork(engine.stats.nodesProcessed - charged)
                    charged = engine.stats.nodesProcessed
                }
            }
            // Charged at every node, since other workers draw from the same budget.
            val terminal = engine.runSlice(stop, Long.MAX_VALUE, remaining) {
                charge()
                nodeBudget?.exhausted() == true
            }
            charge()
            terminal ?: BnbTerminal.Stopped(
                TerminationReason.BudgetExhausted,
                engine.incumbentObjective.takeIf { v -> v.isFinite() },
                engine.exactIncumbentObjective,
                engine.incumbentWitness,
                engine.globalDualBound,
                engine.globalExactDualBound,
            )
        }
    }
}
