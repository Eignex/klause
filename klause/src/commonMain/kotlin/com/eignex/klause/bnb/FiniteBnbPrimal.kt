package com.eignex.klause.bnb

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.lp.bnb.BnbDepthCadence
import com.eignex.klause.lp.bnb.BnbDiscreteRows
import com.eignex.klause.lp.bnb.BnbPrimalLpScope
import com.eignex.klause.lp.bnb.bnbObjectiveClosureTolerance
import com.eignex.klause.lp.bnb.lpBasis
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.LpHeuristicSchedule
import com.eignex.klause.lp.primal.LpPrimalScope
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.primal.LpRoundingMode
import com.eignex.klause.lp.primal.PumpPinOutcome
import com.eignex.klause.lp.primal.allDiscreteFixed
import com.eignex.klause.lp.primal.pinGuidedCrossover
import com.eignex.klause.lp.primal.pinTowardLp
import com.eignex.klause.lp.primal.pumpColTarget
import com.eignex.klause.lp.primal.rinsAgreementTolerance
import com.eignex.klause.lp.primal.runFeasibilityPump
import com.eignex.klause.lp.primal.runLocalBranching
import com.eignex.klause.lp.primal.runLpDiving
import com.eignex.klause.lp.primal.runLpRens
import com.eignex.klause.lp.primal.runLpRins
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.floatReals
import com.eignex.klause.lp.relaxation.modelUnder
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.lp.requiresRealSourceCheck
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentSubscription
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import kotlin.math.abs
import kotlin.math.round

internal class FiniteBnbPrimal(
    private val adapter: FiniteBnbAdapter,
    private val createLeafRealSolver: (() -> LeafRealSolver)?,
    tuning: BnbTuning,
    private val primalTuning: LpPrimalTuning,
) : AutoCloseable {
    private val problem = adapter.problem
    private val objective = adapter.objective
    private val params = adapter.params
    private val session = adapter.session
    private val numericalMode = adapter.numericalMode
    private val relaxation get() = adapter.relaxation
    private val baseRelaxation = adapter.baseRelaxation
    private val integralityTolerance = adapter.integralityTolerance
    private val probeSideWorkLimit = adapter.probeSideWorkLimit
    private val objectiveClosureTolerance = bnbObjectiveClosureTolerance(adapter.solveContext.feasibilityTolerance)
    private val rinsTolerance = rinsAgreementTolerance(adapter.solveContext.feasibilityTolerance)
    private val discreteRows = BnbDiscreteRows(problem, adapter.rowTolerance)
    private val roundingCadence = BnbDepthCadence(tuning.roundingHeuristicFullDepth, tuning.roundingHeuristicCadence)
    private val heuristicSchedule = LpHeuristicSchedule(primalTuning)
    private val pooledIncumbents = params.pooledIncumbents?.let { IncumbentSubscription(it) }
    private var guidedIncumbent: Sample? = null
    private var guidedIncumbentObjective: Double = Double.POSITIVE_INFINITY
    private val hasIncompleteRealProduct: Boolean =
        adapter.hasReals && problem.factors.any { it is Product && it.isReal && !it.hasCompleteLpCompletion() }
    private var createdLeafRealSolver: LeafRealSolver? = null

    fun pollPooledIncumbent() {
        val polled = pooledIncumbents?.poll() ?: return
        guideWith(polled.assignment, polled.objective)
    }

    fun guideWith(sample: Sample, objective: Double): Boolean {
        if (objective < guidedIncumbentObjective) {
            guidedIncumbent = sample
            guidedIncumbentObjective = objective
            return true
        }
        return false
    }

    @Suppress("ReturnCount")
    fun isIntegralRootOptimum(point: RootCutPoint<BnbNodeLpResult>, stop: ExecutionControl): Boolean {
        val optimal = point.result as? BnbNodeLpResult.Optimal ?: return false
        if (optimal.isFallback || !isLpDiscreteIntegral(optimal.primal)) return false
        val outcome = tryVerifyRoundedPoint(optimal, stop) as? LeafOutcome.Feasible ?: return false
        if (objective == null) return true
        if (!outcome.optimalCompletion) return false
        if (numericalMode) {
            return optimal.objective.isFinite() &&
                outcome.check.objective <= optimal.objective + objectiveClosureTolerance
        }
        val exactObj = outcome.check.exactObjective ?: return false
        val exactBound = optimal.exactBound ?: return false
        return exactObj <= exactBound
    }

    fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        if (result.isFallback) {
            if (stop()) return BnbIncumbentCheck.Paused
            adapter.findUnfixedCpBranch()?.let { return BnbIncumbentCheck.NeedsBranching(it) }
            return checkFixedLeaf(node, stop, result)
        }

        // Propagation or reduced-cost fixing may already have fixed every discrete variable in session,
        // even when the pre-fixing LP primal vector still has fractional entries.
        val verifyStop = if (adapter.hasReals) stop else params.cancellation
        if (allDiscreteFixed(problem, session)) return checkFixedLeaf(node, verifyStop, result)

        if (isLpDiscreteIntegral(result.primal)) {
            when (val outcome = tryVerifyRoundedPoint(result, verifyStop)) {
                is LeafOutcome.Feasible -> {
                    val fixedLeaf = allDiscreteFixed(problem, session) && outcome.optimalCompletion
                    val numLpOptimal = numericalMode && outcome.optimalCompletion && result.objective.isFinite() &&
                        outcome.check.objective <= result.objective + objectiveClosureTolerance
                    return outcome.check.copy(canCloseLeaf = objective == null || fixedLeaf || numLpOptimal)
                }
                LeafOutcome.Paused -> return BnbIncumbentCheck.Paused
                is LeafOutcome.Indeterminate -> {
                    if (params.cancellation()) return BnbIncumbentCheck.Indeterminate(outcome.reason)
                    if (verifyStop()) return BnbIncumbentCheck.Paused
                    adapter.fallbackBranch(node, result, stop)
                        ?.let { return BnbIncumbentCheck.NeedsBranching(it) }
                    return BnbIncumbentCheck.UnresolvedLeaf(result.certifiedBound, result.exactBound, outcome.reason)
                }
                LeafOutcome.Infeasible -> {
                    // LP discrete columns are integral, but either a CP variable outside LP is unfixed
                    // or a hole/factor rejected the rounded point -> branch on the row it violates, else on an
                    // unfixed CP variable.
                    adapter.fallbackBranch(node, result, stop)
                        ?.let { return BnbIncumbentCheck.NeedsBranching(it) }
                    return BnbIncumbentCheck.Infeasible
                }
            }
        }

        // Fractional LP point: periodically run shared primal heuristics (rounding, diving, RINS, and root pump).
        if (!stop() && roundingCadence.shouldRun(node.depth)) {
            runPrimalHeuristics(node, result, stop)?.let { return it }
        }
        return BnbIncumbentCheck.NeedsBranching(null)
    }

    fun checkUnbounded(stop: ExecutionControl): FiniteBnbUnboundedWitness? {
        val obj = objective ?: return null
        if (!adapter.hasReals || stop() || adapter.findUnfixedCpBranch() != null) return null
        val solver = leafRealSolver() ?: return null
        val discrete = fixedSample() ?: return null
        val leaf = solver.solve(discrete, stop, params.toleranceCheck)
        if (leaf.verdict != LpVerdict.UNBOUNDED) return null
        val direction = leaf.direction ?: return null
        if (leaf.toleranceCompletion && params.toleranceCheck == null) return null
        val sample = discrete.copy(reals = leaf.reals, exactReals = leaf.exactReals)
        val tolerated = leaf.toleranceCompletion && params.toleranceCheck?.invoke(sample) == true
        if (problem.factorProjections?.requiresRealSourceCheck == true && !tolerated &&
            verifyRealCoordinates(problem, sample, stop) !is Verification.Accepted
        ) return null
        val accepted = params.toleranceCheck?.invoke(sample) ?: discreteRows.hold(sample, numericalMode)
        if (!accepted) return null
        val exactObj = exactObjective(obj, sample)
        val objDouble = exactObj?.toDouble() ?: obj.evaluate(sample)
        if (!objDouble.isFinite()) return null
        return FiniteBnbUnboundedWitness(sample, objDouble, direction)
    }

    private fun checkFixedLeaf(
        node: BnbNode,
        stop: ExecutionControl,
        nodeLp: BnbNodeLpResult.Optimal,
    ): BnbIncumbentCheck =
        when (val outcome = completeAndScoreSample(stop, nodeLp)) {
            is LeafOutcome.Feasible -> outcome.check.copy(canCloseLeaf = outcome.optimalCompletion)
            LeafOutcome.Infeasible -> BnbIncumbentCheck.Infeasible
            LeafOutcome.Paused -> BnbIncumbentCheck.Paused
            is LeafOutcome.Indeterminate -> when {
                params.cancellation() -> BnbIncumbentCheck.Indeterminate(outcome.reason)
                stop() -> BnbIncumbentCheck.Paused
                else -> BnbIncumbentCheck.UnresolvedLeaf(
                    nodeLp.certifiedBound,
                    nodeLp.exactBound ?: node.exactDualBound,
                    outcome.reason,
                )
            }
        }

    private sealed interface LeafOutcome {
        data class Feasible(
            val check: BnbIncumbentCheck.Feasible,
            val optimalCompletion: Boolean = true,
        ) : LeafOutcome
        data object Infeasible : LeafOutcome
        data object Paused : LeafOutcome
        data class Indeterminate(val reason: TerminationReason) : LeafOutcome
    }

    private fun isLpDiscreteIntegral(primal: DoubleArray): Boolean {
        val limit = minOf(primal.size, relaxation.colVarId.size)
        if (limit == 0 && relaxation.colVarId.isNotEmpty()) return false
        for (col in 0 until limit) {
            if (adapter.columnKind(col) == BnbColumnKind.REAL) continue
            val v = primal[col]
            if (!v.isFinite()) return false
            if (abs(v - round(v)) > integralityTolerance) return false
        }
        return true
    }

    private fun tryVerifyRoundedPoint(result: BnbNodeLpResult.Optimal, stop: ExecutionControl): LeafOutcome {
        val primal = result.primal
        val savedLevel = session.decisionLevel
        try {
            val limit = minOf(primal.size, relaxation.colVarId.size)
            for (col in 0 until limit) {
                if (stop()) return LeafOutcome.Paused
                val v = relaxation.colVarId[col]
                if (v < 0 || relaxation.colRealId[col] >= 0) continue
                val rounded = round(primal[col]).toLong()
                val res = if (relaxation.colIsBool[col]) {
                    adapter.assumeBool(v, rounded != 0L)
                } else {
                    val dom = session.intDomain(v)
                    if (!dom.contains(rounded)) PropagationResult.Unsat()
                    else if (dom.isFixed) PropagationResult.Implied.EMPTY
                    else session.pinInt(v, rounded)
                }
                if (res is PropagationResult.Unsat) return LeafOutcome.Infeasible
                if (session.fixpointCancelled) return LeafOutcome.Paused
            }
            // Pin any remaining unfixed discrete CP variables (e.g. auxiliary/objective vars outside LP) if trivial.
            for (b in 0 until problem.numBoolVars) {
                if (stop()) return LeafOutcome.Paused
                if (session.boolValue(b) == null) {
                    if (session.pinBool(b, false) is PropagationResult.Unsat) return LeafOutcome.Infeasible
                    if (session.fixpointCancelled) return LeafOutcome.Paused
                }
            }
            for (i in 0 until problem.numIntVars) {
                if (stop()) return LeafOutcome.Paused
                val dom = session.intDomain(i)
                if (!dom.isFixed) {
                    if (session.pinInt(i, dom.min) is PropagationResult.Unsat) return LeafOutcome.Infeasible
                    if (session.fixpointCancelled) return LeafOutcome.Paused
                }
            }
            return completeAndScoreSample(stop, result)
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun runPrimalHeuristics(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        pollPooledIncumbent()
        val guide = guidedIncumbent
        val standingCutoff = minOf(guidedIncumbentObjective, adapter.externalIncumbentCutoff())
        var best = tryDirectedRounding(result.primal, guide, stop)
        if (best != null && objective == null) return best

        val better = { a: BnbIncumbentCheck.Feasible, b: BnbIncumbentCheck.Feasible -> a.objective < b.objective }
        if (guide != null && !stop()) {
            val crossed = completePinnedLeaf(stop) {
                pinGuidedCrossover(problem, session, relaxation, result.primal, guide, stop)
            }
            val rounded = best
            if (crossed != null && (rounded == null || better(crossed, rounded))) best = crossed
            if (best != null && objective == null) return best
        }

        fun guideNear(point: BnbIncumbentCheck.Feasible?): Sample = checkNotNull(point?.witness as? Sample ?: guide)
        fun cutoff(point: BnbIncumbentCheck.Feasible?): Double =
            minOf(point?.objective ?: Double.POSITIVE_INFINITY, standingCutoff)
        return heuristicSchedule.run(
            depth = node.depth,
            found = best,
            guided = guide != null,
            anyPoint = objective == null,
            stop = stop,
            better = better,
            trails = { standingCutoff.isFinite() && it.objective >= standingCutoff },
            rens = { point -> inPrimalScope(result, stop) { runLpRens(result.primal, guide, cutoff(point)) } },
            dive = {
                inPrimalScope(result, stop, enabled = primalTuning.divingMaxSteps > 0) {
                    runLpDiving(result.primal, guide, primalTuning.divingMaxSteps)
                }
            },
            rins = { point ->
                inPrimalScope(result, stop) {
                    runLpRins(result.primal, guideNear(point), cutoff(point), rinsTolerance)
                }
            },
            localBranching = { point ->
                inPrimalScope(result, stop) { lpScope ->
                    runLocalBranching(guideNear(point), cutoff(point), adapter.takeCutRowId()) { row, limit, stepStop ->
                        val bounds = adapter.collectTightenedCpBounds()
                        lpScope.appendRowAndSolve(row, bounds, probeSideWorkLimit, limit, stepStop)
                    }
                }
            },
            pump = { tryRootFeasibilityPump(result.primal, stop) },
        )
    }

    private fun tryDirectedRounding(
        primal: DoubleArray,
        guide: Sample?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        fun rounded(mode: LpRoundingMode) = completePinnedLeaf(stop) {
            pinTowardLp(problem, session, relaxation, mode, guide, integralityTolerance) { col ->
                primal.getOrNull(col)?.takeIf { it.isFinite() }
            }
        }

        val nearest = rounded(LpRoundingMode.NEAREST)
        if (nearest != null || guide != null || stop()) return nearest
        return rounded(LpRoundingMode.UP) ?: if (!stop()) rounded(LpRoundingMode.DOWN) else null
    }

    private fun completePinnedLeaf(stop: ExecutionControl, pin: () -> Sample?): BnbIncumbentCheck.Feasible? =
        inPoppedProbe(stop) {
            val leaf = pin()
            if (leaf == null || stop() || session.fixpointCancelled || session.probeCancelled) {
                null
            } else {
                completeLeaf(stop)
            }
        }

    private fun completeLeaf(stop: ExecutionControl): BnbIncumbentCheck.Feasible? =
        (completeAndScoreSample(stop) as? LeafOutcome.Feasible)?.check

    private fun <T> inPoppedProbe(stop: ExecutionControl, probe: () -> T): T {
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop, probe)
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    // Runs `search` with the CP session and the node LP both scoped, so every pin and row it adds is undone.
    private fun inPrimalScope(
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
        enabled: Boolean = true,
        search: LpPrimalScope<BnbIncumbentCheck.Feasible>.(BnbPrimalLpScope) -> BnbIncumbentCheck.Feasible?,
    ): BnbIncumbentCheck.Feasible? {
        if (stop() || !enabled) return null
        return inPoppedProbe(stop) {
            adapter.driver.withPrimalScope(result.lpBasis, stop) { lpScope ->
                LpPrimalScope<BnbIncumbentCheck.Feasible>(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    objectiveConstant = adapter.objectiveConstant,
                    objectiveClosureTolerance = objectiveClosureTolerance,
                    integralityTolerance = integralityTolerance,
                    tuning = primalTuning,
                    stop = stop,
                    resolveLp = { iterLimit, stepStop ->
                        val bounds = adapter.collectTightenedCpBounds()
                        lpScope.assertBoundsAndSolve(bounds, probeSideWorkLimit, iterLimit, stepStop)
                    },
                    completeLeaf = ::completeLeaf,
                ).search(lpScope)
            }
        }
    }

    private fun tryRootFeasibilityPump(
        initialPrimal: DoubleArray,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val baseModel = baseRelaxation.model
        if (primalTuning.pumpRounds <= 0 || baseModel.exactState != null || baseModel.sense != Sense.MINIMIZE ||
            baseModel.n == 0 || stop()
        ) return null
        val pumpStop = stop.shorten(primalTuning.pumpSliceFraction)
        return runFeasibilityPump(
            problem = problem,
            initialRelaxation = baseRelaxation,
            initialPrimal = initialPrimal,
            rounds = primalTuning.pumpRounds,
            maxRestarts = primalTuning.pumpMaxRestarts,
            minFlip = primalTuning.pumpMinFlip,
            randomSeed = params.randomSeed ?: 0L,
            integralityTolerance = integralityTolerance,
            stop = pumpStop,
            solveDistanceLp = ::solvePumpDistanceLp,
            tryPinAndAccept = { rel, intTarget, boolTarget, stepStop ->
                inPoppedProbe(stepStop) {
                    val leaf = pinTowardLp(
                        problem = problem,
                        session = session,
                        relaxation = rel,
                        rounding = LpRoundingMode.NEAREST,
                        integralityTolerance = integralityTolerance,
                    ) { col -> pumpColTarget(rel, intTarget, boolTarget, col) }
                    when {
                        session.probeCancelled || session.fixpointCancelled || stepStop() -> PumpPinOutcome.Stop
                        leaf == null -> PumpPinOutcome.Continue
                        else -> completeLeaf(stepStop)?.let { PumpPinOutcome.Accepted(it) } ?: PumpPinOutcome.Continue
                    }
                }
            },
        )
    }

    private fun solvePumpDistanceLp(
        distance: LinearObjective,
        stop: ExecutionControl,
    ): Pair<LpRelaxation, DoubleArray>? {
        if (stop()) return null
        val rebound = try {
            baseRelaxation.modelUnder(distance)
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        val simplex = newTableauCutSolver(
            rebound,
            stop,
            workLimit = probeSideWorkLimit,
            factory = adapter.solveContext.tunedEngineFactory,
            pricing = LpPricingOptions(),
            feasibilityTolerance = adapter.solveContext.feasibilityTolerance,
        )
        return try {
            adapter.sink.lp.observeSolve()
            val res = simplex.solvePrimal(null)?.takeIf { it.optimal }
                ?: simplex.solve(null)?.takeIf { it.optimal }
            adapter.sink.lp.observeEngineCost(LpRoute.ROOT, simplex.lastMetrics)
            res?.let { baseRelaxation.withModel(rebound) to it.primal }
        } finally {
            simplex.close()
        }
    }

    private fun leafRealSolver(): LeafRealSolver? =
        createdLeafRealSolver ?: createLeafRealSolver?.invoke()?.also { createdLeafRealSolver = it }

    // Returns 1 when every discrete column matches `sample` exactly, 0 when all match within integrality
    // tolerance, or -1 when any discrete column disagrees or cannot be compared safely in binary64.
    private fun matchNodeLpDiscrete(primal: DoubleArray, sample: Sample): Int {
        if (primal.size < relaxation.colVarId.size) return -1
        var exact = true
        for (col in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val value = primal[col]
            if (!value.isFinite()) return -1
            val target = if (relaxation.colIsBool[col]) {
                if (sample.bools[v]) 1.0 else 0.0
            } else {
                val intVal = sample.ints[v]
                if (intVal !in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) return -1
                intVal.toDouble()
            }
            val diff = abs(value - target)
            if (diff > integralityTolerance) return -1
            if (diff > 0.0) exact = false
        }
        return if (exact) 1 else 0
    }

    // In numerical mode, a node LP optimum whose discrete coordinates agree with the fixed leaf and whose
    // extracted reals pass source tolerance already optimizes the leaf LP without a standalone re-solve.
    private fun tryReuseNodeLpReals(sample: Sample, nodeLp: BnbNodeLpResult.Optimal): LeafOutcome.Feasible? {
        if (!numericalMode || !params.toleranceCheck.permitsToleranceOptimum() ||
            nodeLp.isFallback || problem.hasEmptyRealDomain() || hasIncompleteRealProduct
        ) {
            return null
        }
        val primal = nodeLp.primal
        val discreteMatch = matchNodeLpDiscrete(primal, sample)
        if (discreteMatch < 0 || adapter.hasViolatedUnboundConditionalRow(primal)) return null
        val reals = relaxation.floatReals(primal, problem)
        if (!reals.all { it.isFinite() }) return null
        val candidate = sample.copy(reals = reals)
        val acceptance = params.toleranceCheck as? FiniteSourceAcceptance
        // Require unscaled source feasibility to shortcut via node-LP reals; scaled-row drift falls through to the
        // leaf LP so fixed discrete columns can be removed and the continuous solution polished inside source units.
        val reuseCheck = acceptance?.unscaledAccept ?: params.toleranceCheck
        if (reuseCheck?.invoke(candidate) != true) return null
        val obj = objective ?: return LeafOutcome.Feasible(BnbIncumbentCheck.Feasible(0.0, null, candidate))
        val exactObj = acceptance?.objective?.invoke(candidate)
        val objDouble = exactObj?.toDouble() ?: obj.evaluate(candidate)
        val objectiveOk = objDouble.isFinite() && (
            discreteMatch > 0 ||
                (nodeLp.objective.isFinite() && objDouble <= nodeLp.objective + objectiveClosureTolerance)
            )
        if (!objectiveOk) return null
        return LeafOutcome.Feasible(BnbIncumbentCheck.Feasible(objDouble, exactObj, candidate))
    }

    private fun completeAndScoreSample(
        stop: ExecutionControl,
        nodeLp: BnbNodeLpResult.Optimal? = null,
    ): LeafOutcome {
        if (stop()) return LeafOutcome.Paused
        var sample = fixedSample() ?: return LeafOutcome.Infeasible
        var optimalCompletion = true
        if (adapter.hasReals) {
            nodeLp?.let { tryReuseNodeLpReals(sample, it) }?.let { return it }
            if (stop()) return LeafOutcome.Paused
            val leaf = leafRealSolver()?.solve(sample, stop, params.toleranceCheck)
                ?: return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
            when (leaf.verdict) {
                LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM -> optimalCompletion = true
                LpVerdict.FEASIBLE -> optimalCompletion = false
                LpVerdict.INFEASIBLE -> return LeafOutcome.Infeasible
                LpVerdict.UNBOUNDED -> return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
                else -> return if (stop()) {
                    LeafOutcome.Paused
                } else {
                    LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
                }
            }
            if (leaf.toleranceCompletion && params.toleranceCheck == null) {
                return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
            }
            sample = sample.copy(reals = leaf.reals, exactReals = leaf.exactReals)
            val tolerated = leaf.toleranceCompletion && params.toleranceCheck?.invoke(sample) == true
            if (problem.factorProjections?.requiresRealSourceCheck == true && !tolerated) {
                when (verifyRealCoordinates(problem, sample, stop)) {
                    is Verification.Accepted -> Unit
                    is Verification.Rejected -> return LeafOutcome.Infeasible
                    is Verification.Indeterminate -> return if (stop()) {
                        LeafOutcome.Paused
                    } else {
                        LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
                    }
                }
            }
        }
        // Source acceptance reads every row under its own tolerance.
        val accepted = params.toleranceCheck?.invoke(sample) ?: discreteRows.hold(sample, numericalMode)
        if (!accepted) return LeafOutcome.Infeasible
        val obj = objective ?: return LeafOutcome.Feasible(
            BnbIncumbentCheck.Feasible(0.0, if (numericalMode) null else BigFraction.ZERO, sample),
        )
        val exactObj = exactObjective(obj, sample)
        val objDouble = exactObj?.toDouble() ?: obj.evaluate(sample)
        if (!objDouble.isFinite()) return LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
        return LeafOutcome.Feasible(BnbIncumbentCheck.Feasible(objDouble, exactObj, sample), optimalCompletion)
    }

    // The session's discrete values once every variable is fixed.
    private fun fixedSample(): Sample? {
        val bools = BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: return null }
        val ints = LongArray(problem.numIntVars) {
            val d = session.intDomain(it)
            if (!d.isFixed) return null
            d.min
        }
        return Sample(bools, ints)
    }

    private fun exactObjective(obj: LinearObjective, sample: Sample): BigFraction? =
        (params.toleranceCheck as? FiniteSourceAcceptance)?.objective?.invoke(sample)
            ?: if (!numericalMode && adapter.integralObjective) obj.evaluateExact(sample) else null

    override fun close() {
        createdLeafRealSolver?.close()
    }
}

internal data class FiniteBnbUnboundedWitness(
    val sample: Sample,
    val objective: Double,
    val direction: List<BigFraction>,
)
