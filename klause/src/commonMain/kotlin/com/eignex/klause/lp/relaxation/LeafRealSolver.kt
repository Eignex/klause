package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolveSession
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.projection.selectedFactorProjections
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.theory.finiteLinearModel
import com.eignex.klause.theory.unconditionalFiniteLinearModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MeasuredReal
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.runAll
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

@Suppress("LongParameterList")
internal fun ((Sample) -> Boolean)?.openLeafToleranceSolve(
    sample: () -> Sample,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    sink: LpStatsSink?,
    workLimit: Long? = null,
    fallbackFactors: IntArray = emptyIntArray(),
    retained: (LeafToleranceModel, Sample) -> LeafRealSolver? = { _, _ -> null },
): LpSolveCursor<LeafRealResult>? {
    if (!context.numericalDeductions || !permitsToleranceOptimum()) return null
    val check = this as? FiniteSourceAcceptance ?: return null
    val model = check.leafToleranceModel ?: return null
    return LpSolveCursor {
        if (workLimit == 0L || cancellation()) {
            return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        }
        val widened = model(cancellation)
            ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val leaf = sample()
        val pins = widened.reconstruct(leaf)
        retained(widened, pins)?.let { solver ->
            return@LpSolveCursor toleranceResult(
                solver, widened, leaf, pins, check, cancellation, workLimit, sink, fallbackFactors,
            )
        }
        val pinned = widened.problem.pinLeafIntegers(pins, cancellation)
            ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        LeafRealSolver(pinned, widened.objective, sink, context, pricing).use { solver ->
            toleranceResult(solver, widened, leaf, pins, check, cancellation, workLimit, sink, fallbackFactors)
        }
    }
}

internal fun openLeafInteriorPoint(
    model: (ExecutionControl) -> LeafToleranceModel?,
    leaf: Sample,
    check: (Sample) -> Boolean,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    sink: LpStatsSink?,
    onSetupWork: (Long) -> Unit,
): LpSolveCursor<DoubleArray?> = LpSolveCursor {
    var setupWork = 0L
    val setup = cancellation.withAccounting(ExecutionControl(accounting = WorkMeter { units ->
        setupWork = saturatedAdd(setupWork, units)
    }))
    val interior: LeafToleranceModel
    val pins: Sample
    val pinned = try {
        interior = model(setup) ?: return@LpSolveCursor null
        pins = interior.reconstruct(leaf)
        setup.charge(interior.problem.numIntVars.toLong() + interior.problem.numRealVars + interior.problem.numBoolVars)
        interior.problem.pinLeafIntegers(pins, setup) ?: return@LpSolveCursor null
    } finally {
        onSetupWork(setupWork)
    }
    // Carry the atomic build's debt across LP slices before starting the simplex.
    checkpoint(setupWork)
    if (cancellation()) return@LpSolveCursor null
    var restored: DoubleArray? = null
    LeafRealSolver(pinned, interior.objective, sink, context, pricing).use { solver ->
        await(solver.openFloatPoint(pins, cancellation, onSetupWork) { point ->
            val reals = interior.restoreReals(pins, point, cancellation) ?: return@openFloatPoint false
            if (!check(leaf.copy(reals = reals, exactReals = null))) return@openFloatPoint false
            restored = reals
            true
        })
    }
    restored.takeUnless { cancellation() }
}

private fun Sample.fitsLongIntegers(): Boolean = exactInts?.all { it.fitsLong() } != false

private fun Problem.pinLeafIntegers(sample: Sample, cancellation: ExecutionControl): Problem? {
    if (!sample.fitsLongIntegers() || cancellation()) return null
    // Retained row assembly reads its root domains even though every recovery query has fixed integers.
    val domains = Array(numIntVars) { id -> sample.intValue(id).let { IntDomain(it, it) } }
    return withDeclaredIntDomains(SourceIntDomains.ofDomains(domains))
}

@Suppress("LongParameterList")
private suspend fun LpSolveCursor<LeafRealResult>.toleranceResult(
    solver: LeafRealSolver,
    widened: LeafToleranceModel,
    leaf: Sample,
    pins: Sample,
    check: FiniteSourceAcceptance,
    cancellation: ExecutionControl,
    workLimit: Long?,
    sink: LpStatsSink?,
    fallbackFactors: IntArray,
): LeafRealResult {
    var restored: DoubleArray? = null
    val acceptance: (Sample) -> Boolean = { point ->
        val reals = widened.restoreReals(pins, point.reals, cancellation)
        if (reals != null && check(leaf.copy(reals = reals, exactReals = null))) {
            restored = reals
            true
        } else false
    }
    val result = if (workLimit == null) await(solver.openSolve(pins, cancellation, acceptance, sink = sink))
    else solver.solve(pins, cancellation, acceptance, workLimit, sink = sink)
    val reals = restored
    return when {
        cancellation() -> LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        result.verdict == LpVerdict.INFEASIBLE -> LeafRealResult(
            LpVerdict.INFEASIBLE,
            emptyDoubleArray(),
            refutingFactors = fallbackFactors,
            refutesWithinTolerance = true,
        )
        result.verdict == LpVerdict.FEASIBLE && reals != null ->
            LeafRealResult(LpVerdict.FEASIBLE, reals, toleranceCompletion = true)
        result.verdict != LpVerdict.TOLERANCE_OPTIMUM || reals == null ->
            LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        widened.witnessOnly ->
            LeafRealResult(LpVerdict.FEASIBLE, reals, toleranceCompletion = true)
        else -> LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, reals)
    }
}

private fun Problem.canRetainLeafIntegers(): Boolean =
    (0 until numIntVars).all { intBounds.hasLower(it) && intBounds.hasUpper(it) } ||
        factors.all { it is Linear }

internal class LeafRealSolver(
    private val problem: Problem,
    private val objective: LinearObjective?,
    private val sink: LpStatsSink? = null,
    private val context: LpSolveContext = LpSolveContext.Production,
    private val pricing: LpPricingOptions = LpPricingOptions(),
    private val citeFloatInfeasibility: Boolean = false,
) : AutoCloseable {
    private val encoders by lazy { problem.selectedFactorProjections() }
    private val sources = LpRetainedSources(problem, CpToLpRelaxation(problem, objective, projections = null))
    private var trail = LpBoundTrail(LpRetainedSources.emptyModel())
    private val solvers = LpSolveSession(context, pricing)
    private var integers = arrayOfNulls<IntDomain>(problem.numIntVars)
    private var nextWitness = 0L
    private var closed = false
    private var activeSolve: LpSolveCursor<*>? = null
    private var cachedLinearEncoding: Problem? = null
    private var checkedUnconditionalEncoding = false
    private var toleranceModel: LeafToleranceModel? = null
    private var toleranceSolver: LeafRealSolver? = null

    private fun resolveSourceEncoding(
        sample: Sample,
        cancellation: ExecutionControl,
        sourceEncoding: Problem?,
    ): Problem? {
        if (sourceEncoding != null) return sourceEncoding
        if (!checkedUnconditionalEncoding) {
            val unconditional = encoders.unconditionalFiniteLinearModel(cancellation)
            if (!cancellation()) {
                cachedLinearEncoding = unconditional
                checkedUnconditionalEncoding = true
            }
        }
        return cachedLinearEncoding ?: encoders.finiteLinearModel(sample, cancellation)
    }

    private fun retainedToleranceSolver(widened: LeafToleranceModel): LeafRealSolver {
        if (toleranceModel === widened && toleranceSolver != null) return requireNotNull(toleranceSolver)
        toleranceSolver?.close()
        return LeafRealSolver(widened.problem, widened.objective, sink, context, pricing).also {
            toleranceModel = widened
            toleranceSolver = it
        }
    }

    private fun openToleranceRetry(
        sample: Sample,
        cancellation: ExecutionControl,
        toleranceCheck: ((Sample) -> Boolean)?,
        workLimit: Long?,
        sink: LpStatsSink? = this.sink,
        fallbackFactors: IntArray = emptyIntArray(),
    ): LpSolveCursor<LeafRealResult>? = toleranceCheck.openLeafToleranceSolve(
        { sample }, cancellation, context, pricing, sink, workLimit, fallbackFactors,
    ) { widened, pins ->
        if (pins.fitsLongIntegers() && !cancellation() && widened.problem.canRetainLeafIntegers()) {
            retainedToleranceSolver(widened)
        } else null
    }

    private fun outOfBoundsPin(realPins: DoubleArray?): Boolean {
        if (realPins == null) return false
        for (r in 0 until minOf(realPins.size, problem.numRealVars)) {
            val value = realPins[r]
            if (value.isFinite() && !(value >= problem.realLower[r] && value <= problem.realUpper[r])) return true
        }
        return false
    }

    @Suppress("LongParameterList")
    fun solve(
        sample: Sample,
        cancellation: ExecutionControl = ExecutionControl.Never,
        toleranceCheck: ((Sample) -> Boolean)? = null,
        workLimit: Long = 0L,
        refinementLimits: LpRefinementLimits? = null,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        sink: LpStatsSink? = this.sink,
        sourceEncoding: Problem? = null,
        realPins: DoubleArray? = null,
    ): LeafRealResult {
        check(!closed) { "real leaf solver is closed" }
        check(activeSolve == null) { "real leaf solver is suspended" }
        require(sample.numIntVars == problem.numIntVars && sample.numBoolVars == problem.numBoolVars)
        if (cancellation()) return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        problem.emptyRealDomainLeaf()?.let { return it }
        if (outOfBoundsPin(realPins)) return LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray())
        val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding)
            ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val relaxation = relaxation(sample, cancellation, realPins = realPins)
            ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        return relaxation.solveLeaf(
            problem, objective, sample, encoded, cancellation, toleranceCheck, context, sink, realPins,
            solve = { floatAccept ->
                solvers.solve(
                    relaxation.model,
                    cancellation = cancellation,
                    workLimit = workLimit,
                    observer = sink?.certificationObserver(LpRoute.STANDALONE),
                    floatAccept = floatAccept,
                    floatOffset = relaxation.objectiveConstant.toDouble(),
                    claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                    acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
                    refinementLimits = refinementLimits,
                    continuationLimits = continuationLimits,
                    citeFloatInfeasibility = citeFloatInfeasibility,
                )
            },
            retryInfeasible = { fallbackFactors ->
                val remaining = if (workLimit == 0L) null else (workLimit - solvers.lastSolveWork).coerceAtLeast(0L)
                openToleranceRetry(sample, cancellation, toleranceCheck, remaining, sink, fallbackFactors)
                    ?.let { return it.complete() }
            },
            polish = { target ->
                val remaining = if (workLimit == 0L) 0L else (workLimit - solvers.lastSolveWork).coerceAtLeast(0L)
                if (workLimit != 0L && remaining == 0L) null
                else retryRefusedFloatLeaf(
                    relaxation, problem, sample, target, cancellation, context, pricing, sink, remaining,
                )
            },
        ).also { it.observeConsumption(sink) }
    }

    @Suppress("LongParameterList")
    fun openSolve(
        sample: Sample,
        cancellation: ExecutionControl = ExecutionControl.Never,
        toleranceCheck: ((Sample) -> Boolean)? = null,
        refinementLimits: LpRefinementLimits? = null,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        sourceEncoding: Problem? = null,
        sink: LpStatsSink? = this.sink,
        realPins: DoubleArray? = null,
    ): LpSolveCursor<LeafRealResult> {
        check(!closed && activeSolve == null) { "real leaf solver is closed or suspended" }
        require(sample.numIntVars == problem.numIntVars && sample.numBoolVars == problem.numBoolVars)
        return LpSolveCursor<LeafRealResult>(completed = { activeSolve = null }) {
            if (cancellation()) return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            problem.emptyRealDomainLeaf()?.let { return@LpSolveCursor it }
            if (outOfBoundsPin(realPins)) {
                return@LpSolveCursor LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray())
            }
            val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding)
                ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val relaxation = relaxation(sample, cancellation, realPins = realPins)
                ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val result = relaxation.solveLeaf(
                problem, objective, sample, encoded, cancellation, toleranceCheck, context, sink, realPins,
                solve = { floatAccept ->
                    await(solvers.openSolve(
                        relaxation.model,
                        cancellation = cancellation,
                        observer = sink?.certificationObserver(LpRoute.STANDALONE),
                        floatAccept = floatAccept,
                        floatOffset = relaxation.objectiveConstant.toDouble(),
                        claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                        acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
                        refinementLimits = refinementLimits,
                        continuationLimits = continuationLimits,
                        citeFloatInfeasibility = citeFloatInfeasibility,
                    ))
                },
                retryInfeasible = { fallbackFactors ->
                    openToleranceRetry(sample, cancellation, toleranceCheck, workLimit = null, sink, fallbackFactors)
                        ?.let { return@LpSolveCursor await(it) }
                },
                polish = { target ->
                    await(openRetryRefusedFloatLeaf(
                        relaxation, problem, sample, target, cancellation, context, pricing, sink,
                    ))
                },
            )
            if (cancellation()) LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            else result.also { it.observeConsumption(sink) }
        }.also { activeSolve = it }
    }

    fun openFloatPoint(
        sample: Sample,
        cancellation: ExecutionControl,
        onLayoutWork: (Long) -> Unit,
        accept: (DoubleArray) -> Boolean,
    ): LpSolveCursor<Unit> {
        check(!closed && activeSolve == null && context.numericalDeductions)
        return LpSolveCursor<Unit>(completed = { activeSolve = null }) {
            if (cancellation() || problem.hasEmptyRealDomain()) return@LpSolveCursor
            var layoutWork = 0L
            val relaxation = try {
                relaxation(sample, cancellation) { units -> layoutWork = saturatedAdd(layoutWork, units) }
            } finally {
                onLayoutWork(layoutWork)
            } ?: return@LpSolveCursor
            checkpoint(layoutWork)
            if (cancellation()) return@LpSolveCursor
            await(solvers.openSolveFloat(
                relaxation.model, cancellation, sink?.certificationObserver(LpRoute.STANDALONE),
                { result -> accept(relaxation.floatReals(result.primal, problem)) },
                relaxation.objectiveConstant.toDouble(),
            ))
        }.also { activeSolve = it }
    }

    private fun relaxation(
        sample: Sample,
        cancellation: ExecutionControl,
        realPins: DoubleArray? = null,
        onWork: ((Long) -> Unit)? = null,
    ): LpRelaxation? {
        try {
            val pins = Array(problem.numIntVars) { variable ->
                val value = sample.intValue(variable)
                integers[variable]?.takeIf { it.min == value } ?: IntDomain(value, value)
            }
            val domains = object : RelaxationDomains {
                override fun intDomain(varId: Int): IntDomain = pins[varId]
                override fun boolValue(varId: Int): Boolean = sample.boolValue(varId)
                override fun pinnedRealValue(realId: Int): Double = realPins?.getOrElse(realId) { Double.NaN }
                    ?: Double.NaN
            }
            val staged = LpBoundTrail(trail.state)
            if (staged.state.model.n > 0) {
                val requested = sources.liveBounds(domains)
                val weakens = (0 until staged.state.model.n).any { column ->
                    val previous = staged.state.model.column(column).bounds
                    val target = requested[column]
                    previous.lower?.let { target.lower == null || it.strongerThan(target.lower, false) } == true ||
                        previous.upper?.let { target.upper == null || it.strongerThan(target.upper, true) } == true
                }
                if (weakens && !staged.resetRoot(cancellation)) return null
            }
            val edit = sources.prepare(staged.state, domains, cancellation, onWork) ?: return null
            onWork?.invoke(edit.columns.size.toLong() + edit.rows.size + edit.bounds.size)
            val assertions = edit.boundAssertions(nextWitness, cancellation) ?: return null
            val before = staged.state.assertions.size
            if (!staged.replaceRows(edit.retired, edit.columns, edit.rows, false, cancellation,
                    edit.permanentRows, edit.objective, assertions) || !edit.isCurrent() || cancellation()
            ) {
                return null
            }
            val count = staged.state.assertions.size - before
            edit.commit()
            trail = staged
            nextWitness += count
            integers = Array(pins.size) { pins[it] }
            sources.prepareCompaction(trail.state, cancellation)?.let { compaction ->
                if (compaction.isCurrent() && trail.compact(compaction.remap, cancellation)) compaction.commit()
            }
            return sources.relaxation(
                trail.state,
                domains,
                includeSourceMap = false,
                onWork = onWork?.let { charge -> { work -> charge(saturatedAdd(work.structural, work.exact)) } },
            )
        } catch (_: LpAssemblyCancelled) {
            return null
        }
    }

    fun releaseSolvers() = release(false)

    private fun release(close: Boolean) {
        val pending = activeSolve
        activeSolve = null
        runAll(
            { if (pending?.isAdvancing != true) pending?.close() },
            {
                if (close) {
                    toleranceSolver?.close()
                    toleranceSolver = null
                    toleranceModel = null
                } else {
                    toleranceSolver?.releaseSolvers()
                }
            },
            { if (close) solvers.close() else solvers.releaseSolvers() },
        )
    }

    override fun close() {
        if (closed) return
        closed = true
        release(true)
    }
}

private const val LONG_HALF_BITS: Int = 32
private const val LOW_WORD_MASK: Long = 0xFFFF_FFFFL

private fun measuredLong(value: Long): MeasuredReal =
    MeasuredReal.exact((value shr LONG_HALF_BITS).toDouble()).scaled(LONG_HALF_BITS) +
        MeasuredReal.exact((value and LOW_WORD_MASK).toDouble())

internal class FloatLeafRetry(val accept: (Sample) -> Boolean, val refused: Boolean)

// Use a reduced-model tighter-tolerance retry when either:
// (1) a numerical leaf optimum only passed via scaled-row slack (failing `unscaled`), so polishing tries to find an
//     unscaled-feasible point without withdrawing the scaled optimum if none exists, or
// (2) source acceptance refused the first float optimum completely.
@Suppress("LongParameterList")
internal fun retryTargetForFloatLeaf(
    certified: CertifiedLpResult,
    relaxation: LpRelaxation,
    problem: Problem,
    sample: Sample,
    accept: ((Sample) -> Boolean)?,
    unscaled: ((Sample) -> Boolean)?,
    refused: Boolean,
    numericalDeductions: Boolean,
    realPins: DoubleArray? = null,
): FloatLeafRetry? {
    if (!numericalDeductions) return null
    val floatOptimum = certified.floatOptimum
    if (certified.verdict == LpVerdict.TOLERANCE_OPTIMUM && floatOptimum != null && unscaled != null) {
        val candidate = sample.copy(reals = relaxation.floatReals(floatOptimum.primal, problem, realPins))
        return if (!unscaled(candidate)) FloatLeafRetry(unscaled, refused = false) else null
    }
    if (refused && accept != null &&
        (certified.verdict == LpVerdict.INDETERMINATE || certified.verdict == LpVerdict.CERTIFIED_BOUND)
    ) {
        return FloatLeafRetry(accept, refused = true)
    }
    return null
}

@Suppress("LongParameterList")
private inline fun solveReducedLeafModel(
    model: LpModel,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    workLimit: Long,
    tightTol: Double,
    onWork: (Long) -> Unit,
    solve: (LpSolver) -> FloatLpResult?,
): FloatLpResult? = newLpSolver(
    model,
    cancellation = cancellation,
    componentSplit = true,
    factory = context.tunedEngineFactory,
    pricing = pricing,
    workLimit = workLimit,
    numericalDeductions = true,
    feasibilityTolerance = tightTol,
    tuning = context.tuning,
).use { solver ->
    solve(solver).also { onWork(solver.lastMetrics.workOps) }
}

private fun ReducedFloatLeafModel.extractReals(
    relaxation: LpRelaxation,
    problem: Problem,
    primal: DoubleArray,
): DoubleArray {
    val fullPrimal = fixedValues.copyOf()
    for (k in sourceColumns.indices) fullPrimal[sourceColumns[k]] = primal[k]
    return relaxation.floatReals(fullPrimal, problem)
}

private fun ReducedFloatLeafModel.measuredObjectiveLoss(
    basePrimal: DoubleArray,
    inwardPrimal: DoubleArray,
    scale: Double,
): MeasuredReal {
    if (basePrimal.size < model.n || inwardPrimal.size < model.n || !scale.isFinite() || scale <= 0.0) {
        return MeasuredReal.UNDECIDED
    }
    val sum = MeasuredReal.Sum()
    for (j in 0 until model.n) {
        val cost = model.costD(j)
        val a = basePrimal[j]
        val b = inwardPrimal[j]
        if (!cost.isFinite() || !a.isFinite() || !b.isFinite()) return MeasuredReal.UNDECIDED
        if (cost == 0.0 || a == b) continue
        sum.addProduct(cost, MeasuredReal.exact(b) - MeasuredReal.exact(a))
    }
    val raw = sum.total()
    return if (scale == 1.0) raw else raw * MeasuredReal.exact(scale).reciprocal()
}

private fun ReducedFloatLeafModel.measuredSourceObjective(
    relaxation: LpRelaxation,
    basePrimal: DoubleArray,
): MeasuredReal {
    if (!objectiveOffset.isDecided || basePrimal.size < model.n) return MeasuredReal.UNDECIDED
    val sum = MeasuredReal.Sum().add(objectiveOffset)
    for (j in 0 until model.n) {
        val cost = model.costD(j)
        val x = basePrimal[j]
        if (!cost.isFinite() || !x.isFinite()) return MeasuredReal.UNDECIDED
        if (cost != 0.0 && x != 0.0) sum.addProduct(cost, MeasuredReal.exact(x))
    }
    val exactObjective = relaxation.model.exactState?.model?.objective
    val constant = measuredLong(relaxation.objectiveConstant)
    return if (exactObjective == null) {
        sum.add(constant).total()
    } else {
        val internal = sum.total()
        val scale = exactObjective.scale.approximation
        val external = exactObjective.externalConstant.approximation
        when {
            !internal.isDecided || !scale.isFinite() || scale <= 0.0 || !external.isFinite() -> MeasuredReal.UNDECIDED
            scale == 1.0 -> MeasuredReal.Sum().add(internal).add(MeasuredReal.exact(external)).add(constant).total()
            else -> MeasuredReal.Sum()
                .add(internal * MeasuredReal.exact(scale).reciprocal())
                .add(MeasuredReal.exact(external))
                .add(constant)
                .total()
        }
    }
}

private fun MeasuredReal.minMagnitude(): Double = when {
    !isDecided || !lower.isFinite() || !upper.isFinite() -> Double.NaN
    lower <= 0.0 && upper >= 0.0 -> 0.0
    else -> minOf(abs(lower), abs(upper))
}

@Suppress("LongParameterList")
private fun ReducedFloatLeafModel.inwardLeafResult(
    relaxation: LpRelaxation,
    problem: Problem,
    sample: Sample,
    target: FloatLeafRetry,
    base: FloatLpResult,
    inward: FloatLpResult,
    context: LpSolveContext,
    tightTol: Double,
    cancellation: ExecutionControl,
): LeafRealResult? {
    val point = extractReals(relaxation, problem, inward.primal)
    if (!target.accept(sample.copy(reals = point)) || cancellation()) return null
    val exactScale = relaxation.model.exactState?.model?.objective?.scale?.approximation ?: 1.0
    val loss = measuredObjectiveLoss(base.primal, inward.primal, exactScale)
    val sourceMagnitude = measuredSourceObjective(relaxation, base.primal).minMagnitude()
    val optimal = loss.isDecided && loss.upper.isFinite() && sourceMagnitude.isFinite() &&
        loss.upper <= leafInwardOptimumLossTolerance(context.feasibilityTolerance, tightTol, sourceMagnitude)
    return when {
        optimal -> LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, point)
        target.refused -> LeafRealResult(LpVerdict.FEASIBLE, point, toleranceCompletion = true)
        else -> null
    }
}

@Suppress("LongParameterList", "CyclomaticComplexMethod")
private inline fun polishRefusedFloatLeaf(
    relaxation: LpRelaxation,
    problem: Problem,
    sample: Sample,
    target: FloatLeafRetry,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    workLimit: Long,
    solve: (LpSolver) -> FloatLpResult?,
): LeafRealResult? {
    val tightTol = leafRetryFeasibilityTolerance(context.feasibilityTolerance)
    val reduced = buildReducedFloatLeafModel(relaxation.model, cancellation) ?: return null
    if (!target.refused && reduced.droppedCount == 0 && tightTol >= context.feasibilityTolerance) return null
    var remainingWork = workLimit
    val result = solveReducedLeafModel(
        reduced.model, cancellation, context, pricing, remainingWork, tightTol,
        onWork = { spent -> if (workLimit > 0L) remainingWork = (remainingWork - spent).coerceAtLeast(0L) },
        solve = solve,
    )
    if (result == null || !result.optimal || cancellation()) return null
    val reals = reduced.extractReals(relaxation, problem, result.primal)
    if (target.accept(sample.copy(reals = reals)) && !cancellation()) {
        return LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, reals)
    }
    // An optimum accepted with scaled slack takes precedence over a rounded, more costly point.
    if (!target.refused) return null
    for (increase in listOf(true, false)) {
        if (cancellation()) return null
        val point = reduced.inwardPoint(relaxation, result, reals, increase, tightTol, cancellation) ?: continue
        if (target.accept(sample.copy(reals = point)) && !cancellation()) {
            return LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, point)
        }
    }
    // When outward binary64 rounding or simplex drift on active inequality faces pushed a multi-variable optimum
    // outside the source bands, pull active non-equality sides inward and re-solve the reduced leaf LP.
    for (toleranceStep in listOf(false, true)) {
        if (cancellation() || (workLimit > 0L && remainingWork <= 0L)) return null
        val inwardModel = buildInwardTightenedLeafModel(
            reduced.model, result.primal, tightTol, context.feasibilityTolerance, toleranceStep, cancellation,
        ) ?: continue
        val inward = solveReducedLeafModel(
            inwardModel, cancellation, context, pricing, remainingWork, tightTol,
            onWork = { spent -> if (workLimit > 0L) remainingWork = (remainingWork - spent).coerceAtLeast(0L) },
            solve = solve,
        ) ?: continue
        if (!inward.optimal || cancellation()) continue
        reduced.inwardLeafResult(
            relaxation, problem, sample, target, result, inward, context, tightTol, cancellation,
        )?.let { return it }
    }
    return null
}

// A tight result band can round outwards even after the reduced solve. Round basic real columns
// towards the interior, allowing at most one representable step in the minimized objective. Try each
// cost sign independently so a tight input endpoint need not move along with the result.
private fun ReducedFloatLeafModel.inwardPoint(
    relaxation: LpRelaxation,
    result: FloatLpResult,
    reals: DoubleArray,
    increase: Boolean,
    tolerance: Double,
    cancellation: ExecutionControl,
): DoubleArray? {
    if (!result.objective.isFinite() || result.duals.size != model.m || result.basis.status.size < model.n) return null
    val limit = minOf(tolerance, result.objective.nextUp() - result.objective)
    val point = reals.copyOf()
    var loss = 0.0
    for (column in sourceColumns.indices) {
        if (cancellation.stoppedAfter()) return null
        if (result.basis.status[column] != VarStatus.BASIC) continue
        val source = sourceColumns[column]
        val id = relaxation.colRealId.getOrElse(source) { -1 }
        if (id < 0) continue
        val sign = relaxation.colRealSign[source]
        // A source objective can be backed by an equality. Transfer its price to the real terms.
        var price = model.costD(column)
        if (price == 0.0) {
            model.forEachInColumnD(column) { row, coefficient ->
                if (cancellation.stoppedAfter()) return null
                val slack = model.n + row
                if (model.hasFiniteLower(slack) && model.hasFiniteUpper(slack) &&
                    model.lowerD(slack) == model.upperD(slack)
                ) price -= coefficient * result.duals[row]
            }
        }
        val cost = sign * price
        if (cost == 0.0 || (cost > 0) != increase) continue
        val value = reals[id]
        val rounded = if (increase) value.nextUp() else value.nextDown()
        val delta = rounded - value
        val primal = result.primal[column] + sign * delta
        if (!rounded.isFinite() || abs(delta) > tolerance ||
            (model.hasFiniteLower(column) && primal < model.lowerD(column)) ||
            (model.hasFiniteUpper(column) && primal > model.upperD(column))
        ) continue
        loss += cost * delta
        if (!loss.isFinite() || loss > limit) return null
        point[id] = rounded
    }
    return point.takeIf { loss > 0.0 }
}

@Suppress("LongParameterList")
internal fun retryRefusedFloatLeaf(
    relaxation: LpRelaxation,
    problem: Problem,
    sample: Sample,
    target: FloatLeafRetry,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    sink: LpStatsSink?,
    workLimit: Long = 0L,
): LeafRealResult? = polishRefusedFloatLeaf(
    relaxation, problem, sample, target, cancellation, context, pricing, workLimit,
) { solver ->
    try {
        solver.solve()
    } finally {
        sink?.certificationObserver(LpRoute.STANDALONE)
            ?.observeSolve(solver.lastMetrics, solver is ComponentLpSolverCapability)
    }
}

@Suppress("LongParameterList")
internal fun openRetryRefusedFloatLeaf(
    relaxation: LpRelaxation,
    problem: Problem,
    sample: Sample,
    target: FloatLeafRetry,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    sink: LpStatsSink?,
): LpSolveCursor<LeafRealResult?> = LpSolveCursor {
    var completedWork = 0L
    polishRefusedFloatLeaf(
        relaxation, problem, sample, target, cancellation, context, pricing, workLimit = 0L,
    ) { solver ->
        val observer = sink?.certificationObserver(LpRoute.STANDALONE)
        var reported = LpSolveMetrics()
        var solverWork = 0L
        fun totalWork(current: Long): Long {
            solverWork = maxOf(solverWork, current)
            return saturatedAdd(completedWork, solverWork)
        }
        fun report(finished: Boolean) {
            val actual = solver.lastMetrics
            val emitted = if (finished) actual else actual.copy(warmHits = 0)
            val delta = emitted - reported
            reported = emitted
            observer?.observeSolveProgress(delta, solver is ComponentLpSolverCapability, finished)
        }
        try {
            if (solver is ResumableLpSolver) {
                solver.openSolve(null).use { numerical ->
                    var step = numerical.advance(shouldPause = { shouldPause(totalWork(solver.currentWork)) })
                    while (step is LpSolveStep.Paused) {
                        report(finished = false)
                        if (cancellation()) return@LpSolveCursor null
                        checkpoint(totalWork(solver.currentWork))
                        if (cancellation()) return@LpSolveCursor null
                        step = numerical.advance(shouldPause = { shouldPause(totalWork(solver.currentWork)) })
                    }
                    (step as LpSolveStep.Completed).value
                }
            } else {
                solver.solve()
            }
        } finally {
            completedWork = saturatedAdd(completedWork, maxOf(solverWork, solver.lastMetrics.workOps))
            report(finished = true)
        }
    }
}
