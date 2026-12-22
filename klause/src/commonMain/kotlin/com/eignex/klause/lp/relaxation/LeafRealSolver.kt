package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveSession
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.selectedFactorProjections
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.solver.validation.floatingOptimumAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.theory.finiteLinearModel
import com.eignex.klause.theory.unconditionalFiniteLinearModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd

internal fun ((Sample) -> Boolean)?.openLeafToleranceSolve(
    sample: () -> Sample,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    componentSplit: Boolean,
    sink: LpStatsSink?,
    workLimit: Long? = null,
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
        val pinned = widened.problem.pinLeafIntegers(pins, cancellation)
            ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        var restored: DoubleArray? = null
        val acceptance: (Sample) -> Boolean = { point ->
            val reals = widened.restoreReals(pins, point.reals, cancellation)
            if (reals != null && check(leaf.copy(reals = reals, exactReals = null))) {
                restored = reals
                true
            } else false
        }
        LeafRealSolver(pinned, widened.objective, componentSplit, sink, context, pricing).use { solver ->
            val result = if (workLimit == null) await(solver.openSolve(pins, cancellation, acceptance))
            else solver.solve(pins, cancellation, acceptance, workLimit)
            val reals = restored
            when {
                cancellation() -> LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
                result.verdict == LpVerdict.INFEASIBLE ->
                    LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(), refutesWithinTolerance = true)
                result.verdict != LpVerdict.TOLERANCE_OPTIMUM || reals == null ->
                    LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
                widened.witnessOnly ->
                    LeafRealResult(LpVerdict.FEASIBLE, reals, toleranceCompletion = true)
                else -> LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, reals)
            }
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
    componentSplit: Boolean,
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
    LeafRealSolver(pinned, interior.objective, componentSplit, sink, context, pricing).use { solver ->
        await(solver.openFloatPoint(pins, cancellation, onSetupWork) { point ->
            val reals = interior.restoreReals(pins, point, cancellation) ?: return@openFloatPoint false
            if (!check(leaf.copy(reals = reals, exactReals = null))) return@openFloatPoint false
            restored = reals
            true
        })
    }
    restored.takeUnless { cancellation() }
}

private fun Problem.pinLeafIntegers(sample: Sample, cancellation: ExecutionControl): Problem? {
    if (sample.exactInts?.any { !it.fitsLong() } == true || cancellation()) return null
    // Retained row assembly reads its root domains even though every recovery query has fixed integers.
    val domains = Array(numIntVars) { id -> sample.intValue(id).let { IntDomain(it, it) } }
    return withDeclaredIntDomains(SourceIntDomains.ofDomains(domains))
}

private fun toleranceLeafResult(
    result: LeafRealResult,
    reals: DoubleArray?,
    witnessOnly: Boolean,
    cancellation: ExecutionControl,
): LeafRealResult = when {
    cancellation() -> LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    result.verdict == LpVerdict.INFEASIBLE ->
        LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(), refutesWithinTolerance = true)
    result.verdict != LpVerdict.TOLERANCE_OPTIMUM || reals == null ->
        LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    witnessOnly ->
        LeafRealResult(LpVerdict.FEASIBLE, reals, toleranceCompletion = true)
    else -> LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, reals)
}

private fun Problem.canRetainLeafIntegers(): Boolean =
    (0 until numIntVars).all { intBounds.hasLower(it) && intBounds.hasUpper(it) } ||
        factors.all { it is Linear }

internal class LeafRealSolver(
    private val problem: Problem,
    private val objective: LinearObjective?,
    private val componentSplit: Boolean = true,
    private val sink: LpStatsSink? = null,
    private val context: LpSolveContext = LpSolveContext.Production,
    private val pricing: LpPricingOptions = LpPricingOptions(),
) : AutoCloseable {
    private val encoders by lazy { problem.selectedFactorProjections() }
    private val sources = LpRetainedSources(problem, CpToLpRelaxation(problem, objective, projections = null))
    private var trail = LpBoundTrail(LpRetainedSources.emptyModel())
    private val solvers = LpSolveSession(context, pricing, componentSplit)
    private var integers = arrayOfNulls<IntDomain>(problem.numIntVars)
    private var nextWitness = 0L
    private var closed = false
    private var activeSolve: LpSolveCursor<*>? = null
    private var cachedLinearEncoding: Problem? = null
    private var checkedUnconditionalEncoding = false
    private var toleranceModel: LeafToleranceModel? = null
    private var toleranceSolver: LeafRealSolver? = null
    internal val emittedRegions: Long get() = sources.emittedRegions
    internal val toleranceEmittedRegions: Long get() = toleranceSolver?.emittedRegions ?: 0L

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
        return LeafRealSolver(widened.problem, widened.objective, componentSplit, sink, context, pricing).also {
            toleranceModel = widened
            toleranceSolver = it
        }
    }

    private fun openToleranceRetry(
        sample: Sample,
        cancellation: ExecutionControl,
        toleranceCheck: ((Sample) -> Boolean)?,
        workLimit: Long?,
    ): LpSolveCursor<LeafRealResult>? {
        if (!context.numericalDeductions || !toleranceCheck.permitsToleranceOptimum()) return null
        val check = toleranceCheck as? FiniteSourceAcceptance ?: return null
        val modelProvider = check.leafToleranceModel ?: return null
        return LpSolveCursor {
            if (workLimit == 0L || cancellation()) {
                return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            }
            val widened = modelProvider(cancellation)
                ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val pins = widened.reconstruct(sample)
            if (pins.exactInts?.any { !it.fitsLong() } == true || cancellation()) {
                return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            }
            runTolerancePins(widened, sample, pins, check, cancellation, workLimit)
        }
    }

    private suspend fun LpSolveCursor<LeafRealResult>.runTolerancePins(
        widened: LeafToleranceModel,
        sample: Sample,
        pins: Sample,
        check: FiniteSourceAcceptance,
        cancellation: ExecutionControl,
        workLimit: Long?,
    ): LeafRealResult {
        var restored: DoubleArray? = null
        val acceptance: (Sample) -> Boolean = { point ->
            val reals = widened.restoreReals(pins, point.reals, cancellation)
            if (reals != null && check(sample.copy(reals = reals, exactReals = null))) {
                restored = reals
                true
            } else false
        }
        val result = if (widened.problem.canRetainLeafIntegers()) {
            val retained = retainedToleranceSolver(widened)
            if (workLimit == null) await(retained.openSolve(pins, cancellation, acceptance))
            else retained.solve(pins, cancellation, acceptance, workLimit)
        } else {
            val pinned = widened.problem.pinLeafIntegers(pins, cancellation)
                ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            LeafRealSolver(pinned, widened.objective, componentSplit, sink, context, pricing).use { solver ->
                if (workLimit == null) await(solver.openSolve(pins, cancellation, acceptance))
                else solver.solve(pins, cancellation, acceptance, workLimit)
            }
        }
        return toleranceLeafResult(result, restored, widened.witnessOnly, cancellation)
    }

    fun solve(
        sample: Sample,
        cancellation: ExecutionControl = ExecutionControl.Never,
        toleranceCheck: ((Sample) -> Boolean)? = null,
        workLimit: Long = 0L,
        refinementLimits: LpRefinementLimits = context.refinementLimits,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        sink: LpStatsSink? = this.sink,
        sourceEncoding: Problem? = null,
    ): LeafRealResult {
        check(!closed) { "real leaf solver is closed" }
        check(activeSolve == null) { "real leaf solver is suspended" }
        require(sample.numIntVars == problem.numIntVars && sample.numBoolVars == problem.numBoolVars)
        if (cancellation()) return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding)
            ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val relaxation = try {
            relaxation(sample, cancellation)
        } catch (_: LpAssemblyCancelled) {
            null
        } ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val certified = solvers.solve(
            relaxation.model,
            cancellation = cancellation,
            workLimit = workLimit,
            observer = sink?.certificationObserver(LpRoute.STANDALONE),
            floatAccept = toleranceCheck.floatingOptimumAcceptance()?.let { check ->
                { result -> check(sample.copy(reals = relaxation.floatReals(result.primal, problem))) }
            },
            floatOffset = relaxation.objectiveConstant.toDouble(),
            claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
            acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
            refinementLimits = refinementLimits,
            continuationLimits = continuationLimits,
        )
        if (certified.verdict == LpVerdict.INFEASIBLE) {
            val remaining = if (workLimit == 0L) null else (workLimit - solvers.lastSolveWork).coerceAtLeast(0L)
            val retry = openToleranceRetry(sample, cancellation, toleranceCheck, remaining)
            retry?.use { return (it.advance() as LpSolveStep.Completed).value }
        }
        return relaxation.leafResult(certified, problem, objective, sample, sink)
            .checkedEncoding(encoded, sample, cancellation)
            .also { it.observeConsumption(sink) }
    }

    fun openSolve(
        sample: Sample,
        cancellation: ExecutionControl = ExecutionControl.Never,
        toleranceCheck: ((Sample) -> Boolean)? = null,
        refinementLimits: LpRefinementLimits = context.refinementLimits,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
    ): LpSolveCursor<LeafRealResult> {
        check(!closed && activeSolve == null) { "real leaf solver is closed or suspended" }
        require(sample.numIntVars == problem.numIntVars && sample.numBoolVars == problem.numBoolVars)
        return LpSolveCursor<LeafRealResult>(completed = { activeSolve = null }) {
            if (cancellation()) return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding = null)
                ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val relaxation = try {
                relaxation(sample, cancellation)
            } catch (_: LpAssemblyCancelled) {
                null
            } ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val certified = solvers.openSolve(
                relaxation.model,
                cancellation = cancellation,
                observer = sink?.certificationObserver(LpRoute.STANDALONE),
                floatAccept = toleranceCheck.floatingOptimumAcceptance()?.let { check ->
                    { result -> check(sample.copy(reals = relaxation.floatReals(result.primal, problem))) }
                },
                floatOffset = relaxation.objectiveConstant.toDouble(),
                claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
                refinementLimits = refinementLimits,
                continuationLimits = continuationLimits,
            ).use { cursor ->
                var step = cursor.advance(shouldPause = { shouldPause(cursor.work) })
                while (step is LpSolveStep.Paused) {
                    pauseAt(cursor.work)
                    step = cursor.advance(shouldPause = { shouldPause(cursor.work) })
                }
                (step as LpSolveStep.Completed<CertifiedLpResult>).value
            }
            if (certified.verdict == LpVerdict.INFEASIBLE) {
                val retry = openToleranceRetry(sample, cancellation, toleranceCheck, workLimit = null)
                if (retry != null) return@LpSolveCursor await(retry)
            }
            val result = relaxation.leafResult(certified, problem, objective, sample, sink)
                .checkedEncoding(encoded, sample, cancellation)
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
            if (cancellation()) return@LpSolveCursor
            var layoutWork = 0L
            val relaxation = try {
                relaxation(sample, cancellation) { units -> layoutWork = saturatedAdd(layoutWork, units) }
            } catch (_: LpAssemblyCancelled) {
                null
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
        onWork: ((Long) -> Unit)? = null,
    ): LpRelaxation? {
        val pins = Array(problem.numIntVars) { variable ->
            val value = sample.intValue(variable)
            integers[variable]?.takeIf { it.min == value } ?: IntDomain(value, value)
        }
        val domains = object : RelaxationDomains {
            override fun intDomain(varId: Int): IntDomain = pins[varId]
            override fun boolValue(varId: Int): Boolean = sample.boolValue(varId)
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
    }

    fun releaseSolvers() = release(false)

    @Suppress("TooGenericExceptionCaught")
    private fun release(close: Boolean) {
        val pending = activeSolve
        activeSolve = null
        var failure: Throwable? = null
        try {
            if (pending?.isAdvancing != true) pending?.close()
        } catch (cleanup: Throwable) {
            failure = cleanup
        }
        try {
            if (close) {
                toleranceSolver?.close()
                toleranceSolver = null
                toleranceModel = null
            } else {
                toleranceSolver?.releaseSolvers()
            }
        } catch (cleanup: Throwable) {
            if (failure == null) failure = cleanup else if (failure !== cleanup) failure.addSuppressed(cleanup)
        }
        try {
            if (close) solvers.close() else solvers.releaseSolvers()
        } catch (cleanup: Throwable) {
            if (failure == null) failure = cleanup else if (failure !== cleanup) failure.addSuppressed(cleanup)
        }
        failure?.let { throw it }
    }

    override fun close() {
        if (closed) return
        closed = true
        release(true)
    }
}
