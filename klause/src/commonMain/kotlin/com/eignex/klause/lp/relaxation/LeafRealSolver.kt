package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolveSession
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.projection.selectedFactorProjections
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.solver.validation.floatingOptimumAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.unscaledOptimumAcceptance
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
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd

internal fun ((Sample) -> Boolean)?.openLeafToleranceSolve(
    sample: () -> Sample,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    sink: LpStatsSink?,
    workLimit: Long? = null,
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
            return@LpSolveCursor toleranceResult(solver, widened, leaf, pins, check, cancellation, workLimit)
        }
        val pinned = widened.problem.pinLeafIntegers(pins, cancellation)
            ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        LeafRealSolver(pinned, widened.objective, sink, context, pricing).use { solver ->
            toleranceResult(solver, widened, leaf, pins, check, cancellation, workLimit)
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

private suspend fun LpSolveCursor<LeafRealResult>.toleranceResult(
    solver: LeafRealSolver,
    widened: LeafToleranceModel,
    leaf: Sample,
    pins: Sample,
    check: FiniteSourceAcceptance,
    cancellation: ExecutionControl,
    workLimit: Long?,
): LeafRealResult {
    var restored: DoubleArray? = null
    val acceptance: (Sample) -> Boolean = { point ->
        val reals = widened.restoreReals(pins, point.reals, cancellation)
        if (reals != null && check(leaf.copy(reals = reals, exactReals = null))) {
            restored = reals
            true
        } else false
    }
    val result = if (workLimit == null) await(solver.openSolve(pins, cancellation, acceptance))
    else solver.solve(pins, cancellation, acceptance, workLimit)
    val reals = restored
    return when {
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

private fun Problem.canRetainLeafIntegers(): Boolean =
    (0 until numIntVars).all { intBounds.hasLower(it) && intBounds.hasUpper(it) } ||
        factors.all { it is Linear }

internal class LeafRealSolver(
    private val problem: Problem,
    private val objective: LinearObjective?,
    private val sink: LpStatsSink? = null,
    private val context: LpSolveContext = LpSolveContext.Production,
    private val pricing: LpPricingOptions = LpPricingOptions(),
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
    ): LpSolveCursor<LeafRealResult>? = toleranceCheck.openLeafToleranceSolve(
        { sample }, cancellation, context, pricing, sink, workLimit,
    ) { widened, pins ->
        if (pins.fitsLongIntegers() && !cancellation() && widened.problem.canRetainLeafIntegers()) {
            retainedToleranceSolver(widened)
        } else null
    }

    fun solve(
        sample: Sample,
        cancellation: ExecutionControl = ExecutionControl.Never,
        toleranceCheck: ((Sample) -> Boolean)? = null,
        workLimit: Long = 0L,
        refinementLimits: LpRefinementLimits? = null,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        sink: LpStatsSink? = this.sink,
        sourceEncoding: Problem? = null,
    ): LeafRealResult {
        check(!closed) { "real leaf solver is closed" }
        check(activeSolve == null) { "real leaf solver is suspended" }
        require(sample.numIntVars == problem.numIntVars && sample.numBoolVars == problem.numBoolVars)
        if (cancellation()) return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        if (problem.hasEmptyRealDomain()) {
            return LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(), refutesWithinTolerance = true)
        }
        val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding)
            ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val relaxation = try {
            relaxation(sample, cancellation)
        } catch (_: LpAssemblyCancelled) {
            null
        } ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val accept = toleranceCheck.floatingOptimumAcceptance()
        val unscaled = toleranceCheck.unscaledOptimumAcceptance()
        var refused = false
        val certified = solvers.solve(
            relaxation.model,
            cancellation = cancellation,
            workLimit = workLimit,
            observer = sink?.certificationObserver(LpRoute.STANDALONE),
            floatAccept = accept?.let { check ->
                { result ->
                    check(sample.copy(reals = relaxation.floatReals(result.primal, problem)))
                        .also { if (!it) refused = true }
                }
            },
            floatOffset = relaxation.objectiveConstant.toDouble(),
            claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
            acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
            refinementLimits = refinementLimits,
            continuationLimits = continuationLimits,
            citeFloatInfeasibility = false,
        )
        if (certified.verdict == LpVerdict.INFEASIBLE) {
            val remaining = if (workLimit == 0L) null else (workLimit - solvers.lastSolveWork).coerceAtLeast(0L)
            val retry = openToleranceRetry(sample, cancellation, toleranceCheck, remaining)
            retry?.use { return (it.advance() as LpSolveStep.Completed).value }
        }
        val polishTarget = retryTargetForFloatLeaf(
            certified, relaxation, problem, sample, accept, unscaled, refused, context.numericalDeductions,
        )
        if (polishTarget != null && !cancellation()) {
            val remaining = if (workLimit == 0L) 0L else (workLimit - solvers.lastSolveWork).coerceAtLeast(0L)
            if (workLimit == 0L || remaining > 0L) {
                retryRefusedFloatLeaf(
                    relaxation, problem, sample, polishTarget, cancellation, context, pricing, sink, remaining,
                )?.let { retried ->
                    return retried.checkedEncoding(encoded, sample, cancellation).also { it.observeConsumption(sink) }
                }
            }
        }
        return relaxation.leafResult(certified, problem, objective, sample, sink)
            .checkedEncoding(encoded, sample, cancellation)
            .also { it.observeConsumption(sink) }
    }

    fun openSolve(
        sample: Sample,
        cancellation: ExecutionControl = ExecutionControl.Never,
        toleranceCheck: ((Sample) -> Boolean)? = null,
        refinementLimits: LpRefinementLimits? = null,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
    ): LpSolveCursor<LeafRealResult> {
        check(!closed && activeSolve == null) { "real leaf solver is closed or suspended" }
        require(sample.numIntVars == problem.numIntVars && sample.numBoolVars == problem.numBoolVars)
        return LpSolveCursor<LeafRealResult>(completed = { activeSolve = null }) {
            if (cancellation()) return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            if (problem.hasEmptyRealDomain()) {
                return@LpSolveCursor LeafRealResult(
                    LpVerdict.INFEASIBLE,
                    emptyDoubleArray(),
                    refutesWithinTolerance = true,
                )
            }
            val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding = null)
                ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val relaxation = try {
                relaxation(sample, cancellation)
            } catch (_: LpAssemblyCancelled) {
                null
            } ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val accept = toleranceCheck.floatingOptimumAcceptance()
            val unscaled = toleranceCheck.unscaledOptimumAcceptance()
            var refused = false
            val certified = await(solvers.openSolve(
                relaxation.model,
                cancellation = cancellation,
                observer = sink?.certificationObserver(LpRoute.STANDALONE),
                floatAccept = accept?.let { check ->
                    { result ->
                        check(sample.copy(reals = relaxation.floatReals(result.primal, problem)))
                            .also { if (!it) refused = true }
                    }
                },
                floatOffset = relaxation.objectiveConstant.toDouble(),
                claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
                refinementLimits = refinementLimits,
                continuationLimits = continuationLimits,
                citeFloatInfeasibility = false,
            ))
            if (certified.verdict == LpVerdict.INFEASIBLE) {
                val retry = openToleranceRetry(sample, cancellation, toleranceCheck, workLimit = null)
                if (retry != null) return@LpSolveCursor await(retry)
            }
            val polishTarget = retryTargetForFloatLeaf(
                certified, relaxation, problem, sample, accept, unscaled, refused, context.numericalDeductions,
            )
            if (polishTarget != null && !cancellation()) {
                await(openRetryRefusedFloatLeaf(
                    relaxation, problem, sample, polishTarget, cancellation, context, pricing, sink,
                ))?.let { retried ->
                    val checked = retried.checkedEncoding(encoded, sample, cancellation)
                    return@LpSolveCursor if (cancellation()) LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
                    else checked.also { it.observeConsumption(sink) }
                }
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
            if (cancellation() || problem.hasEmptyRealDomain()) return@LpSolveCursor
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

private class ReducedFloatLeafModel(
    val model: LpModel,
    val sourceColumns: IntArray,
    val fixedValues: DoubleArray,
    val droppedCount: Int,
)

// Substitutes fixed discrete columns out of a leaf LP so inactive big-M coefficients no longer distort row scaling
// when re-solving a refused numerical leaf optimum under a tighter simplex tolerance.
private fun buildReducedFloatLeafModel(
    model: LpModel,
    cancellation: ExecutionControl,
): ReducedFloatLeafModel? {
    if (model.n == 0 || model.m == 0 || cancellation()) return null
    val dropped = BooleanArray(model.n)
    val fixedValues = DoubleArray(model.n)
    val droppedCount = markFixedDiscreteColumns(model, dropped, fixedValues, cancellation) ?: return null
    val kept = model.n - droppedCount
    if (kept == 0) return null
    val builder = LpBuilder()
    val newCol = IntArray(model.n) { -1 }
    val sourceColumns = IntArray(kept)
    if (!addReducedColumns(model, dropped, builder, newCol, sourceColumns)) return null
    val rows = collectReducedRows(model, dropped, fixedValues, newCol, cancellation) ?: return null
    if (!emitReducedRows(model, rows, builder, cancellation)) return null
    return ReducedFloatLeafModel(builder.build(Sense.MINIMIZE), sourceColumns, fixedValues, droppedCount)
}

private fun markFixedDiscreteColumns(
    model: LpModel,
    dropped: BooleanArray,
    fixedValues: DoubleArray,
    cancellation: ExecutionControl,
): Int? {
    var droppedCount = 0
    for (j in 0 until model.n) {
        if (cancellation.stoppedAfter()) return null
        if (!model.colContinuous[j] && model.fixed(j) && model.loShiftD(j) == 0.0) {
            val value = model.lowerD(j)
            if (value.isFinite()) {
                dropped[j] = true
                fixedValues[j] = value
                droppedCount++
            }
        }
    }
    return droppedCount
}

private fun addReducedColumns(
    model: LpModel,
    dropped: BooleanArray,
    builder: LpBuilder,
    newCol: IntArray,
    sourceColumns: IntArray,
): Boolean {
    for (j in 0 until model.n) {
        if (dropped[j]) continue
        val lo = if (model.hasFiniteLower(j)) model.lowerD(j) else null
        val hi = if (model.hasFiniteUpper(j)) model.upperD(j) else null
        val cost = model.costD(j)
        if ((lo != null && !lo.isFinite()) || (hi != null && !hi.isFinite()) || !cost.isFinite() ||
            (lo != null && hi != null && lo > hi)
        ) return false
        val mapped = builder.addRealVar(lower = lo, upper = hi, cost = cost)
        newCol[j] = mapped
        sourceColumns[mapped] = j
    }
    return true
}

private class ReducedRowTable(
    val rowStart: IntArray,
    val rowCols: IntArray,
    val rowVals: DoubleArray,
    val fixedShift: Array<MeasuredReal.Sum?>,
)

private fun collectReducedRows(
    model: LpModel,
    dropped: BooleanArray,
    fixedValues: DoubleArray,
    newCol: IntArray,
    cancellation: ExecutionControl,
): ReducedRowTable? {
    val rowCounts = IntArray(model.m)
    val fixedShift = arrayOfNulls<MeasuredReal.Sum>(model.m)
    var totalEntries = 0
    for (j in 0 until model.n) {
        if (cancellation.stoppedAfter()) return null
        if (dropped[j]) {
            val value = fixedValues[j]
            if (value == 0.0) continue
            val exactValue = MeasuredReal.exact(value)
            model.forEachInColumnD(j) { row, coeff ->
                if (coeff != 0.0) {
                    val sum = fixedShift[row] ?: MeasuredReal.Sum().also { fixedShift[row] = it }
                    sum.addProduct(coeff, exactValue)
                }
            }
        } else {
            model.forEachInColumnD(j) { row, coeff ->
                if (coeff != 0.0) {
                    if (!coeff.isFinite()) return null
                    rowCounts[row]++
                    totalEntries++
                }
            }
        }
    }
    val rowStart = IntArray(model.m + 1)
    for (i in 0 until model.m) rowStart[i + 1] = rowStart[i] + rowCounts[i]
    val rowCursor = rowStart.copyOf()
    val rowCols = IntArray(totalEntries)
    val rowVals = DoubleArray(totalEntries)
    for (j in 0 until model.n) {
        val mapped = newCol[j]
        if (mapped < 0) continue
        if (cancellation.stoppedAfter()) return null
        model.forEachInColumnD(j) { row, coeff ->
            if (coeff != 0.0) {
                val slot = rowCursor[row]++
                rowCols[slot] = mapped
                rowVals[slot] = coeff
            }
        }
    }
    return ReducedRowTable(rowStart, rowCols, rowVals, fixedShift)
}

private fun emitReducedRows(
    model: LpModel,
    rows: ReducedRowTable,
    builder: LpBuilder,
    cancellation: ExecutionControl,
): Boolean {
    for (i in 0 until model.m) {
        val start = rows.rowStart[i]
        val end = rows.rowStart[i + 1]
        if (cancellation.stoppedAfter(1L + (end - start))) return false
        if (start == end) continue
        val sc = model.n + i
        val hasLo = model.hasFiniteLower(sc)
        val hasHi = model.hasFiniteUpper(sc)
        if (!hasLo && !hasHi) continue
        val rawRhs = model.rhsD(i)
        if (!rawRhs.isFinite()) return false
        val rhsMeasured = rows.fixedShift[i]?.let { MeasuredReal.exact(rawRhs) - it.total() }
            ?: MeasuredReal.exact(rawRhs)
        if (!rhsMeasured.isDecided) return false
        if (!addReducedRow(model, sc, hasLo, hasHi, rhsMeasured,
                rows.rowCols.copyOfRange(start, end), rows.rowVals.copyOfRange(start, end), builder)
        ) return false
    }
    return true
}

@Suppress("LongParameterList")
private fun addReducedRow(
    model: LpModel,
    slackCol: Int,
    hasLo: Boolean,
    hasHi: Boolean,
    rhsMeasured: MeasuredReal,
    cols: IntArray,
    vals: DoubleArray,
    builder: LpBuilder,
): Boolean = when {
    hasLo && hasHi -> {
        val sLo = model.lowerD(slackCol)
        val sHi = model.upperD(slackCol)
        val upper = (rhsMeasured - MeasuredReal.exact(sLo)).value
        when {
            !sLo.isFinite() || !sHi.isFinite() || sLo > sHi || !upper.isFinite() -> false
            sLo == sHi -> {
                builder.addRealRow(cols, vals, Relation.EQ, upper)
                true
            }
            else -> {
                val lower = (rhsMeasured - MeasuredReal.exact(sHi)).value
                if (!lower.isFinite() || lower > upper) false
                else {
                    builder.addRealRange(cols, vals, lower, upper, preserveFloatSides = false)
                    true
                }
            }
        }
    }
    hasLo -> {
        val sLo = model.lowerD(slackCol)
        val upper = (rhsMeasured - MeasuredReal.exact(sLo)).value
        if (!sLo.isFinite() || !upper.isFinite()) false
        else {
            builder.addRealRow(cols, vals, Relation.LE, upper)
            true
        }
    }
    else -> {
        val sHi = model.upperD(slackCol)
        val lower = (rhsMeasured - MeasuredReal.exact(sHi)).value
        if (!sHi.isFinite() || !lower.isFinite()) false
        else {
            builder.addRealRow(cols, vals, Relation.GE, lower)
            true
        }
    }
}

// Returns the acceptance predicate for a reduced-model tighter-tolerance retry when either:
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
): ((Sample) -> Boolean)? {
    if (!numericalDeductions) return null
    val floatOptimum = certified.floatOptimum
    if (certified.verdict == LpVerdict.TOLERANCE_OPTIMUM && floatOptimum != null && unscaled != null) {
        val candidate = sample.copy(reals = relaxation.floatReals(floatOptimum.primal, problem))
        return if (!unscaled(candidate)) unscaled else null
    }
    if (refused && accept != null &&
        (certified.verdict == LpVerdict.INDETERMINATE || certified.verdict == LpVerdict.CERTIFIED_BOUND)
    ) {
        return accept
    }
    return null
}

@Suppress("LongParameterList")
internal fun retryRefusedFloatLeaf(
    relaxation: LpRelaxation,
    problem: Problem,
    sample: Sample,
    accept: (Sample) -> Boolean,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    sink: LpStatsSink?,
    workLimit: Long = 0L,
): LeafRealResult? {
    val tightTol = leafRetryFeasibilityTolerance(context.feasibilityTolerance)
    val reduced = buildReducedFloatLeafModel(relaxation.model, cancellation) ?: return null
    if (reduced.droppedCount == 0 && tightTol >= context.feasibilityTolerance) return null
    val observer = sink?.certificationObserver(LpRoute.STANDALONE)
    val result = newLpSolver(
        reduced.model,
        cancellation = cancellation,
        componentSplit = true,
        factory = context.tunedEngineFactory,
        pricing = pricing,
        workLimit = workLimit,
        numericalDeductions = true,
        feasibilityTolerance = tightTol,
        tuning = context.tuning,
    ).use { solver ->
        try {
            solver.solve()
        } finally {
            observer?.observeSolve(solver.lastMetrics, solver is ComponentLpSolverCapability)
        }
    }
    if (result == null || !result.optimal || cancellation()) return null
    val fullPrimal = reduced.fixedValues.copyOf()
    for (k in reduced.sourceColumns.indices) fullPrimal[reduced.sourceColumns[k]] = result.primal[k]
    val reals = relaxation.floatReals(fullPrimal, problem)
    return if (accept(sample.copy(reals = reals)) && !cancellation()) {
        LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, reals)
    } else null
}

@Suppress("LongParameterList")
internal fun openRetryRefusedFloatLeaf(
    relaxation: LpRelaxation,
    problem: Problem,
    sample: Sample,
    accept: (Sample) -> Boolean,
    cancellation: ExecutionControl,
    context: LpSolveContext,
    pricing: LpPricingOptions,
    sink: LpStatsSink?,
): LpSolveCursor<LeafRealResult?> = LpSolveCursor {
    val tightTol = leafRetryFeasibilityTolerance(context.feasibilityTolerance)
    val reduced = buildReducedFloatLeafModel(relaxation.model, cancellation) ?: return@LpSolveCursor null
    if (reduced.droppedCount == 0 && tightTol >= context.feasibilityTolerance) return@LpSolveCursor null
    val observer = sink?.certificationObserver(LpRoute.STANDALONE)
    val result = newLpSolver(
        reduced.model,
        cancellation = cancellation,
        componentSplit = true,
        factory = context.tunedEngineFactory,
        pricing = pricing,
        workLimit = 0L,
        numericalDeductions = true,
        feasibilityTolerance = tightTol,
        tuning = context.tuning,
    ).use { solver ->
        var reported = LpSolveMetrics()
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
                    var step = numerical.advance(shouldPause = { shouldPause(solver.currentWork) })
                    while (step is LpSolveStep.Paused) {
                        report(finished = false)
                        if (cancellation()) return@LpSolveCursor null
                        checkpoint(solver.currentWork)
                        if (cancellation()) return@LpSolveCursor null
                        step = numerical.advance(shouldPause = { shouldPause(solver.currentWork) })
                    }
                    (step as LpSolveStep.Completed).value
                }
            } else {
                solver.solve()
            }
        } finally {
            report(finished = true)
        }
    }
    if (result == null || !result.optimal || cancellation()) return@LpSolveCursor null
    val fullPrimal = reduced.fixedValues.copyOf()
    for (k in reduced.sourceColumns.indices) fullPrimal[reduced.sourceColumns[k]] = result.primal[k]
    val reals = relaxation.floatReals(fullPrimal, problem)
    if (accept(sample.copy(reals = reals)) && !cancellation()) {
        LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, reals)
    } else null
}
