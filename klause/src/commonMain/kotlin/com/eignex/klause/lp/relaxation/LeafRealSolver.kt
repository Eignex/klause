package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.FloatLpResult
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
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.Sense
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
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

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
        problem.emptyRealDomainLeaf()?.let { return it }
        val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding)
            ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        val relaxation = relaxation(sample, cancellation)
            ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
        return relaxation.solveLeaf(
            problem, objective, sample, encoded, cancellation, toleranceCheck, context, sink,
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
                    citeFloatInfeasibility = false,
                )
            },
            retryInfeasible = {
                val remaining = if (workLimit == 0L) null else (workLimit - solvers.lastSolveWork).coerceAtLeast(0L)
                openToleranceRetry(sample, cancellation, toleranceCheck, remaining)?.let { return it.complete() }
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

    fun openSolve(
        sample: Sample,
        cancellation: ExecutionControl = ExecutionControl.Never,
        toleranceCheck: ((Sample) -> Boolean)? = null,
        refinementLimits: LpRefinementLimits? = null,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        sourceEncoding: Problem? = null,
    ): LpSolveCursor<LeafRealResult> {
        check(!closed && activeSolve == null) { "real leaf solver is closed or suspended" }
        require(sample.numIntVars == problem.numIntVars && sample.numBoolVars == problem.numBoolVars)
        return LpSolveCursor<LeafRealResult>(completed = { activeSolve = null }) {
            if (cancellation()) return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            problem.emptyRealDomainLeaf()?.let { return@LpSolveCursor it }
            val encoded = resolveSourceEncoding(sample, cancellation, sourceEncoding)
                ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val relaxation = relaxation(sample, cancellation)
                ?: return@LpSolveCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
            val result = relaxation.solveLeaf(
                problem, objective, sample, encoded, cancellation, toleranceCheck, context, sink,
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
                        citeFloatInfeasibility = false,
                    ))
                },
                retryInfeasible = {
                    openToleranceRetry(sample, cancellation, toleranceCheck, workLimit = null)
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

private class ReducedFloatLeafModel(
    val model: LpModel,
    val sourceColumns: IntArray,
    val fixedValues: DoubleArray,
    val droppedCount: Int,
    val objectiveOffset: MeasuredReal,
)

private const val LONG_HALF_BITS: Int = 32
private const val LOW_WORD_MASK: Long = 0xFFFF_FFFFL

private fun measuredLong(value: Long): MeasuredReal =
    MeasuredReal.exact((value shr LONG_HALF_BITS).toDouble()).scaled(LONG_HALF_BITS) +
        MeasuredReal.exact((value and LOW_WORD_MASK).toDouble())

private fun omittedObjectiveOffset(
    model: LpModel,
    dropped: BooleanArray,
    fixedValues: DoubleArray,
): MeasuredReal {
    val sum = MeasuredReal.Sum().add(MeasuredReal.exact(model.objConstantD))
    for (j in 0 until model.n) {
        if (!dropped[j]) continue
        val cost = model.costD(j)
        if (!cost.isFinite()) return MeasuredReal.UNDECIDED
        if (cost != 0.0 && fixedValues[j] != 0.0) {
            sum.addProduct(cost, MeasuredReal.exact(fixedValues[j]))
        }
    }
    return sum.total()
}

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
    val objectiveOffset = omittedObjectiveOffset(model, dropped, fixedValues)
    return ReducedFloatLeafModel(
        builder.build(Sense.MINIMIZE), sourceColumns, fixedValues, droppedCount, objectiveOffset,
    )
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
): FloatLeafRetry? {
    if (!numericalDeductions) return null
    val floatOptimum = certified.floatOptimum
    if (certified.verdict == LpVerdict.TOLERANCE_OPTIMUM && floatOptimum != null && unscaled != null) {
        val candidate = sample.copy(reals = relaxation.floatReals(floatOptimum.primal, problem))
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

private class InwardRowTable(
    val rowStart: IntArray,
    val rowCols: IntArray,
    val rowVals: DoubleArray,
    val activity: DoubleArray,
    val magnitude: DoubleArray,
    val minAbsCoeff: DoubleArray,
    val maxAbsCoeff: DoubleArray,
)

private fun inwardRowScale(minAbsCoeff: Double, maxAbsCoeff: Double, magnitude: Double): Double =
    maxOf(minAbsCoeff, minOf(maxAbsCoeff, magnitude))

@Suppress("LongParameterList")
private fun buildInwardTightenedLeafModel(
    model: LpModel,
    primal: DoubleArray,
    tightTol: Double,
    feasibilityTolerance: Double,
    toleranceStep: Boolean,
    cancellation: ExecutionControl,
): LpModel? {
    if (model.n == 0 || primal.size < model.n || cancellation()) return null
    for (j in 0 until model.n) {
        if (!primal[j].isFinite()) return null
    }
    val builder = LpBuilder()
    var tightened = addInwardColumns(
        model, primal, tightTol, feasibilityTolerance, toleranceStep, builder, cancellation,
    ) ?: return null
    val rows = collectInwardRows(model, primal, cancellation) ?: return null
    val rowsTightened = emitInwardRows(
        model, rows, tightTol, feasibilityTolerance, toleranceStep, builder, cancellation,
    ) ?: return null
    tightened = tightened || rowsTightened
    return if (tightened && !cancellation()) builder.build(Sense.MINIMIZE) else null
}

@Suppress("LongParameterList")
private fun tightenedBoundSide(
    raw: Double,
    value: Double,
    span: Double,
    limit: Double?,
    upper: Boolean,
    tightTol: Double,
    feasibilityTolerance: Double,
    toleranceStep: Boolean,
): Double {
    val gap = if (upper) raw - value else value - raw
    if (gap > leafInwardActiveTolerance(tightTol, abs(raw))) return raw
    val rawShift = leafInwardBoundMargin(tightTol, feasibilityTolerance, raw, toleranceStep)
    val shift = if (span.isFinite()) minOf(rawShift, span * LEAF_INWARD_RANGE_CAP_FRACTION) else rawShift
    if (shift <= 0.0) return raw
    val next = if (upper) raw - shift else raw + shift
    val valid = next.isFinite() && if (upper) {
        next < raw && (limit == null || next >= limit)
    } else {
        next > raw && (limit == null || next <= limit)
    }
    return if (valid) next else raw
}

@Suppress("LongParameterList")
private fun addInwardColumns(
    model: LpModel,
    primal: DoubleArray,
    tightTol: Double,
    feasibilityTolerance: Double,
    toleranceStep: Boolean,
    builder: LpBuilder,
    cancellation: ExecutionControl,
): Boolean? {
    var tightened = false
    for (j in 0 until model.n) {
        if (cancellation.stoppedAfter()) return null
        val rawLo = if (model.hasFiniteLower(j)) model.lowerD(j) else null
        val rawHi = if (model.hasFiniteUpper(j)) model.upperD(j) else null
        val cost = model.costD(j)
        if ((rawLo != null && !rawLo.isFinite()) || (rawHi != null && !rawHi.isFinite()) || !cost.isFinite() ||
            (rawLo != null && rawHi != null && rawLo > rawHi)
        ) return null
        var lo = rawLo
        var hi = rawHi
        if (rawLo == null || rawHi == null || rawLo < rawHi) {
            val x = primal[j]
            val span = if (rawLo != null && rawHi != null) rawHi - rawLo else Double.POSITIVE_INFINITY
            if (rawLo != null) {
                lo = tightenedBoundSide(rawLo, x, span, hi, false, tightTol, feasibilityTolerance, toleranceStep)
                if (lo != rawLo) tightened = true
            }
            if (rawHi != null) {
                hi = tightenedBoundSide(rawHi, x, span, lo, true, tightTol, feasibilityTolerance, toleranceStep)
                if (hi != rawHi) tightened = true
            }
        }
        builder.addRealVar(lower = lo, upper = hi, cost = cost)
    }
    return tightened
}

private fun collectInwardRows(
    model: LpModel,
    primal: DoubleArray,
    cancellation: ExecutionControl,
): InwardRowTable? {
    val rowCounts = IntArray(model.m)
    val activity = DoubleArray(model.m)
    val magnitude = DoubleArray(model.m)
    val minAbsCoeff = DoubleArray(model.m) { Double.POSITIVE_INFINITY }
    val maxAbsCoeff = DoubleArray(model.m)
    var totalEntries = 0
    for (j in 0 until model.n) {
        if (cancellation.stoppedAfter()) return null
        val x = primal[j]
        model.forEachInColumnD(j) { row, coeff ->
            if (coeff != 0.0) {
                if (!coeff.isFinite()) return null
                rowCounts[row]++
                totalEntries++
                val absCoeff = abs(coeff)
                if (absCoeff < minAbsCoeff[row]) minAbsCoeff[row] = absCoeff
                if (absCoeff > maxAbsCoeff[row]) maxAbsCoeff[row] = absCoeff
                val term = coeff * x
                if (!term.isFinite()) return null
                activity[row] += term
                magnitude[row] += abs(term)
            }
        }
    }
    val rowStart = IntArray(model.m + 1)
    for (i in 0 until model.m) rowStart[i + 1] = rowStart[i] + rowCounts[i]
    val rowCursor = rowStart.copyOf()
    val rowCols = IntArray(totalEntries)
    val rowVals = DoubleArray(totalEntries)
    for (j in 0 until model.n) {
        if (cancellation.stoppedAfter()) return null
        model.forEachInColumnD(j) { row, coeff ->
            if (coeff != 0.0) {
                val slot = rowCursor[row]++
                rowCols[slot] = j
                rowVals[slot] = coeff
            }
        }
    }
    return InwardRowTable(rowStart, rowCols, rowVals, activity, magnitude, minAbsCoeff, maxAbsCoeff)
}

@Suppress("LongParameterList")
private fun emitInwardRows(
    model: LpModel,
    rows: InwardRowTable,
    tightTol: Double,
    feasibilityTolerance: Double,
    toleranceStep: Boolean,
    builder: LpBuilder,
    cancellation: ExecutionControl,
): Boolean? {
    var tightened = false
    for (i in 0 until model.m) {
        val start = rows.rowStart[i]
        val end = rows.rowStart[i + 1]
        if (cancellation.stoppedAfter(1L + (end - start))) return null
        if (start == end) continue
        val sc = model.n + i
        val hasLo = model.hasFiniteLower(sc)
        val hasHi = model.hasFiniteUpper(sc)
        if (!hasLo && !hasHi) continue
        val rawRhs = model.rhsD(i)
        val act = rows.activity[i]
        val mag0 = rows.magnitude[i]
        if (!rawRhs.isFinite() || !act.isFinite() || !mag0.isFinite()) return null
        val rowTightened = addInwardRow(
            model, sc, hasLo, hasHi, rawRhs, act, mag0, rows.minAbsCoeff[i], rows.maxAbsCoeff[i],
            rows.rowCols.copyOfRange(start, end), rows.rowVals.copyOfRange(start, end),
            tightTol, feasibilityTolerance, toleranceStep, builder,
        ) ?: return null
        if (rowTightened) tightened = true
    }
    return tightened
}

@Suppress("LongParameterList")
private fun addInwardRow(
    model: LpModel,
    slackCol: Int,
    hasLo: Boolean,
    hasHi: Boolean,
    rawRhs: Double,
    activity: Double,
    magnitude: Double,
    minAbsCoeff: Double,
    maxAbsCoeff: Double,
    cols: IntArray,
    vals: DoubleArray,
    tightTol: Double,
    feasibilityTolerance: Double,
    toleranceStep: Boolean,
    builder: LpBuilder,
): Boolean? = when {
    hasLo && hasHi -> {
        val sLo = model.lowerD(slackCol)
        val sHi = model.upperD(slackCol)
        val rawUpper = rawRhs - sLo
        when {
            !sLo.isFinite() || !sHi.isFinite() || sLo > sHi || !rawUpper.isFinite() -> null
            sLo == sHi -> {
                builder.addRealRow(cols, vals, Relation.EQ, rawUpper)
                false
            }
            else -> {
                val rawLower = rawRhs - sHi
                if (!rawLower.isFinite() || rawLower > rawUpper) null
                else addInwardRangeRow(
                    cols, vals, rawLower, rawUpper, activity, magnitude, minAbsCoeff, maxAbsCoeff,
                    tightTol, feasibilityTolerance, toleranceStep, builder,
                )
            }
        }
    }
    hasLo -> {
        val sLo = model.lowerD(slackCol)
        val rawUpper = rawRhs - sLo
        if (!sLo.isFinite() || !rawUpper.isFinite()) null
        else {
            val mag = maxOf(magnitude, abs(rawUpper))
            val scale = inwardRowScale(minAbsCoeff, maxAbsCoeff, mag)
            var upper = rawUpper
            var tightened = false
            if (rawUpper - activity <= leafInwardActiveTolerance(tightTol, mag, scale)) {
                val margin = leafInwardRowMargin(tightTol, feasibilityTolerance, mag, cols.size, toleranceStep, scale)
                val next = rawUpper - margin
                if (margin > 0.0 && next.isFinite() && next < rawUpper) {
                    upper = next
                    tightened = true
                }
            }
            builder.addRealRow(cols, vals, Relation.LE, upper)
            tightened
        }
    }
    else -> {
        val sHi = model.upperD(slackCol)
        val rawLower = rawRhs - sHi
        if (!sHi.isFinite() || !rawLower.isFinite()) null
        else {
            val mag = maxOf(magnitude, abs(rawLower))
            val scale = inwardRowScale(minAbsCoeff, maxAbsCoeff, mag)
            var lower = rawLower
            var tightened = false
            if (activity - rawLower <= leafInwardActiveTolerance(tightTol, mag, scale)) {
                val margin = leafInwardRowMargin(tightTol, feasibilityTolerance, mag, cols.size, toleranceStep, scale)
                val next = rawLower + margin
                if (margin > 0.0 && next.isFinite() && next > rawLower) {
                    lower = next
                    tightened = true
                }
            }
            builder.addRealRow(cols, vals, Relation.GE, lower)
            tightened
        }
    }
}

@Suppress("LongParameterList")
private fun addInwardRangeRow(
    cols: IntArray,
    vals: DoubleArray,
    rawLower: Double,
    rawUpper: Double,
    activity: Double,
    magnitude: Double,
    minAbsCoeff: Double,
    maxAbsCoeff: Double,
    tightTol: Double,
    feasibilityTolerance: Double,
    toleranceStep: Boolean,
    builder: LpBuilder,
): Boolean {
    val span = rawUpper - rawLower
    val mag = maxOf(magnitude, abs(rawLower), abs(rawUpper))
    val scale = inwardRowScale(minAbsCoeff, maxAbsCoeff, mag)
    val activeTol = leafInwardActiveTolerance(tightTol, mag, scale)
    val rawMargin = leafInwardRowMargin(tightTol, feasibilityTolerance, mag, cols.size, toleranceStep, scale)
    val shift = if (span.isFinite()) minOf(rawMargin, span * LEAF_INWARD_RANGE_CAP_FRACTION) else rawMargin
    var lower = rawLower
    var upper = rawUpper
    var tightened = false
    if (shift > 0.0 && activity - rawLower <= activeTol) {
        val next = rawLower + shift
        if (next.isFinite() && next > rawLower && next <= upper) {
            lower = next
            tightened = true
        }
    }
    if (shift > 0.0 && rawUpper - activity <= activeTol) {
        val next = rawUpper - shift
        if (next.isFinite() && next < rawUpper && next >= lower) {
            upper = next
            tightened = true
        }
    }
    builder.addRealRange(cols, vals, lower, upper, preserveFloatSides = false)
    return tightened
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
