package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.ModelCut
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

// What re-solving the LP under a round's cuts gave, with the caller's own form of it.
internal sealed interface RootCutStep<out R> {
    val result: R
}

internal class RootCutInfeasible<out R>(override val result: R) : RootCutStep<R>

internal class RootCutPoint<out R>(
    override val result: R,
    val objective: Double,
    val primal: DoubleArray,
    val basis: Basis?,
) : RootCutStep<R>

// The round appended cuts permanently, while re-solving was deferred to a later slice.
internal class RootCutDeferred<out R>(override val result: R) : RootCutStep<R>

// Cumulative progress carried across cooperative slices of root cut separation.
internal class RootCutProgress(
    var rounds: Int = 0,
    var work: Long = 0L,
    var totalCuts: Int = 0,
    var stalledRounds: Int = 0,
    var completed: Boolean = false,
) {
    fun observeObjective(previous: Double, next: Double, tuning: CutTuning): Boolean {
        if (next - previous <= tuning.cutTailingOffRelative * maxOf(1.0, abs(previous))) {
            stalledRounds++
            if (stalledRounds >= 2) {
                completed = true
                return true
            }
        } else {
            stalledRounds = 0
        }
        return false
    }
}

internal class RootCutRound(
    val model: LpModel,
    private val previousCuts: Int,
    previousWork: Long,
    private val workLimit: Long = CutTuning.DEFAULT.rootCutWorkLimit,
) {
    val rows = ArrayList<LpScopedRow>()
    var candidates: Int = 0
    var work: Long = previousWork
        private set

    val totalCuts: Int get() = previousCuts + rows.size
    val workSpent: Boolean get() = work >= workLimit

    fun charge(units: Long) {
        work += units
    }
}

// Bounded root cut rounds over the LP this solver holds. Each round separates the current point, first through the
// caller's `separateStructure` and then through `ModelCutSeparator`, and hands the rows to `resolve`, which appends
// them for good and re-solves. The rounds end when their number, work or cuts run out, when nothing separates, when
// the bound tails off, or when `resolve` returns null for a re-solve that is no better start than the last point.
// Returns the result of the last point, or that of an infeasible re-solve. `admit` may refuse a model cut, and
// `onModelCutWork` receives the work of model cut separation for the caller to charge.
@Suppress("LongParameterList", "CyclomaticComplexMethod", "ReturnCount")
internal fun <R> LpScopedSolver.separateRootCuts(
    initial: RootCutPoint<R>,
    maxRounds: Int,
    numericalMode: Boolean,
    feasibilityTolerance: Double,
    stop: ExecutionControl,
    nextRowId: () -> Long,
    separateStructure: (RootCutRound, RootCutPoint<R>) -> Unit = { _, _ -> },
    admit: (ModelCut) -> Boolean = { true },
    onModelCutWork: (Long) -> Unit = {},
    tuning: CutTuning = CutTuning.DEFAULT,
    workLimit: Long = tuning.rootCutWorkLimit,
    maxRootCuts: Int = tuning.maxRootCuts,
    maxRootCutsPerRound: Int = tuning.maxRootCutsPerRound,
    checkTailingOff: Boolean = true,
    progress: RootCutProgress = RootCutProgress(),
    stopBeforeRound: (RootCutPoint<R>) -> Boolean = { false },
    resolve: (RootCutRound, RootCutPoint<R>) -> RootCutStep<R>?,
): R {
    val rootWorkLimit = workLimit.coerceAtLeast(0L)
    val roundWorkLimit = perRoundCutWorkLimit(rootWorkLimit, minOf(maxRounds, tuning.rootCutRoundWorkDivisor))
    val maxTotalCuts = maxRootCuts.coerceAtLeast(0)
    val maxPerRound = minOf(maxRootCutsPerRound.coerceAtLeast(0), maxTotalCuts)
    if (progress.completed || maxRounds <= 0 || maxPerRound <= 0) {
        progress.completed = true
        return initial.result
    }
    var current = initial
    while (progress.rounds < maxRounds) {
        val roundCap = minOf(maxPerRound, maxTotalCuts - progress.totalCuts)
        if (progress.work >= rootWorkLimit || roundCap <= 0) {
            progress.completed = true
            return current.result
        }
        if (stop()) return current.result
        if (stopBeforeRound(current)) {
            progress.completed = true
            return current.result
        }
        val workingModel = state.ownerWorkingModel()
        if (workingModel == null) {
            progress.completed = true
            return current.result
        }
        val round = RootCutRound(workingModel, progress.totalCuts, progress.work, rootWorkLimit)
        separateStructure(round, current)
        if (round.rows.size > roundCap) round.rows.subList(roundCap, round.rows.size).clear()
        val remainingRoundCuts = roundCap - round.rows.size
        if (!stop() && !round.workSpent && remainingRoundCuts > 0) {
            val cuts = ModelCutSeparator.separate(
                exactModel = state.model,
                lpModel = round.model,
                basis = current.basis,
                primal = current.primal,
                numericalMode = numericalMode,
                globalBoundsOnly = true,
                maxCuts = remainingRoundCuts.coerceAtLeast(4),
                workLimit = (rootWorkLimit - round.work).coerceAtMost(roundWorkLimit),
                stop = stop,
                onWork = { units ->
                    round.charge(units)
                    onModelCutWork(units)
                },
                feasibilityTolerance = feasibilityTolerance,
                tuning = tuning,
                live = current.basis?.let(::liveTableauRowSource),
            )
            round.candidates += cuts.size
            for (cut in cuts) {
                if (round.rows.size >= roundCap) break
                if (!admit(cut)) continue
                round.rows.add(cut.toScopedRow(nextRowId()))
            }
        }
        progress.work = round.work
        if (round.rows.isEmpty()) {
            if (!stop() || progress.work >= rootWorkLimit) progress.completed = true
            return current.result
        }
        when (val step = resolve(round, current)) {
            null -> {
                if (!stop() && !floatPaused) progress.completed = true
                return current.result
            }
            is RootCutInfeasible -> {
                progress.rounds++
                progress.totalCuts = round.totalCuts
                progress.completed = true
                return step.result
            }
            is RootCutDeferred -> {
                progress.rounds++
                progress.totalCuts = round.totalCuts
                return step.result
            }
            is RootCutPoint -> {
                progress.rounds++
                progress.totalCuts = round.totalCuts
                val previous = current.objective
                current = step
                if (checkTailingOff && progress.observeObjective(previous, step.objective, tuning)) {
                    return current.result
                }
            }
        }
    }
    progress.completed = true
    return current.result
}
