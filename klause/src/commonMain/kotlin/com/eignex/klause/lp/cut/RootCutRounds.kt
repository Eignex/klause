package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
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

// Only a successful append consumes a round. A paused solve resumes under the same rows.
@Suppress("LongParameterList", "CyclomaticComplexMethod", "ReturnCount")
internal fun <R> LpScopedSolver.separateRootCuts(
    initial: RootCutPoint<R>,
    numericalMode: Boolean,
    feasibilityTolerance: Double,
    stop: ExecutionControl,
    nextRowId: () -> Long,
    onModelCutWork: (Long) -> Unit,
    tuning: CutTuning,
    workLimit: Long = tuning.rootCutWorkLimit,
    progress: RootCutProgress = RootCutProgress(),
    resolve: (List<LpScopedRow>, RootCutPoint<R>) -> RootCutStep<R>?,
): R {
    val maxRounds = tuning.defaultRootCutRounds
    val rootWorkLimit = workLimit.coerceAtLeast(0L)
    val roundWorkLimit = perRoundCutWorkLimit(rootWorkLimit, maxRounds)
    val maxRootCuts = tuning.maxRootCuts
    val maxPerRound = minOf(tuning.maxRootCutsPerRound, maxRootCuts)
    if (progress.completed || maxRounds <= 0 || maxPerRound <= 0) {
        progress.completed = true
        return initial.result
    }
    var current = initial
    while (progress.rounds < maxRounds) {
        val roundCap = minOf(maxPerRound, maxRootCuts - progress.totalCuts)
        if (progress.work >= rootWorkLimit || roundCap <= 0) {
            progress.completed = true
            return current.result
        }
        if (stop()) return current.result
        val workingModel = state.ownerWorkingModel()
        if (workingModel == null) {
            progress.completed = true
            return current.result
        }
        val rows = ArrayList<LpScopedRow>()
        var work = progress.work
        if (!stop()) {
            val cuts = ModelCutSeparator.separate(
                exactModel = state.model,
                lpModel = workingModel,
                basis = current.basis,
                primal = current.primal,
                numericalMode = numericalMode,
                globalBoundsOnly = true,
                maxCuts = roundCap.coerceAtLeast(4),
                workLimit = (rootWorkLimit - work).coerceAtMost(roundWorkLimit),
                stop = stop,
                onWork = { units ->
                    work += units
                    onModelCutWork(units)
                },
                feasibilityTolerance = feasibilityTolerance,
                tuning = tuning,
                live = current.basis?.let(::liveTableauRowSource),
            )
            for (cut in cuts) {
                if (rows.size >= roundCap) break
                rows.add(cut.toScopedRow(nextRowId()))
            }
        }
        progress.work = work
        if (rows.isEmpty()) {
            if (!stop() || progress.work >= rootWorkLimit) progress.completed = true
            return current.result
        }
        val step = resolve(rows, current)
        if (step == null) {
            if (!stop() && !floatPaused) progress.completed = true
            return current.result
        }
        progress.rounds++
        progress.totalCuts += rows.size
        when (step) {
            is RootCutInfeasible -> {
                progress.completed = true
                return step.result
            }
            is RootCutDeferred -> return step.result
            is RootCutPoint -> {
                if (progress.observeObjective(current.objective, step.objective, tuning)) return step.result
                current = step
            }
        }
    }
    progress.completed = true
    return current.result
}
