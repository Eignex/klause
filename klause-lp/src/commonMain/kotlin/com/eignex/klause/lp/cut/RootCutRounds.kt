package com.eignex.klause.lp.cut

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs

// What re-solving the LP under a round's cuts gave, with the caller's own form of it.
@InternalKlauseApi
sealed interface RootCutStep<out R> {
    val result: R
}

@InternalKlauseApi
class RootCutInfeasible<out R>(override val result: R) : RootCutStep<R>

@InternalKlauseApi
class RootCutPoint<out R>(
    override val result: R,
    val objective: Double,
    val primal: DoubleArray,
    val basis: Basis?,
) : RootCutStep<R>

// The round appended cuts permanently, while re-solving was deferred to a later slice.
@InternalKlauseApi
class RootCutDeferred<out R>(override val result: R) : RootCutStep<R>

// Cumulative progress carried across cooperative slices of root cut separation.
@InternalKlauseApi
class RootCutProgress {
    internal var rounds = 0
    internal var work = 0L
    internal var totalCuts = 0
    private var stalledRounds = 0
    var completed = false
        internal set

    internal fun stalled(previous: Double, next: Double, tuning: CutTuning): Boolean {
        stalledRounds = if (next - previous <= tuning.cutTailingOffRelative * maxOf(1.0, abs(previous))) {
            stalledRounds + 1
        } else {
            0
        }
        return stalledRounds >= 2
    }
}

// A deferred solve has already appended its rows. Count them before yielding so the next slice
// resumes with the remaining allowance, even if the new point is not available yet.
@Suppress("LongParameterList", "CyclomaticComplexMethod", "ReturnCount")
@InternalKlauseApi
fun <R> LpScopedSolver.separateRootCuts(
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
    var current = initial
    while (!progress.completed && progress.rounds < maxRounds) {
        val roundCap = minOf(tuning.maxRootCutsPerRound, tuning.maxRootCuts - progress.totalCuts)
        if (progress.work >= rootWorkLimit || roundCap <= 0) break
        if (stop()) return current.result
        val workingModel = state.ownerWorkingModel() ?: break
        val rows = ArrayList<LpScopedRow>()
        if (!stop()) {
            val cuts = ModelCutSeparator.separate(
                exactModel = state.model,
                lpModel = workingModel,
                basis = current.basis,
                primal = current.primal,
                numericalMode = numericalMode,
                globalBoundsOnly = true,
                maxCuts = roundCap.coerceAtLeast(4),
                workLimit = (rootWorkLimit - progress.work).coerceAtMost(roundWorkLimit),
                stop = stop,
                onWork = { units ->
                    progress.work += units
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
                val previous = current.objective
                current = step
                if (progress.stalled(previous, current.objective, tuning)) break
            }
        }
    }
    progress.completed = true
    return current.result
}
