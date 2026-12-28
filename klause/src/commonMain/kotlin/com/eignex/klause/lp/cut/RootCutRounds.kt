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
@Suppress("LongParameterList", "CyclomaticComplexMethod")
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
    checkTailingOff: Boolean = true,
    resolve: (RootCutRound, RootCutPoint<R>) -> RootCutStep<R>?,
): R {
    val rootWorkLimit = workLimit.coerceAtLeast(0L)
    val roundWorkLimit = perRoundCutWorkLimit(rootWorkLimit, maxRounds)
    val maxRootCuts = tuning.maxRootCuts
    val maxPerRound = minOf(tuning.maxRootCutsPerRound, maxRootCuts)
    if (maxPerRound <= 0) return initial.result
    var current = initial
    var work = 0L
    var totalCuts = 0
    var stalledRounds = 0
    for (index in 0 until maxRounds) {
        val roundCap = minOf(maxPerRound, maxRootCuts - totalCuts)
        if (stop() || work >= rootWorkLimit || roundCap <= 0) break
        val round = RootCutRound(state.ownerWorkingModel() ?: break, totalCuts, work, rootWorkLimit)
        separateStructure(round, current)
        if (round.rows.size > roundCap) round.rows.subList(roundCap, round.rows.size).clear()
        val remainingRoundCuts = roundCap - round.rows.size
        if (!round.workSpent && remainingRoundCuts > 0) {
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
        if (round.rows.isEmpty()) break
        val next = when (val step = resolve(round, current) ?: break) {
            is RootCutInfeasible -> return step.result
            is RootCutPoint -> step
        }
        work = round.work
        totalCuts = round.totalCuts
        val previous = current.objective
        current = next
        if (checkTailingOff) {
            if (next.objective - previous <= tuning.cutTailingOffRelative * maxOf(1.0, abs(previous))) {
                stalledRounds++
                if (stalledRounds >= 2) break
            } else {
                stalledRounds = 0
            }
        }
    }
    return current.result
}
