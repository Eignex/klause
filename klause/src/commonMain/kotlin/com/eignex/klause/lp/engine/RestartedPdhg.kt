package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import kotlin.math.abs

internal enum class PdhgStop { ADVANCED, WORK, CANCELLED, NUMERICAL }

internal data class PdhgOpening(val producer: RestartedPdhg?, val stop: PdhgStop, val work: Long)
internal data class PdhgProgress(val stop: PdhgStop, val work: Long, val iterations: Int, val restarts: Int)

// Numerical multiplier producer for a single immutable LP. Only the unscaled source checker can accept a bound.
internal class RestartedPdhg private constructor(private val model: LpModel) {
    private val view = FloatEvidenceModel(model)
    private val columnLower = DoubleArray(model.n)
    private val columnUpper = DoubleArray(model.n)
    private val reducedObjective = DoubleArray(model.n)
    private val primalStep = DoubleArray(model.n)
    private val rhs = DoubleArray(model.m)
    private val rowCost = DoubleArray(model.m)
    private val dualStep = DoubleArray(model.m)
    private val slackLowerStep = DoubleArray(model.m)
    private val slackUpperStep = DoubleArray(model.m)
    private var current = Iterate(model.n, model.m)
    private var next = Iterate(model.n, model.m)
    private var average = Iterate(model.n, model.m)
    private var nextAverage = Iterate(model.n, model.m)
    private val entries = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n].toLong()
    private val stepWork = 1L + 2L * entries + 2L * model.n + 3L * model.m
    private val averageWork = model.n.toLong() + 2L * model.m
    private var epochLength = 0L
    private var iterations = 0L
    private var restarts = 0L
    private var epochMerit = Double.POSITIVE_INFINITY
    private var bestMerit = Double.POSITIVE_INFINITY
    private var pendingRestart: Double? = null

    private fun prepare(budget: PdhgBudget, warm: FloatLpResult?) {
        budget.start(entries + 2L * model.n + 3L * model.m)
        var rhsMagnitude = 0.0
        for (row in 0 until model.m) {
            budget.poll()
            val slack = model.slackCol(row)
            rhs[row] = checked(model.rhsD(row))
            rowCost[row] = checked(model.costD(slack))
            val lower = view.lower(slack)
            val upper = view.upper(slack)
            checkInterval(lower, upper)
            val side = 0.0.coerceIn(lower, upper)
            rhsMagnitude = maxOf(rhsMagnitude, abs(checked(rhs[row] - side)))
        }
        var objectiveMagnitude = 0.0
        for (column in 0 until model.n) {
            budget.poll()
            val lower = view.lower(column)
            val upper = view.upper(column)
            checkInterval(lower, upper)
            columnLower[column] = lower
            columnUpper[column] = upper
            val initial = if (warm == null) 0.0 else checked(warm.primal[column] - model.loShiftD(column))
            current.primal[column] = checked(initial.coerceIn(lower, upper))
            var cost = model.costD(column)
            model.forEachInColumnD(column) { row, coefficient ->
                budget.poll()
                cost -= coefficient * rowCost[row]
                primalStep[column] += abs(coefficient)
                dualStep[row] += abs(coefficient)
                current.activity[row] += coefficient * current.primal[column]
            }
            reducedObjective[column] = checked(cost)
            objectiveMagnitude = maxOf(objectiveMagnitude, abs(cost))
        }
        val weight = if (rhsMagnitude > 0.0 && objectiveMagnitude > 0.0) {
            (objectiveMagnitude / rhsMagnitude).coerceIn(1e-8, 1e8)
        } else 1.0
        for (column in primalStep.indices) {
            budget.poll()
            primalStep[column] = diagonalStep(primalStep[column], STEP_MARGIN / weight)
        }
        for (row in dualStep.indices) {
            budget.poll()
            checked(current.activity[row])
            val slack = model.slackCol(row)
            val lower = view.lower(slack)
            val upper = view.upper(slack)
            val sigma = diagonalStep(dualStep[row], STEP_MARGIN * weight)
            dualStep[row] = sigma
            slackLowerStep[row] = scaledSide(lower, sigma)
            slackUpperStep[row] = scaledSide(upper, sigma)
            val initial = checked((warm?.duals?.get(row) ?: rowCost[row]) - rowCost[row])
            current.dual[row] = projectMultiplier(initial, lower, upper)
        }
    }

    fun advance(cancellation: ExecutionControl, workLimit: Long, iterationLimit: Int): PdhgProgress {
        require(workLimit >= 0L && iterationLimit > 0)
        val budget = PdhgBudget(cancellation, workLimit)
        val firstIteration = iterations
        val firstRestart = restarts
        val stop = budget.run {
            completeRestart(budget)
            repeat(iterationLimit) {
                budget.requireWork(stepWork + averageWork)
                val merit = takeStep(current, next, budget)
                updateAverage(budget)
                budget.check()
                current = next.also { next = current }
                average = nextAverage.also { nextAverage = average }
                iterations++
                epochLength++
                considerRestart(merit)
                completeRestart(budget)
            }
        }
        return PdhgProgress(stop, budget.work, (iterations - firstIteration).toInt(), (restarts - firstRestart).toInt())
    }

    // The snapshot belongs to its caller. An interrupted copy never leaves the producer.
    fun multipliers(cancellation: ExecutionControl, averaged: Boolean = false): DoubleArray? {
        if (cancellation()) return null
        val from = if (averaged && epochLength > 1L) average else current
        val dual = DoubleArray(model.m)
        val stride = PollStride()
        for (row in dual.indices) {
            if (stride.due() && cancellation()) return null
            val value = from.dual[row] + rowCost[row]
            if (!value.isFinite()) return null
            dual[row] = value
        }
        return dual.takeUnless { cancellation() }
    }

    // For positive diagonal steps, |A| row and column sums give ||sqrt(S) A sqrt(T)|| <= STEP_MARGIN.
    // Rebuilding A x from each actual iterate avoids cumulative residual drift.
    private fun takeStep(from: Iterate, to: Iterate, budget: PdhgBudget): Double {
        budget.start(stepWork)
        for (row in 0 until model.m) {
            budget.poll()
            to.activity[row] = 0.0
        }
        var primalChange = 0.0
        for (column in 0 until model.n) {
            budget.poll()
            var residual = reducedObjective[column]
            model.forEachInColumnD(column) { row, coefficient ->
                budget.poll()
                residual -= coefficient * from.dual[row]
            }
            val old = from.primal[column]
            val proposed = checked(old - primalStep[column] * checked(residual))
            val value = proposed.coerceIn(columnLower[column], columnUpper[column])
            to.primal[column] = value
            primalChange = maxOf(primalChange, relativeChange(value, old))
            model.forEachInColumnD(column) { row, coefficient ->
                budget.poll()
                to.activity[row] += coefficient * value
            }
        }
        var dualChange = 0.0
        for (row in 0 until model.m) {
            budget.poll()
            val activity = checked(to.activity[row])
            val violation = checked((rhs[row] - activity) + (from.activity[row] - activity))
            val old = from.dual[row]
            val trial = checked(old + dualStep[row] * violation)
            // Eliminating the logical variable gives the proximal map of its interval's support function.
            val value = checked(trial - trial.coerceIn(slackLowerStep[row], slackUpperStep[row]))
            to.dual[row] = value
            dualChange = maxOf(dualChange, relativeChange(value, old))
        }
        return maxOf(primalChange, dualChange)
    }

    private fun updateAverage(budget: PdhgBudget) {
        budget.start(averageWork)
        val incoming = 1.0 / (epochLength + 1.0)
        if (epochLength == 0L) copyOrBlend(next, next, nextAverage, 0.0, budget)
        else copyOrBlend(average, next, nextAverage, incoming, budget)
    }

    private fun copyOrBlend(from: Iterate, to: Iterate, output: Iterate, share: Double, budget: PdhgBudget) {
        for (column in to.primal.indices) {
            budget.poll()
            output.primal[column] = blend(from.primal[column], to.primal[column], share)
        }
        for (row in to.dual.indices) {
            budget.poll()
            output.dual[row] = blend(from.dual[row], to.dual[row], share)
            output.activity[row] = blend(from.activity[row], to.activity[row], share)
        }
    }

    // Restart when the movement has contracted, when it stalls after contraction, or when the epoch dominates
    // the solve. Compare a fresh step from the average before choosing which iterate to retain.
    private fun considerRestart(merit: Double) {
        if (epochLength == 1L) epochMerit = merit
        bestMerit = minOf(bestMerit, merit)
        if (epochLength < RESTART_CHECK || epochLength % RESTART_CHECK != 0L) return
        val improved = merit < 0.2 * epochMerit
        val stalled = bestMerit < 0.8 * epochMerit && merit > 1.25 * bestMerit
        val longEpoch = epochLength >= iterations / 3L && epochLength >= 2 * RESTART_CHECK
        if (improved || stalled || longEpoch) pendingRestart = merit
    }

    private fun completeRestart(budget: PdhgBudget) {
        val merit = pendingRestart ?: return
        val refreshWork = entries + model.n + 2L * model.m
        budget.requireWork(stepWork + refreshWork)
        val useAverage = takeStep(average, next, budget) < merit
        if (useAverage) {
            budget.start(refreshWork)
            // The average activity is used for selection only. A restart restores A x directly.
            for (row in 0 until model.m) {
                budget.poll()
                nextAverage.activity[row] = 0.0
            }
            for (column in 0 until model.n) {
                budget.poll()
                model.forEachInColumnD(column) { row, coefficient ->
                    budget.poll()
                    nextAverage.activity[row] += coefficient * average.primal[column]
                }
            }
            for (row in 0 until model.m) {
                budget.poll()
                checked(nextAverage.activity[row])
            }
        }
        budget.check()
        if (useAverage) {
            average.activity = nextAverage.activity.also { nextAverage.activity = average.activity }
            current = average.also { average = current }
        }
        pendingRestart = null
        epochLength = 0L
        restarts++
        bestMerit = Double.POSITIVE_INFINITY
    }

    private class Iterate(n: Int, m: Int) {
        val primal = DoubleArray(n)
        val dual = DoubleArray(m)
        var activity = DoubleArray(m)
    }

    companion object {
        fun open(
            model: LpModel,
            cancellation: ExecutionControl,
            workLimit: Long,
            warm: FloatLpResult? = null,
        ): PdhgOpening {
            require(workLimit >= 0L)
            require(warm == null || (warm.primal.size == model.n && warm.duals.size == model.m))
            val budget = PdhgBudget(cancellation, workLimit)
            var producer: RestartedPdhg? = null
            val stop = budget.run {
                budget.start(8L * model.n + 13L * model.m)
                val candidate = RestartedPdhg(model)
                candidate.prepare(budget, warm)
                budget.check()
                producer = candidate
            }
            return PdhgOpening(producer, stop, budget.work)
        }

        private const val RESTART_CHECK = 8
        private const val STEP_MARGIN = 0.95
    }
}

private fun projectMultiplier(value: Double, lower: Double, upper: Double): Double = when {
    !lower.isFinite() && !upper.isFinite() -> 0.0
    !lower.isFinite() -> maxOf(0.0, value)
    !upper.isFinite() -> minOf(0.0, value)
    else -> value
}

private fun diagonalStep(magnitude: Double, numerator: Double): Double {
    val scale = if (magnitude == 0.0) 1.0 else maxOf(checked(magnitude), 1e-150)
    val step = numerator / scale
    if (!(step > 0.0) || !step.isFinite()) throw PdhgInterrupted(PdhgStop.NUMERICAL)
    return step
}

private fun scaledSide(side: Double, step: Double): Double = if (side.isFinite()) checked(side * step) else side

private fun checkInterval(lower: Double, upper: Double) {
    if (!(lower <= upper) || lower == Double.POSITIVE_INFINITY || upper == Double.NEGATIVE_INFINITY) {
        throw PdhgInterrupted(PdhgStop.NUMERICAL)
    }
}

private fun relativeChange(a: Double, b: Double): Double {
    val scale = maxOf(1.0, abs(a), abs(b))
    return abs(a / scale - b / scale)
}

private fun blend(a: Double, b: Double, share: Double): Double =
    checked((1.0 - share) * a + share * b)

private fun checked(value: Double): Double {
    if (!value.isFinite()) throw PdhgInterrupted(PdhgStop.NUMERICAL)
    return value
}

private class PdhgInterrupted(val stop: PdhgStop) : RuntimeException()

private class PdhgBudget(private val cancellation: ExecutionControl, private val limit: Long) {
    private val stride = PollStride(calls = 256)
    var work = 0L
        private set

    fun requireWork(units: Long) {
        check()
        if (units > limit - work) throw PdhgInterrupted(PdhgStop.WORK)
    }

    fun start(units: Long) {
        requireWork(units)
        work += units
    }

    fun poll() {
        if (stride.due()) check()
    }

    fun check() {
        if (cancellation()) throw PdhgInterrupted(PdhgStop.CANCELLED)
    }

    inline fun run(block: () -> Unit): PdhgStop = try {
        block()
        PdhgStop.ADVANCED
    } catch (stop: PdhgInterrupted) {
        stop.stop
    }
}
