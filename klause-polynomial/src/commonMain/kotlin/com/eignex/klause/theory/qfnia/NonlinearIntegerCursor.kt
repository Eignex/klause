package com.eignex.klause.theory.qfnia

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.forEachDistinctNode
import com.eignex.klause.theory.qfnra.MAX_SHARED_SUBRESULTANT_ENTRIES
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.theory.qfnra.PreparedPolynomialRoot
import com.eignex.klause.theory.qfnra.ProjectionSubresultantCache
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

// Per-worker reusable normalization, subresultant cache, and source integer hints shared across moves.
@InternalKlauseApi
class NonlinearIntegerSharedState(
    val subresultantCache: ProjectionSubresultantCache = ProjectionSubresultantCache(MAX_SHARED_SUBRESULTANT_ENTRIES),
) : AutoCloseable {
    var preparedRoot: PreparedPolynomialRoot? = null
    var sourceHints: List<BigInt>? = null

    override fun close() {
        subresultantCache.clear()
        preparedRoot = null
        sourceHints = null
    }
}

@Suppress("LongParameterList")
@InternalKlauseApi
class NonlinearIntegerCursor(
    private val problem: NonlinearIntegerProblem,
    private val params: NonlinearIntegerParams,
    private var condition: PolynomialCondition,
    private val coordinates: List<Int> = problem.integerCoordinates,
    private val relaxWithoutCandidates: Boolean = false,
    private val sharedState: NonlinearIntegerSharedState? = null,
) : AutoCloseable {
    private class CoordinateStream(
        val lower: BigInt?,
        val upper: BigInt?,
        val anchor: BigInt,
        val values: MutableList<BigInt>,
        val seen: HashSet<BigInt>,
    ) {
        var radius: BigInt = BIG_ZERO
        var exhausted: Boolean = false
    }

    private var closed = false
    private var terminal: QfNraResult? = null
    private var activeSlice: ExecutionControl = ExecutionControl.Never
    private val sliceControl = ExecutionControl { activeSlice() }
    private val budget = ArithmeticBudget(params.arithmetic.cancellation, params.arithmetic.maximumWork)
    private val arithmetic = PolynomialArithmetic(budget, params.arithmetic.polynomialLimits).also {
        budget.execution = it.execution
    }
    private val invocation = PolynomialTheoryService(problem.formula, problem.boolCount, problem.numericCount)
        .invocation(
            params.arithmetic.copy(cancellation = budget, maximumWork = null),
            sharedSubresultantCache = sharedState?.subresultantCache,
            preparedRoot = sharedState?.preparedRoot,
            onPreparedRoot = sharedState?.let { state -> { root -> state.preparedRoot = root } },
        )
    private var candidates = 0L
    private var representationDecline: QfNraResult.Unknown? = null
    private val cursor = WorkCursor<QfNraResult> {
        try {
            execute()
        } catch (_: PolynomialInterrupted) {
            unknown()
        } catch (stop: PolynomialResourceLimit) {
            QfNraResult.Unknown(QfNraReason.ResourceLimit, polynomialStats(), stop.resource)
        }
    }

    val stats: NonlinearIntegerStats get() = NonlinearIntegerStats(
        candidates, invocation.queries, polynomialStats(),
    )
    val isDone: Boolean get() = terminal != null

    fun runSlice(
        cancellation: ExecutionControl = ExecutionControl.Never,
        maximumCandidates: Long = Long.MAX_VALUE,
    ): NonlinearIntegerExecution? {
        require(maximumCandidates >= 0)
        check(!closed) { "nonlinear integer cursor is closed" }
        terminal?.let { return NonlinearIntegerExecution(withStats(it), stats) }
        if (cancellation() || maximumCandidates == 0L) return null
        activeSlice = cancellation
        val limit = if (maximumCandidates == Long.MAX_VALUE) 0L else maximumCandidates
        return try {
            when (val step = cursor.advance(limit) { activeSlice() }) {
                WorkStep.Paused -> null
                is WorkStep.Completed -> {
                    terminal = step.value
                    NonlinearIntegerExecution(withStats(step.value), stats)
                }
            }
        } finally {
            activeSlice = ExecutionControl.Never
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private suspend fun WorkCursor<QfNraResult>.execute(): QfNraResult {
        arithmetic.step()
        if (params.maximumCandidates == 0L && !relaxWithoutCandidates) return unknown()
        condition = problem.integerBounds(condition, arithmetic)
        checkpoint(candidates)

        val deductionWork = params.arithmetic.maximumWork?.let { (it - budget.spent).coerceAtLeast(0L) / 4 }
        val bounds = arithmetic.execution.handoff {
            invocation.bounds(
                condition,
                coordinates.toSet(),
                cancellation = sliceControl,
                workAllowance = deductionWork,
            )
        }
        if (bounds.stopped) {
            if (budget()) return unknown()
            pauseAt(candidates)
        } else {
            if (bounds.infeasible) return QfNraResult.Unsatisfiable(polynomialStats())
            condition = condition.tightenedToIntegers(coordinates, bounds.lower, bounds.upper, arithmetic::step)
            if (condition.lower.any { (id, value) -> condition.upper[id]?.let { it < value } == true }) {
                return QfNraResult.Unsatisfiable(polynomialStats())
            }
            checkpoint(candidates)
        }

        for (id in coordinates) {
            val lower = condition.lower[id]?.ceilInteger()
            val upper = condition.upper[id]?.floorInteger()
            if (lower != null && upper != null && lower > upper) {
                return QfNraResult.Unsatisfiable(polynomialStats())
            }
        }
        var current = List(coordinates.size) { index -> bounded(index, BIG_ZERO) }
        var untried = coordinates.fold(BIG_ONE as BigInt?) { size, id ->
            val lower = condition.lower[id]?.ceilInteger()
            val upper = condition.upper[id]?.floorInteger()
            if (size == null || lower == null || upper == null) null else size * (upper - lower + BIG_ONE)
        }
        val baseHints = sharedState?.sourceHints ?: sourceIntegerHints(problem.formula, arithmetic).also {
            sharedState?.sourceHints = it
        }
        val hints = (baseHints +
            condition.lower.values.map { it.ceilInteger() } +
            condition.upper.values.map { it.floorInteger() }).distinct()
        checkpoint(candidates)

        when (val relaxed = awaitQuery()) {
            is QfNraResult.Unsatisfiable -> return relaxed
            is QfNraResult.Unknown -> {
                if (relaxed.reason != QfNraReason.ResourceLimit || budget()) return relaxed
                representationDecline = relaxed
            }
            is QfNraResult.Satisfiable -> {
                current = coordinates.mapIndexed { index, id ->
                    bounded(index, integerNear(relaxed.assignment.realValue(id), arithmetic))
                }
                if (integral(relaxed.assignment) && checked(relaxed.assignment)) return relaxed
            }
        }

        val visited = HashSet<List<BigInt>>()
        val enumerator = TupleEnumerator(current, hints, visited)
        while (candidates < params.maximumCandidates) {
            checkpoint(candidates)
            arithmetic.step()
            val candidate = enumerator.next()
                ?: return representationDecline ?: QfNraResult.Unsatisfiable(polynomialStats())
            when (val checked = checkCandidate(candidate, visited)) {
                is QfNraResult.Satisfiable, is QfNraResult.Unknown -> return checked
                is QfNraResult.Unsatisfiable -> {
                    untried = untried?.minus(BIG_ONE)
                    if (untried == BIG_ZERO) return representationDecline ?: checked
                }
            }
        }
        return unknown()
    }

    override fun close() {
        if (closed) return
        closed = true
        try {
            cursor.close()
        } finally {
            invocation.close()
        }
    }

    private suspend fun WorkCursor<QfNraResult>.checkCandidate(
        candidate: List<BigInt>,
        visited: HashSet<List<BigInt>>,
    ): QfNraResult {
        arithmetic.step()
        val fixed = coordinates.indices.associate { coordinates[it] to BigFraction.ofInteger(candidate[it]) }
        val result = awaitQuery(fixed)
        candidates++
        visited.add(candidate)
        return when (result) {
            is QfNraResult.Satisfiable -> {
                check(integral(result.assignment)) { "conditioned nonlinear integer witness is fractional" }
                if (checked(result.assignment)) result else error("nonlinear source witness check failed")
            }
            is QfNraResult.Unknown -> if (result.reason == QfNraReason.ResourceLimit && !budget()) {
                representationDecline = result
                QfNraResult.Unsatisfiable(polynomialStats())
            } else result
            is QfNraResult.Unsatisfiable -> result
        }
    }

    private suspend fun WorkCursor<QfNraResult>.awaitQuery(fixed: Map<Int, BigFraction> = emptyMap()): QfNraResult {
        val queryCondition = if (fixed.isEmpty()) condition else condition.tightened(fixed, fixed, arithmetic::step)
        // Keep slice pauses out of the query's own stop token so yield(null) pauses preserve its continuation.
        val query = arithmetic.execution.handoff { invocation.prepareCheck(queryCondition) }
        while (true) {
            val step = arithmetic.execution.handoff { query.next() }
            if (step != null) return step
            if (activeSlice() && !budget()) pauseAt(candidates)
        }
    }

    private fun bounded(index: Int, value: BigInt): BigInt {
        val id = coordinates[index]
        val lower = condition.lower[id]?.ceilInteger()
        val upper = condition.upper[id]?.floorInteger()
        return when {
            lower != null && value < lower -> lower
            upper != null && value > upper -> upper
            else -> value
        }
    }

    private inner class TupleEnumerator(
        private val anchor: List<BigInt>,
        private val hints: List<BigInt>,
        private val visited: HashSet<List<BigInt>>,
    ) {
        private val position = IntArray(coordinates.size)
        private val previousSizes = IntArray(coordinates.size)
        private var streams: List<CoordinateStream> = emptyList()
        private var atEnd = false
        private var exhausted = false

        fun next(): List<BigInt>? {
            if (exhausted) return null
            if (coordinates.isEmpty()) {
                exhausted = true
                return emptyList()
            }
            if (streams.isEmpty()) initialize()
            while (true) {
                arithmetic.step()
                if (atEnd && !expand()) return null
                val candidate = List(coordinates.size) { i -> streams[i].values[position[i]] }
                advance()
                if (candidate !in visited) return candidate
            }
        }

        private fun initialize() {
            val seedBase = listOf(BIG_ZERO, BIG_ONE, -BIG_ONE) + hints
            streams = coordinates.indices.map { index ->
                val id = coordinates[index]
                val lower = condition.lower[id]?.ceilInteger()
                val upper = condition.upper[id]?.floorInteger()
                val center = bounded(index, anchor[index])
                val values = ArrayList<BigInt>()
                val seen = HashSet<BigInt>()
                fun admit(v: BigInt) {
                    if ((lower == null || v >= lower) && (upper == null || v <= upper) && seen.add(v)) {
                        values.add(v)
                    }
                }
                admit(center)
                for (v in seedBase) admit(v)
                lower?.let(::admit)
                upper?.let(::admit)
                CoordinateStream(lower, upper, center, values, seen)
            }
        }

        private fun expandCoordinate(index: Int): Boolean {
            val stream = streams[index]
            var added = false
            while (!stream.exhausted && !added) {
                arithmetic.step()
                stream.radius += BIG_ONE
                val high = stream.anchor + stream.radius
                val low = stream.anchor - stream.radius
                val highIn = stream.upper == null || high <= stream.upper
                val lowIn = stream.lower == null || low >= stream.lower
                if (!highIn && !lowIn) {
                    stream.exhausted = true
                } else {
                    if (highIn && stream.seen.add(high)) {
                        stream.values.add(high)
                        added = true
                    }
                    if (lowIn && stream.seen.add(low)) {
                        stream.values.add(low)
                        added = true
                    }
                }
            }
            return added
        }

        private fun expand(): Boolean {
            for (i in streams.indices) previousSizes[i] = streams[i].values.size
            var expanded = false
            for (i in streams.indices) {
                if (expandCoordinate(i)) expanded = true
            }
            if (!expanded) {
                exhausted = true
                return false
            }
            position.fill(0)
            atEnd = false
            skipInnerBox()
            return true
        }

        private fun advance() {
            var index = position.lastIndex
            while (index >= 0) {
                position[index]++
                if (position[index] < streams[index].values.size) break
                position[index] = 0
                index--
            }
            if (index < 0) atEnd = true else skipInnerBox()
        }

        private fun skipInnerBox() {
            if (position.indices.any { position[it] >= previousSizes[it] }) return
            var jumped = false
            for (i in position.lastIndex downTo 0) {
                if (previousSizes[i] < streams[i].values.size) {
                    position[i] = previousSizes[i]
                    for (j in i + 1 until position.size) position[j] = 0
                    jumped = true
                    break
                }
            }
            if (!jumped) atEnd = true
        }
    }

    private fun integral(assignment: QfNraAssignment): Boolean = coordinates.all {
        arithmetic.step()
        assignment.realValue(it).rational?.isInteger == true
    }

    private fun checked(assignment: QfNraAssignment): Boolean =
        checkNonlinearSource(problem.formula, assignment, arithmetic)

    private fun unknown(): QfNraResult.Unknown =
        representationDecline?.takeIf { !budget() }?.copy(stats = polynomialStats()) ?: QfNraResult.Unknown(
            if (budget.limitReached || !params.arithmetic.cancellation())
                QfNraReason.WorkLimit
            else
                QfNraReason.Interrupted,
            polynomialStats(),
        )

    private fun polynomialStats(): QfNraStats = invocation.stats.copy(workSpent = budget.spent)

    private fun withStats(result: QfNraResult): QfNraResult = when (result) {
        is QfNraResult.Satisfiable -> result.copy(stats = polynomialStats())
        is QfNraResult.Unsatisfiable -> result.copy(stats = polynomialStats())
        is QfNraResult.Unknown -> result.copy(
            stats = polynomialStats(),
            reason = if (budget.limitReached) QfNraReason.WorkLimit else result.reason,
        )
    }
}

private fun integerNear(value: AlgebraicReal, arithmetic: PolynomialArithmetic): BigInt =
    AlgebraicArithmetic(arithmetic).ceilInteger(value)

internal fun sourceIntegerHints(formula: PolynomialRealFormula, arithmetic: PolynomialArithmetic): List<BigInt> =
    arithmetic.execution.operation {
        val hints = linkedSetOf<BigInt>()
        formula.forEachDistinctNode(arithmetic::step) { node ->
            if (node is PolynomialExpression.Constant) {
                val value = node.fraction().ceilInteger()
                hints.add(value)
                hints.add(value - BIG_ONE)
                hints.add(value + BIG_ONE)
                hints.add(-value)
            }
        }
        hints.toList()
    }
