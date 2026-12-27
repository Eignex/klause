package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialSelection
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
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.random.Random

// Per-worker reusable normalization, subresultant cache, and source integer hints shared across moves.
internal class NonlinearIntegerSharedState(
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
internal class NonlinearIntegerCursor(
    private val problem: NonlinearIntegerProblem,
    private val params: NonlinearIntegerParams,
    private var condition: PolynomialCondition,
    private val coordinates: List<Int> = problem.integerCoordinates,
    private val relaxWithoutCandidates: Boolean = false,
    private val sharedState: NonlinearIntegerSharedState? = null,
) : AutoCloseable {
    private enum class Stage { INTEGER_BOUNDS, ENVELOPE_BOUNDS, SEEDS, RELAXATION, SEARCH }
    private class PendingRepair(
        val strategy: NonlinearIntegerStrategy,
        val first: Int,
        val released: Set<Int>,
        val fixed: Map<Int, BigFraction>,
    )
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
    private sealed interface QueryStep {
        data object Paused : QueryStep
        class Done(val result: QfNraResult) : QueryStep
    }

    private var closed = false
    private var stage = Stage.INTEGER_BOUNDS
    private var terminal: QfNraResult? = null
    private var activeSlice: ExecutionControl = ExecutionControl.Never
    private val sliceControl = ExecutionControl { activeSlice() }
    private val work = ArithmeticBudget(params.arithmetic.cancellation, params.arithmetic.maximumWork)
    private val arithmetic = PolynomialArithmetic(work, params.arithmetic.polynomialLimits).also {
        work.execution = it.execution
    }
    private val invocation = PolynomialTheoryService(problem.formula, problem.boolCount, problem.numericCount)
        .invocation(
            params.arithmetic.copy(cancellation = work, maximumWork = null),
            sharedSubresultantCache = sharedState?.subresultantCache,
            preparedRoot = sharedState?.preparedRoot,
            onPreparedRoot = sharedState?.let { state -> { root -> state.preparedRoot = root } },
        )
    private val random = Random(params.seed)
    private var current = List(coordinates.size) { BIG_ZERO }
    private var candidates = 0L
    private var moves = 0L
    private var repairs = 0L
    private val visited = HashSet<List<BigInt>>()

    // In-range tuples left to refute, null while a coordinate is unbounded.
    private var untried: BigInt? = null
    private var hints = emptyList<BigInt>()
    private var cursor = IntArray(coordinates.size)
    private var previousSizes = IntArray(coordinates.size)
    private var cursorAtEnd = false
    private var enumExhausted = false
    private var radius = BIG_ONE
    private var coordinateStreams: List<CoordinateStream> = emptyList()
    private var representationDecline: QfNraResult.Unknown? = null
    private var pendingQuery: Iterator<QfNraResult?>? = null
    private var pendingCandidate: List<BigInt>? = null
    private var pendingRepair: PendingRepair? = null

    val stats: NonlinearIntegerStats get() = NonlinearIntegerStats(
        candidates, moves, repairs, invocation.queries, polynomialStats(),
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
        val start = candidates
        activeSlice = cancellation
        try {
            var freshSlice = true
            if (stage != Stage.SEARCH) {
                val initResult = advanceInitialize()
                if (initResult != null) {
                    terminal = initResult
                } else if (stage != Stage.SEARCH) {
                    return null
                }
                freshSlice = false
            }
            while (terminal == null && candidates < params.maximumCandidates) {
                if ((!freshSlice && activeSlice()) || candidates - start >= maximumCandidates) return null
                freshSlice = false
                arithmetic.step()
                if (pendingRepair != null) {
                    if (!advanceRepair()) return null
                    continue
                }
                if (pendingCandidate != null) {
                    when (val checked = advanceCandidate()) {
                        null -> return null
                        is QfNraResult.Satisfiable, is QfNraResult.Unknown -> terminal = checked
                        is QfNraResult.Unsatisfiable -> if (untried == BIG_ZERO) {
                            terminal = representationDecline ?: checked
                        }
                    }
                    continue
                }
                val strategy = when (params.strategy) {
                    NonlinearIntegerStrategy.MIXED -> when (candidates % 3) {
                        0L -> NonlinearIntegerStrategy.SEARCH
                        1L -> NonlinearIntegerStrategy.LOCAL_SEARCH
                        else -> NonlinearIntegerStrategy.ALNS
                    }
                    else -> params.strategy
                }
                if (strategy == NonlinearIntegerStrategy.SEARCH) {
                    val next = nextEnumeration()
                    if (next == null) {
                        terminal = representationDecline ?: QfNraResult.Unsatisfiable(polynomialStats())
                        continue
                    }
                    current = next
                    pendingCandidate = current.toList()
                } else if (candidates > 0) {
                    pendingRepair = beginRepair(strategy)
                } else {
                    pendingCandidate = current.toList()
                }
            }
            if (terminal == null) terminal = unknown()
        } catch (_: PolynomialInterrupted) {
            terminal = unknown()
        } catch (stop: PolynomialResourceLimit) {
            terminal = QfNraResult.Unknown(QfNraReason.ResourceLimit, polynomialStats(), stop.resource)
        } finally {
            activeSlice = ExecutionControl.Never
        }
        return NonlinearIntegerExecution(withStats(requireNotNull(terminal)), stats)
    }

    private fun advanceInitialize(): QfNraResult? {
        var fresh = true
        if (stage == Stage.INTEGER_BOUNDS) {
            arithmetic.step()
            if (params.maximumCandidates == 0L && !relaxWithoutCandidates) return unknown()
            condition = problem.integerBounds(condition, arithmetic)
            stage = Stage.ENVELOPE_BOUNDS
            fresh = false
        }
        if (stage == Stage.ENVELOPE_BOUNDS) {
            if (!fresh && activeSlice()) return null
            fresh = false
            val deductionWork = params.arithmetic.maximumWork?.let { (it - work.spent).coerceAtLeast(0L) / 4 }
            val bounds = arithmetic.execution.handoff {
                invocation.bounds(
                    condition,
                    coordinates.toSet(),
                    cancellation = sliceControl,
                    workAllowance = deductionWork,
                )
            }
            if (bounds.stopped) {
                if (work()) return unknown()
                stage = Stage.SEEDS
                return null
            }
            if (bounds.infeasible) return QfNraResult.Unsatisfiable(polynomialStats())
            val lower = condition.lower.toMutableMap()
            val upper = condition.upper.toMutableMap()
            for (id in coordinates) {
                arithmetic.step()
                bounds.lower[id]?.let {
                    val bound = it.ceil()
                    if (lower[id]?.let { previous -> bound > previous } != false) lower[id] = bound
                }
                bounds.upper[id]?.let {
                    val bound = it.floor()
                    if (upper[id]?.let { previous -> bound < previous } != false) upper[id] = bound
                }
            }
            condition = PolynomialCondition(condition.bools, lower, upper)
            if (condition.lower.any { (id, value) -> condition.upper[id]?.let { it < value } == true }) {
                return QfNraResult.Unsatisfiable(polynomialStats())
            }
            stage = Stage.SEEDS
        }
        if (stage == Stage.SEEDS) {
            if (!fresh && activeSlice()) return null
            fresh = false
            for (id in coordinates) {
                val lower = condition.lower[id]?.ceilInteger()
                val upper = condition.upper[id]?.floorInteger()
                if (lower != null && upper != null && lower > upper) {
                    return QfNraResult.Unsatisfiable(polynomialStats())
                }
            }
            current = current.mapIndexed(::bounded)
            untried = coordinates.fold(BIG_ONE as BigInt?) { size, id ->
                val lower = condition.lower[id]?.ceilInteger()
                val upper = condition.upper[id]?.floorInteger()
                if (size == null || lower == null || upper == null) null else size * (upper - lower + BIG_ONE)
            }
            val baseHints = sharedState?.sourceHints ?: sourceIntegerHints(problem.formula, arithmetic).also {
                sharedState?.sourceHints = it
            }
            hints = (baseHints +
                condition.lower.values.map { it.ceilInteger() } +
                condition.upper.values.map { it.floorInteger() }).distinct()
            val fixedIntegers = coordinates.all {
                condition.lower[it] != null && condition.lower[it] == condition.upper[it]
            }
            stage = if (params.strategy == NonlinearIntegerStrategy.SEARCH ||
                params.strategy == NonlinearIntegerStrategy.MIXED || fixedIntegers
            ) Stage.RELAXATION else Stage.SEARCH
        }
        if (stage == Stage.RELAXATION) {
            if (!fresh && activeSlice()) return null
            when (val step = advanceQuery()) {
                QueryStep.Paused -> return null
                is QueryStep.Done -> when (val relaxed = step.result) {
                    is QfNraResult.Unsatisfiable -> return relaxed
                    is QfNraResult.Unknown -> {
                        if (relaxed.reason != QfNraReason.ResourceLimit || work()) return relaxed
                        representationDecline = relaxed
                    }
                    is QfNraResult.Satisfiable -> {
                        current = coordinates.mapIndexed { index, id ->
                            bounded(index, integerNear(relaxed.assignment.realValue(id), arithmetic))
                        }
                        if (integral(relaxed.assignment) && checked(relaxed.assignment)) return relaxed
                    }
                }
            }
            stage = Stage.SEARCH
        }
        return null
    }

    override fun close() {
        if (closed) return
        invocation.close()
        pendingQuery = null
        pendingCandidate = null
        pendingRepair = null
        visited.clear()
        hints = emptyList()
        coordinateStreams = emptyList()
        current = emptyList()
        cursor = IntArray(0)
        previousSizes = IntArray(0)
        cursorAtEnd = false
        enumExhausted = false
        closed = true
    }

    private fun advanceCandidate(): QfNraResult? {
        val candidate = requireNotNull(pendingCandidate)
        if (pendingQuery == null) {
            arithmetic.step()
            val outOfBounds = candidate.indices.any { index -> !inBounds(index, candidate[index]) }
            if (outOfBounds || candidate in visited) {
                if (!outOfBounds) candidates++
                pendingCandidate = null
                return QfNraResult.Unsatisfiable(polynomialStats())
            }
        }
        val fixed = if (pendingQuery == null) {
            coordinates.indices.associate { coordinates[it] to BigFraction.of(candidate[it], BIG_ONE) }
        } else emptyMap()
        return when (val step = advanceQuery(fixed)) {
            QueryStep.Paused -> null
            is QueryStep.Done -> {
                candidates++
                visited.add(candidate)
                pendingCandidate = null
                untried = untried?.minus(BIG_ONE)
                when (val result = step.result) {
                    is QfNraResult.Satisfiable -> {
                        check(integral(result.assignment)) { "conditioned nonlinear integer witness is fractional" }
                        if (checked(result.assignment)) result else error("nonlinear source witness check failed")
                    }
                    is QfNraResult.Unknown -> if (result.reason == QfNraReason.ResourceLimit && !work()) {
                        representationDecline = result
                        QfNraResult.Unsatisfiable(polynomialStats())
                    } else result
                    is QfNraResult.Unsatisfiable -> result
                }
            }
        }
    }

    private fun beginRepair(strategy: NonlinearIntegerStrategy): PendingRepair {
        arithmetic.step()
        val first = ((candidates - 1) % coordinates.size).toInt()
        val released = if (strategy == NonlinearIntegerStrategy.ALNS) {
            setOf(first, (first + 1) % coordinates.size)
        } else {
            setOf(first)
        }
        val fixed = coordinates.indices.filter { it !in released }
            .associate { coordinates[it] to BigFraction.of(current[it], BIG_ONE) }
        return PendingRepair(strategy, first, released, fixed)
    }

    private fun advanceRepair(): Boolean {
        val repair = requireNotNull(pendingRepair)
        val guide = when (val step = advanceQuery(repair.fixed)) {
            QueryStep.Paused -> return false
            is QueryStep.Done -> step.result
        }
        when (guide) {
            is QfNraResult.Satisfiable -> {
                current = current.mapIndexed { index, value ->
                    if (index in repair.released) {
                        integerNear(guide.assignment.realValue(coordinates[index]), arithmetic)
                    } else {
                        value
                    }
                }
            }
            is QfNraResult.Unsatisfiable -> {
                // Candidate windows guide moves; they do not constrain the source's integer domains.
                current = current.mapIndexed { index, value ->
                    if (index in repair.released) {
                        hints.getOrNull(random.nextInt(hints.size.coerceAtLeast(1)))
                            ?: (value + if (random.nextBoolean()) radius else -radius)
                    } else {
                        value
                    }
                }
            }
            is QfNraResult.Unknown -> {
                if (work()) throw PolynomialInterrupted()
                if (guide.reason == QfNraReason.ResourceLimit) representationDecline = guide
                current = current.mapIndexed { index, value ->
                    if (index in repair.released) {
                        val hint = ((candidates - 1) % hints.size.coerceAtLeast(1)).toInt()
                        hints.getOrNull(hint) ?: (value + radius)
                    } else {
                        value
                    }
                }
            }
        }
        current = current.mapIndexed(::bounded)
        if (repair.strategy == NonlinearIntegerStrategy.ALNS) repairs++
        moves++
        if (visited.contains(current)) {
            current = current.mapIndexed { index, value -> if (index == repair.first) value + radius else value }
            current = current.mapIndexed(::bounded)
            radius += BIG_ONE
        }
        pendingRepair = null
        pendingCandidate = current.toList()
        return true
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

    private fun inBounds(index: Int, value: BigInt): Boolean {
        val id = coordinates[index]
        val lower = condition.lower[id]?.ceilInteger()
        val upper = condition.upper[id]?.floorInteger()
        return (lower == null || value >= lower) && (upper == null || value <= upper)
    }

    private fun initializeEnumeration() {
        val seedBase = listOf(BIG_ZERO, BIG_ONE, -BIG_ONE) + hints
        coordinateStreams = coordinates.indices.map { index ->
            val id = coordinates[index]
            val lower = condition.lower[id]?.ceilInteger()
            val upper = condition.upper[id]?.floorInteger()
            val anchor = bounded(index, current[index])
            val values = ArrayList<BigInt>()
            val seen = HashSet<BigInt>()
            fun admit(v: BigInt) {
                if ((lower == null || v >= lower) && (upper == null || v <= upper) && seen.add(v)) {
                    values.add(v)
                }
            }
            admit(anchor)
            for (v in seedBase) admit(v)
            lower?.let(::admit)
            upper?.let(::admit)
            CoordinateStream(lower, upper, anchor, values, seen)
        }
        cursor.fill(0)
        previousSizes.fill(0)
        cursorAtEnd = false
    }

    private fun expandCoordinate(index: Int): Boolean {
        val stream = coordinateStreams[index]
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

    private fun nextEnumeration(): List<BigInt>? {
        var result: List<BigInt>? = null
        if (!enumExhausted) {
            if (coordinates.isEmpty()) {
                enumExhausted = true
                result = emptyList()
            } else {
                if (coordinateStreams.isEmpty()) initializeEnumeration()
                result = nextUnvisitedTuple()
            }
        }
        return result
    }

    private fun nextUnvisitedTuple(): List<BigInt>? {
        while (true) {
            arithmetic.step()
            if (cursorAtEnd && !expandEnumeration()) return null
            val candidate = List(coordinates.size) { i -> coordinateStreams[i].values[cursor[i]] }
            advanceCursor()
            if (candidate !in visited) return candidate
        }
    }

    private fun expandEnumeration(): Boolean {
        for (i in coordinateStreams.indices) previousSizes[i] = coordinateStreams[i].values.size
        var expanded = false
        for (i in coordinateStreams.indices) {
            if (expandCoordinate(i)) expanded = true
        }
        if (!expanded) {
            enumExhausted = true
            return false
        }
        cursor.fill(0)
        cursorAtEnd = false
        skipInnerBox()
        return true
    }

    private fun advanceCursor() {
        var index = cursor.lastIndex
        while (index >= 0) {
            cursor[index]++
            if (cursor[index] < coordinateStreams[index].values.size) break
            cursor[index] = 0
            index--
        }
        if (index < 0) {
            cursorAtEnd = true
        } else {
            skipInnerBox()
        }
    }

    private fun skipInnerBox() {
        if (cursor.indices.any { cursor[it] >= previousSizes[it] }) return
        var jumped = false
        for (i in cursor.lastIndex downTo 0) {
            if (previousSizes[i] < coordinateStreams[i].values.size) {
                cursor[i] = previousSizes[i]
                for (j in i + 1 until cursor.size) cursor[j] = 0
                jumped = true
                break
            }
        }
        if (!jumped) cursorAtEnd = true
    }

    private fun advanceQuery(fixed: Map<Int, BigFraction> = emptyMap()): QueryStep {
        val query = pendingQuery ?: run {
            val queryCondition = if (fixed.isEmpty()) condition else conditioned(fixed)
            arithmetic.execution.handoff {
                // Keep slice pauses out of the query's own stop token so yield(null) pauses preserve its continuation.
                invocation.prepareCheck(queryCondition).also { pendingQuery = it }
            }
        }
        while (true) {
            val step = arithmetic.execution.handoff {
                query.next().also { if (it != null) pendingQuery = null }
            }
            if (step != null) return QueryStep.Done(step)
            if (activeSlice() && !work()) return QueryStep.Paused
        }
    }

    private fun conditioned(fixed: Map<Int, BigFraction>): PolynomialCondition {
        fun intersect(bounds: Map<Int, BigFraction>, lower: Boolean): Map<Int, BigFraction> {
            val merged = bounds.toMutableMap()
            for ((id, value) in fixed) {
                arithmetic.step()
                val bound = merged[id]
                merged[id] = if (bound == null || if (lower) value > bound else value < bound) value else bound
            }
            return merged
        }
        return PolynomialCondition(condition.bools, intersect(condition.lower, true), intersect(condition.upper, false))
    }

    private fun integral(assignment: QfNraAssignment): Boolean = coordinates.all {
        arithmetic.step()
        assignment.realValue(it).rational?.isInteger == true
    }

    private fun checked(assignment: QfNraAssignment): Boolean =
        checkNonlinearSource(problem.formula, assignment, arithmetic)
    private fun unknown(): QfNraResult.Unknown =
        representationDecline?.takeIf { !work() }?.copy(stats = polynomialStats()) ?: QfNraResult.Unknown(
            if (work.limitReached || !params.arithmetic.cancellation())
                QfNraReason.WorkLimit
            else
                QfNraReason.Interrupted,
            polynomialStats(),
        )
    private fun polynomialStats(): QfNraStats = invocation.stats.copy(workSpent = work.spent)
    private fun withStats(result: QfNraResult): QfNraResult = when (result) {
        is QfNraResult.Satisfiable -> result.copy(stats = polynomialStats())
        is QfNraResult.Unsatisfiable -> result.copy(stats = polynomialStats())
        is QfNraResult.Unknown -> result.copy(
            stats = polynomialStats(),
            reason = if (work.limitReached) QfNraReason.WorkLimit else result.reason,
        )
    }
}

private fun integerNear(value: AlgebraicReal, arithmetic: PolynomialArithmetic): BigInt =
    AlgebraicArithmetic(arithmetic).ceilInteger(value)

internal fun sourceIntegerHints(formula: PolynomialRealFormula, arithmetic: PolynomialArithmetic): List<BigInt> =
    arithmetic.execution.operation {
        val hints = linkedSetOf<BigInt>()
        val formulas = ArrayDeque<PolynomialRealFormula>()
        val expressions = ArrayDeque<PolynomialExpression>()
        val seenFormulas = HashSet<PolynomialRealFormula>()
        val seenExpressions = HashSet<PolynomialExpression>()
        formulas.addLast(formula)
        while (formulas.isNotEmpty()) {
            arithmetic.step()
            val node = formulas.removeLast()
            if (!seenFormulas.add(node)) continue
            when (node) {
                is PolynomialRealFormula.Atom -> {
                    expressions.addLast(node.left)
                    expressions.addLast(node.right)
                }
                is PolynomialDistinct -> expressions.addAll(node.operands)
                is PolynomialSelection -> {
                    formulas.addLast(node.condition)
                    expressions.addLast(node.whenTrue)
                    expressions.addLast(node.whenFalse)
                }
                is PolynomialRealFormula.And -> formulas.addAll(node.operands)
                is PolynomialRealFormula.Or -> formulas.addAll(node.operands)
                is PolynomialRealFormula.Not -> formulas.addLast(node.operand)
                else -> Unit
            }
        }
        while (expressions.isNotEmpty()) {
            arithmetic.step()
            val node = expressions.removeLast()
            if (!seenExpressions.add(node)) continue
            when (node) {
                is PolynomialExpression.Constant -> {
                    val value = BigFraction.of(node.numerator, node.denominator).ceilInteger()
                    hints.add(value)
                    hints.add(value - BIG_ONE)
                    hints.add(value + BIG_ONE)
                    hints.add(-value)
                }
                is PolynomialExpression.Sum -> expressions.addAll(node.operands)
                is PolynomialExpression.Product -> expressions.addAll(node.operands)
                is PolynomialExpression.Power -> expressions.addLast(node.base)
                is PolynomialExpression.Variable -> Unit
            }
        }
        hints.toList()
    }
