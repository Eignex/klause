package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialLpBounds
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus
import kotlin.random.Random

internal class NonlinearIntegerCursor(
    private val problem: NonlinearIntegerProblem,
    private val params: NonlinearIntegerParams,
    private var condition: PolynomialCondition,
    private val coordinates: List<Int> = problem.integerCoordinates,
    private val relaxWithoutCandidates: Boolean = false,
) : AutoCloseable {
    private enum class Stage { INTEGER_BOUNDS, ENVELOPE_BOUNDS, SEEDS, RELAXATION, SEARCH }
    private class PendingRepair(
        val strategy: NonlinearIntegerStrategy,
        val first: Int,
        val released: Set<Int>,
        val fixed: Map<Int, BigFraction>,
    )
    private sealed interface QueryStep {
        data object Paused : QueryStep
        data object SliceInterrupted : QueryStep
        class Done(val result: QfNraResult) : QueryStep
    }

    private var closed = false
    private var stage = Stage.INTEGER_BOUNDS
    private var terminal: QfNraResult? = null
    private var activeSlice: ExecutionControl = ExecutionControl.Never
    private val sliceControl = ExecutionControl { activeSlice() }
    private val work = ArithmeticBudget(params.arithmetic.cancellation, params.arithmetic.maximumWork)
    private val sliceWork = work or sliceControl
    private val arithmetic = PolynomialArithmetic(sliceWork, params.arithmetic.polynomialLimits).also {
        work.execution = it.execution
    }
    private val invocation = PolynomialTheoryService(problem.formula, problem.boolCount, problem.numericCount)
        .invocation(params.arithmetic.copy(cancellation = work, maximumWork = null))
    private val random = Random(params.seed)
    private var current = List(coordinates.size) { BIG_ZERO }
    private var candidates = 0L
    private var moves = 0L
    private var repairs = 0L
    private val visited = HashSet<List<BigInt>>()
    private var hints = emptyList<BigInt>()
    private var cursor = IntArray(coordinates.size)
    private var radius = BIG_ONE
    private var enumeration = emptyList<BigInt>()
    private var representationDecline: QfNraResult.Unknown? = null
    private var pendingQuery: Iterator<QfNraResult?>? = null
    private var pendingCandidate: List<BigInt>? = null
    private var pendingRepair: PendingRepair? = null
    private var pendingRelaxationWitness: QfNraResult.Satisfiable? = null
    private var pendingCandidateWitness: QfNraResult.Satisfiable? = null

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
            if (stage != Stage.SEARCH) {
                val initResult = advanceInitialize()
                if (initResult != null) {
                    terminal = initResult
                } else if (stage != Stage.SEARCH) {
                    return null
                }
            }
            while (terminal == null && candidates < params.maximumCandidates) {
                if (activeSlice() || candidates - start >= maximumCandidates) return null
                arithmetic.step()
                if (pendingRepair != null) {
                    if (!advanceRepair()) return null
                    continue
                }
                if (pendingCandidate != null) {
                    when (val checked = advanceCandidate()) {
                        null -> return null
                        is QfNraResult.Satisfiable, is QfNraResult.Unknown -> terminal = checked
                        is QfNraResult.Unsatisfiable -> Unit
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
                    current = nextEnumeration()
                    pendingCandidate = current.toList()
                } else if (candidates > 0) {
                    pendingRepair = beginRepair(strategy)
                } else {
                    pendingCandidate = current.toList()
                }
            }
            if (terminal == null) terminal = unknown()
        } catch (_: PolynomialInterrupted) {
            if (!work() && activeSlice()) return null
            terminal = unknown()
        } catch (stop: PolynomialResourceLimit) {
            terminal = QfNraResult.Unknown(QfNraReason.ResourceLimit, polynomialStats(), stop.resource)
        } finally {
            activeSlice = ExecutionControl.Never
        }
        return NonlinearIntegerExecution(withStats(requireNotNull(terminal)), stats)
    }

    private fun advanceInitialize(): QfNraResult? {
        if (stage == Stage.INTEGER_BOUNDS) {
            arithmetic.step()
            if (params.maximumCandidates == 0L && !relaxWithoutCandidates) return unknown()
            condition = problem.integerBounds(condition, arithmetic)
            stage = Stage.ENVELOPE_BOUNDS
        }
        if (stage == Stage.ENVELOPE_BOUNDS) {
            if (activeSlice()) return null
            val deductionWork = params.arithmetic.maximumWork?.let { (it - work.spent).coerceAtLeast(0L) / 4 }
            var envelopes: PolynomialLpBounds? = null
            try {
                arithmetic.execution.handoff {
                    envelopes = invocation.bounds(
                        condition,
                        coordinates.toSet(),
                        cancellation = sliceControl,
                        workAllowance = deductionWork,
                    )
                }
            } catch (interrupted: PolynomialInterrupted) {
                if (envelopes == null) throw interrupted
            }
            val bounds = requireNotNull(envelopes)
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
                    val bound = BigFraction.of(it.ceilInteger(), BIG_ONE)
                    if (lower[id]?.let { previous -> bound > previous } != false) lower[id] = bound
                }
                bounds.upper[id]?.let {
                    val bound = BigFraction.of(-it.negated().ceilInteger(), BIG_ONE)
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
            if (activeSlice()) return null
            current = current.mapIndexed(::bounded)
            hints = (sourceIntegerHints(problem.formula, arithmetic) +
                (condition.lower.values + condition.upper.values).map { it.ceilInteger() }).distinct()
            enumeration = (listOf(BIG_ZERO, BIG_ONE, -BIG_ONE) + hints).distinct()
            val fixedIntegers = coordinates.all {
                condition.lower[it] != null && condition.lower[it] == condition.upper[it]
            }
            stage = if (params.strategy == NonlinearIntegerStrategy.SEARCH ||
                params.strategy == NonlinearIntegerStrategy.MIXED || fixedIntegers
            ) Stage.RELAXATION else Stage.SEARCH
        }
        if (stage == Stage.RELAXATION) {
            val witness = pendingRelaxationWitness
            if (witness != null) {
                if (integral(witness.assignment) && checked(witness.assignment)) {
                    pendingRelaxationWitness = null
                    return witness
                }
                pendingRelaxationWitness = null
                stage = Stage.SEARCH
                return null
            }
            when (val step = advanceQuery()) {
                QueryStep.Paused, QueryStep.SliceInterrupted -> return null
                is QueryStep.Done -> when (val relaxed = step.result) {
                    is QfNraResult.Unsatisfiable -> return relaxed
                    is QfNraResult.Unknown -> {
                        if (relaxed.reason != QfNraReason.ResourceLimit || work()) return relaxed
                        representationDecline = relaxed
                    }
                    is QfNraResult.Satisfiable -> {
                        current = coordinates.map { id ->
                            integerNear(relaxed.assignment.realValue(id), arithmetic)
                        }
                        enumeration = (current + enumeration).distinct()
                        pendingRelaxationWitness = relaxed
                        if (integral(relaxed.assignment) && checked(relaxed.assignment)) {
                            pendingRelaxationWitness = null
                            return relaxed
                        }
                        pendingRelaxationWitness = null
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
        pendingRelaxationWitness = null
        pendingCandidateWitness = null
        visited.clear()
        hints = emptyList()
        enumeration = emptyList()
        current = emptyList()
        cursor = IntArray(0)
        closed = true
    }

    private fun advanceCandidate(): QfNraResult? {
        val candidate = requireNotNull(pendingCandidate)
        val verified = pendingCandidateWitness
        if (verified != null) {
            check(integral(verified.assignment)) { "conditioned nonlinear integer witness is fractional" }
            val valid = checked(verified.assignment)
            pendingCandidateWitness = null
            candidates++
            visited.add(candidate)
            pendingCandidate = null
            return if (valid) verified else error("nonlinear source witness check failed")
        }
        if (pendingQuery == null) {
            arithmetic.step()
            if (candidate in visited || candidate.indices.any { index ->
                    val value = BigFraction.of(candidate[index], BIG_ONE)
                    val id = coordinates[index]
                    condition.lower[id]?.let { value < it } == true || condition.upper[id]?.let { value > it } == true
                }
            ) {
                candidates++
                visited.add(candidate)
                pendingCandidate = null
                return QfNraResult.Unsatisfiable(polynomialStats())
            }
        }
        val fixed = if (pendingQuery == null) {
            coordinates.indices.associate { coordinates[it] to BigFraction.of(candidate[it], BIG_ONE) }
        } else emptyMap()
        return when (val step = advanceQuery(fixed)) {
            QueryStep.Paused, QueryStep.SliceInterrupted -> null
            is QueryStep.Done -> when (val result = step.result) {
                is QfNraResult.Satisfiable -> {
                    pendingCandidateWitness = result
                    check(integral(result.assignment)) { "conditioned nonlinear integer witness is fractional" }
                    val valid = checked(result.assignment)
                    pendingCandidateWitness = null
                    candidates++
                    visited.add(candidate)
                    pendingCandidate = null
                    if (valid) result else error("nonlinear source witness check failed")
                }
                is QfNraResult.Unknown -> {
                    candidates++
                    visited.add(candidate)
                    pendingCandidate = null
                    if (result.reason == QfNraReason.ResourceLimit && !work()) {
                        representationDecline = result
                        QfNraResult.Unsatisfiable(polynomialStats())
                    } else result
                }
                is QfNraResult.Unsatisfiable -> {
                    candidates++
                    visited.add(candidate)
                    pendingCandidate = null
                    result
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
            QueryStep.Paused, QueryStep.SliceInterrupted -> return false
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
        val upper = condition.upper[id]?.let { -it.negated().ceilInteger() }
        return when {
            lower != null && value < lower -> lower
            upper != null && value > upper -> upper
            else -> value
        }
    }

    private fun nextEnumeration(): List<BigInt> {
        arithmetic.step()
        val value = cursor.map { position -> enumeration[position] }
        var index = cursor.lastIndex
        while (index >= 0) {
            cursor[index]++
            if (cursor[index] < enumeration.size) break
            cursor[index] = 0
            index--
        }
        if (index < 0) {
            radius += BIG_ONE
            enumeration = (enumeration + listOf(radius, -radius)).distinct()
        }
        return value
    }

    private fun openQuery(fixed: Map<Int, BigFraction>): Iterator<QfNraResult?>? {
        if (activeSlice()) return null
        val queryCondition = if (fixed.isEmpty()) condition else conditioned(fixed)
        var opened: Iterator<QfNraResult?>? = null
        try {
            arithmetic.execution.handoff {
                opened = invocation.prepareCheck(queryCondition, sliceControl).also { pendingQuery = it }
            }
        } catch (interrupted: PolynomialInterrupted) {
            if (opened == null || work()) throw interrupted
            return null
        }
        return requireNotNull(opened)
    }

    private fun advanceQuery(fixed: Map<Int, BigFraction> = emptyMap()): QueryStep {
        val query = pendingQuery ?: openQuery(fixed) ?: return QueryStep.Paused
        while (true) {
            if (activeSlice() && !work()) return QueryStep.Paused
            var result: QfNraResult? = null
            var interruptedByHandoff = false
            try {
                arithmetic.execution.handoff {
                    val step = query.next()
                    if (step != null) pendingQuery = null
                    result = step
                }
            } catch (interrupted: PolynomialInterrupted) {
                if (result == null) {
                    if (!work() && activeSlice()) return QueryStep.Paused
                    throw interrupted
                }
                interruptedByHandoff = true
            }
            val outcome = result
            if (outcome == null) {
                if (activeSlice() && !work()) return QueryStep.Paused
                continue
            }
            if (outcome is QfNraResult.Unknown && outcome.reason == QfNraReason.Interrupted &&
                !work() && activeSlice()
            ) {
                return QueryStep.SliceInterrupted
            }
            if (interruptedByHandoff && work()) throw PolynomialInterrupted()
            return QueryStep.Done(outcome)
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
        assignment.realValue(it).rational?.den == BIG_ONE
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
