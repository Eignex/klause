package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

private const val INITIAL_BOUND_WORK = 65_536L

internal class PolynomialCondition(
    bools: Map<Int, Boolean> = emptyMap(),
    lower: Map<Int, BigFraction> = emptyMap(),
    upper: Map<Int, BigFraction> = emptyMap(),
) {
    val bools = bools.toMap()
    val lower = lower.toMap()
    val upper = upper.toMap()

    override fun equals(other: Any?): Boolean = other is PolynomialCondition &&
        bools == other.bools && lower == other.lower && upper == other.upper

    override fun hashCode(): Int = 31 * (31 * bools.hashCode() + lower.hashCode()) + upper.hashCode()

    fun apply(formula: PolynomialRealFormula, boolCount: Int, realCount: Int, step: () -> Unit): PolynomialRealFormula {
        val terms = ArrayList<PolynomialRealFormula>()
        terms += formula
        for ((id, value) in bools) {
            step()
            require(id in 0 until boolCount) { "conditioned Boolean id out of range" }
            val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(id))
            terms += if (value) variable else PolynomialRealFormula.Not(variable)
        }
        fun bounds(values: Map<Int, BigFraction>, relation: PolynomialRelation) {
            for ((id, value) in values) {
                step()
                require(id in 0 until realCount) { "conditioned real id out of range" }
                terms += PolynomialRealFormula.Atom(
                    PolynomialExpression.Variable(SourceRealId(id)), relation,
                    PolynomialExpression.Constant.of(value.num, value.den),
                )
            }
        }
        bounds(lower, PolynomialRelation.GE)
        bounds(upper, PolynomialRelation.LE)
        step()
        return PolynomialRealFormula.And(terms)
    }
}

internal class PolynomialTheoryService private constructor(
    val boolCount: Int,
    val realCount: Int,
    val formula: PolynomialRealFormula,
    private val fixedReals: Map<Int, BigFraction>,
) {
    constructor(
        formula: PolynomialRealFormula,
        boolCount: Int,
        realCount: Int,
        fixedReals: Map<Int, BigFraction> = emptyMap(),
    ) : this(boolCount, realCount, withFixedReals(formula, fixedReals), fixedReals.toMap())

    fun invocation(params: QfNraParams = QfNraParams()): PolynomialTheoryInvocation =
        PolynomialTheoryInvocation(formula, boolCount, realCount, params, fixedReals)

    fun restrictedBy(restrictions: List<PolynomialRealFormula>): PolynomialTheoryService =
        PolynomialTheoryService(boolCount, realCount, PolynomialRealFormula.And(listOf(formula) + restrictions),
            fixedReals)
}

private fun withFixedReals(
    formula: PolynomialRealFormula,
    fixedReals: Map<Int, BigFraction>,
): PolynomialRealFormula = if (fixedReals.isEmpty()) formula else PolynomialRealFormula.And(
    listOf(formula) + fixedReals.map { (id, value) ->
        PolynomialRealFormula.Atom(
            PolynomialExpression.Variable(SourceRealId(id)), PolynomialRelation.EQ,
            PolynomialExpression.Constant.of(value.num, value.den),
        )
    },
)

internal class PolynomialTheoryInvocation(
    private val formula: PolynomialRealFormula,
    private val boolCount: Int,
    private val realCount: Int,
    private val params: QfNraParams,
    private val fixedReals: Map<Int, BigFraction>,
) : AutoCloseable {
    private var closed = false
    private var active = false
    private var completedStats = QfNraStats(0, 0, 0)
    private var pending: PolynomialRetainedQuery? = null
    private var witness: QfNraAssignment? = null
    val stats: QfNraStats get() = pending?.stats?.let { combine(completedStats, it) } ?: completedStats
    var checkedCellObserver: ((CheckedPolynomialCell) -> Unit)? = null
    var lastUnknown: QfNraResult.Unknown? = null
        private set
    var queries: Long = 0
        private set
    val workExhausted: Boolean get() = params.maximumWork?.let { stats.workSpent >= it } == true

    fun bounds(
        condition: PolynomialCondition,
        variables: Set<Int>,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workAllowance: Long? = null,
    ): PolynomialLpBounds {
        check(!closed && !active)
        require(workAllowance == null || workAllowance >= 0L)
        val remaining = params.maximumWork?.let { (it - completedStats.workSpent).coerceAtLeast(0) }
        val work = QfNraWork(params.copy(cancellation = queryControls(cancellation), maximumWork = remaining))
        val arithmetic = PolynomialArithmetic(work, params.polynomialLimits).also { work.execution = it.execution }
        try {
            if (work()) return PolynomialLpBounds(stopped = true)
            val allowance = minOf(INITIAL_BOUND_WORK, workAllowance ?: Long.MAX_VALUE,
                remaining?.div(4) ?: Long.MAX_VALUE,
                work.admission.quotaAvailable?.div(4) ?: Long.MAX_VALUE)
            return work.envelope(allowance) {
                queryBounds(condition, variables, arithmetic, work)
            } ?: PolynomialLpBounds()
        } catch (_: PolynomialInterrupted) {
            return PolynomialLpBounds(stopped = true)
        } catch (_: PolynomialResourceLimit) {
            return PolynomialLpBounds()
        } finally {
            arithmetic.execution.flush()
            completedStats = combine(completedStats, work.snapshot())
        }
    }

    private fun queryBounds(condition: PolynomialCondition, variables: Set<Int>,
        arithmetic: PolynomialArithmetic, work: QfNraWork): PolynomialLpBounds {
        val conditioned = condition.apply(formula, boolCount, realCount, arithmetic::step)
        conditioned.requireVariableCounts(boolCount, realCount, arithmetic::step)
        val normalized = PolynomialFormula.normalize(conditioned, arithmetic)
        val atoms = normalized.forcedAtoms(arithmetic) ?: return PolynomialLpBounds(infeasible = true)
        val relaxation = PolynomialLpRelaxation.prepare(atoms, realCount, arithmetic, work)
            ?: return PolynomialLpBounds()
        return relaxation.use {
            val tightening = relaxation.tightenSquares { work.envelopeQueries++ }
            if (tightening.infeasible) {
                work.envelopeRefutations++
                return@use PolynomialLpBounds(infeasible = true)
            }
            val lower = HashMap<Int, BigFraction>()
            val upper = HashMap<Int, BigFraction>()
            for (variable in variables) {
                require(variable in 0 until realCount)
                for (isUpper in listOf(false, true)) {
                    val solved = relaxation.solve(variable, isUpper)
                    work.envelopeQueries++
                    arithmetic.step()
                    if (solved?.verdict == LpVerdict.INFEASIBLE) {
                        work.envelopeRefutations++
                        return@use PolynomialLpBounds(infeasible = true)
                    }
                    solved?.lowerBound?.let { bound ->
                        if (isUpper) upper[variable] = bound.negated() else lower[variable] = bound
                    }
                }
            }
            PolynomialLpBounds(lower, upper)
        }
    }

    fun check(
        condition: PolynomialCondition = PolynomialCondition(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): QfNraResult {
        val query = prepareCheck(condition, cancellation)
        while (true) query.next()?.let { return it }
    }

    fun prepareCheck(
        condition: PolynomialCondition = PolynomialCondition(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): Iterator<QfNraResult?> {
        check(!closed) { "polynomial invocation is closed" }
        check(!active) { "polynomial invocation has an active query" }
        active = true
        val remaining = params.maximumWork?.let { (it - completedStats.workSpent).coerceAtLeast(0) }
        val query = PolynomialRetainedQuery(formula, boolCount, realCount,
            params.copy(cancellation = queryControls( cancellation), maximumWork = remaining),
            PolynomialCondition(condition.bools, fixedReals + condition.lower, fixedReals + condition.upper),
            witness.takeIf { condition.lower.isEmpty() && condition.upper.isEmpty() }, checkedCellObserver)
        pending = query
        queries = saturatedAdd(queries, 1)
        return object : Iterator<QfNraResult?> {
            private var finished = false
            override fun hasNext(): Boolean = !closed && !finished

            @Suppress("TooGenericExceptionCaught") // query failures retain their spent native allowance
            override fun next(): QfNraResult? {
                check(!closed) { "polynomial query is closed" }
                if (finished) throw NoSuchElementException("polynomial query is exhausted")
                try {
                    val result = query.next()
                    if (result != null) {
                        completedStats = combine(completedStats, result.stats)
                        if (result is QfNraResult.Satisfiable) witness = result.assignment
                        lastUnknown = result as? QfNraResult.Unknown
                        finished = true
                        pending = null
                        active = false
                    }
                    return result
                } catch (failure: Throwable) {
                    completedStats = combine(completedStats, query.stats)
                    query.close()
                    pending = null
                    active = false
                    finished = true
                    throw failure
                }
            }
        }
    }

    fun preferredBool(variable: Int, cancellation: ExecutionControl): Boolean? {
        if (closed || active || variable !in 0 until boolCount) return null
        val point = witness ?: return null
        val remaining = params.maximumWork?.let { (it - completedStats.workSpent).coerceAtLeast(0) }
        val work = QfNraWork(params.copy(cancellation = queryControls( cancellation), maximumWork = remaining))
        return try {
            PolynomialArithmetic(work, params.polynomialLimits).step()
            point.boolValue(variable)
        } catch (_: PolynomialInterrupted) {
            null
        } finally {
            completedStats = combine(completedStats, work.snapshot())
        }
    }

    private fun queryControls(cancellation: ExecutionControl): ExecutionControl {
        val owner = if (params.cancellation.accounting != null) params.cancellation else cancellation
        return params.cancellation.withAccounting(owner) or cancellation
    }

    override fun close() {
        pending?.let {
            completedStats = combine(completedStats, it.stats)
            it.close()
        }
        pending = null
        active = false
        witness = null
        closed = true
    }
}

private fun combine(left: QfNraStats, right: QfNraStats): QfNraStats = QfNraStats(
    saturatedAdd(left.projectedPolynomials, right.projectedPolynomials),
    saturatedAdd(left.liftedCells, right.liftedCells), saturatedAdd(left.workSpent, right.workSpent),
    if (left.dyadicAttempts == null && right.dyadicAttempts == null) null
    else saturatedAdd(left.dyadicAttempts ?: 0, right.dyadicAttempts ?: 0),
    if (left.dyadicBases == null && right.dyadicBases == null) null
    else saturatedAdd(left.dyadicBases ?: 0, right.dyadicBases ?: 0),
    if (left.coupledWorkDeclines == null && right.coupledWorkDeclines == null) null
    else saturatedAdd(left.coupledWorkDeclines ?: 0, right.coupledWorkDeclines ?: 0),
    if (left.dyadicPreExtractionDeclines == null && right.dyadicPreExtractionDeclines == null) null
    else saturatedAdd(left.dyadicPreExtractionDeclines ?: 0, right.dyadicPreExtractionDeclines ?: 0),
    if (left.booleanTheoryRegions == null && right.booleanTheoryRegions == null) null
    else saturatedAdd(left.booleanTheoryRegions ?: 0, right.booleanTheoryRegions ?: 0),
    if (left.booleanTheoryAtoms == null && right.booleanTheoryAtoms == null) null
    else saturatedAdd(left.booleanTheoryAtoms ?: 0, right.booleanTheoryAtoms ?: 0),
    if (left.booleanTheoryConstantRefutations == null && right.booleanTheoryConstantRefutations == null) null
    else saturatedAdd(left.booleanTheoryConstantRefutations ?: 0, right.booleanTheoryConstantRefutations ?: 0),
    if (left.booleanTheoryResourceRefusals == null && right.booleanTheoryResourceRefusals == null) null
    else saturatedAdd(left.booleanTheoryResourceRefusals ?: 0, right.booleanTheoryResourceRefusals ?: 0),
    right.lastBooleanTheoryResource ?: left.lastBooleanTheoryResource,
    if (left.equationalSections == null && right.equationalSections == null) null
    else saturatedAdd(left.equationalSections ?: 0, right.equationalSections ?: 0),
    if (left.equationalRootLevels == null && right.equationalRootLevels == null) null
    else saturatedAdd(left.equationalRootLevels ?: 0, right.equationalRootLevels ?: 0),
    saturatedAdd(left.envelopeQueries, right.envelopeQueries),
    saturatedAdd(left.envelopeRefutations, right.envelopeRefutations),
    saturatedAdd(left.envelopeRefinements, right.envelopeRefinements),
)

internal class PolynomialLpBounds(
    val lower: Map<Int, BigFraction> = emptyMap(),
    val upper: Map<Int, BigFraction> = emptyMap(),
    val infeasible: Boolean = false,
    val stopped: Boolean = false,
)

private class PolynomialRetainedQuery(
    formula: PolynomialRealFormula,
    boolCount: Int,
    realCount: Int,
    params: QfNraParams,
    condition: PolynomialCondition,
    witness: QfNraAssignment?,
    checkedCellObserver: ((CheckedPolynomialCell) -> Unit)?,
) {
    private val work = QfNraWork(params)
    private var query: QfNraQuery? = null
    val stats: QfNraStats get() = query?.stats?.let { combine(work.snapshot(), it) } ?: work.snapshot()
    private val preparation = sequence<QfNraResult?> {
        if (witness != null) {
            val arithmetic = PolynomialArithmetic(work, params.polynomialLimits)
            try {
                arithmetic.step()
                var compatible = true
                for ((id, value) in condition.bools) {
                    arithmetic.step()
                    require(id in 0 until boolCount) { "conditioned Boolean id out of range" }
                    if (witness.boolValue(id) != value) compatible = false
                }
                arithmetic.step()
                if (compatible) {
                    yield(QfNraResult.Satisfiable(witness, work.snapshot()))
                    return@sequence
                }
            } catch (_: PolynomialInterrupted) {
                val reason = if (work.limitReached) QfNraReason.WorkLimit else QfNraReason.Interrupted
                yield(QfNraResult.Unknown(reason, work.snapshot()))
                return@sequence
            }
        }
        val remaining = params.maximumWork?.let { (it - work.snapshot().workSpent).coerceAtLeast(0) }
        val native = QfNraQuery(formula, boolCount, realCount, params.copy(maximumWork = remaining), condition)
        native.checkedCellObserver = checkedCellObserver
        query = native
        while (true) {
            when (val result = native.next()) {
                null -> yield(null)
                is QfNraResult.Satisfiable -> {
                    yield(result.copy(stats = stats))
                    return@sequence
                }
                is QfNraResult.Unsatisfiable -> {
                    yield(result.copy(stats = stats))
                    return@sequence
                }
                is QfNraResult.Unknown -> {
                    yield(result.copy(stats = stats))
                    return@sequence
                }
            }
        }
    }.iterator()

    fun next(): QfNraResult? = preparation.next()

    fun close() = query?.close() ?: Unit
}
