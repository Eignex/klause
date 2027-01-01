package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

@InternalKlauseApi
class PolynomialCondition(
    bools: Map<Int, Boolean> = emptyMap(),
    lower: Map<Int, BigFraction> = emptyMap(),
    upper: Map<Int, BigFraction> = emptyMap(),
) {
    val bools = bools.toMap()
    val lower = lower.toMap()
    val upper = upper.toMap()

    val isEmpty: Boolean get() = bools.isEmpty() && lower.isEmpty() && upper.isEmpty()

    fun deltaFrom(base: PolynomialCondition, step: () -> Unit = {}): PolynomialCondition {
        if (this === base) return PolynomialCondition()
        val nextBools = LinkedHashMap<Int, Boolean>()
        for ((id, value) in bools) {
            step()
            if (base.bools[id] != value) nextBools[id] = value
        }
        val nextLower = LinkedHashMap<Int, BigFraction>()
        for ((id, bound) in lower) {
            step()
            val prev = base.lower[id]
            if (prev == null || bound > prev) nextLower[id] = bound
        }
        val nextUpper = LinkedHashMap<Int, BigFraction>()
        for ((id, bound) in upper) {
            step()
            val prev = base.upper[id]
            if (prev == null || bound < prev) nextUpper[id] = bound
        }
        return PolynomialCondition(nextBools, nextLower, nextUpper)
    }

    // The tighter of both bounds everywhere, or this condition itself when no bound moves.
    fun tightened(
        lower: Map<Int, BigFraction>, upper: Map<Int, BigFraction>, step: () -> Unit = {},
    ): PolynomialCondition {
        if (lower.isEmpty() && upper.isEmpty()) return this
        var moved = false
        fun merge(existing: Map<Int, BigFraction>, added: Map<Int, BigFraction>, isUpper: Boolean) =
            existing.toMutableMap().also { bounds ->
                for ((id, value) in added) {
                    step()
                    if (bounds.tighten(id, value, isUpper)) moved = true
                }
            }
        val nextLower = merge(this.lower, lower, false)
        val nextUpper = merge(this.upper, upper, true)
        return if (moved) PolynomialCondition(bools, nextLower, nextUpper) else this
    }

    // Tightened to the integers that [lower] and [upper] leave for [coordinates].
    fun tightenedToIntegers(
        coordinates: Collection<Int>,
        lower: Map<Int, BigFraction>,
        upper: Map<Int, BigFraction>,
        step: () -> Unit,
    ): PolynomialCondition {
        val ceilings = LinkedHashMap<Int, BigFraction>()
        val floors = LinkedHashMap<Int, BigFraction>()
        for (id in coordinates) {
            step()
            lower[id]?.let { ceilings[id] = it.ceil() }
            upper[id]?.let { floors[id] = it.floor() }
        }
        return tightened(ceilings, floors)
    }

    fun bounded(id: Int, value: BigFraction, upper: Boolean): PolynomialCondition =
        if (upper) tightened(emptyMap(), mapOf(id to value)) else tightened(mapOf(id to value), emptyMap())

    fun fixed(id: Int, value: BigFraction): PolynomialCondition = mapOf(id to value).let { tightened(it, it) }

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
                    PolynomialExpression.Constant.of(value),
                )
            }
        }
        bounds(lower, PolynomialRelation.GE)
        bounds(upper, PolynomialRelation.LE)
        step()
        return PolynomialRealFormula.And(terms)
    }
}

// Keeps the tighter of the stored bound and [value], and answers whether the stored one moved.
@InternalKlauseApi
fun MutableMap<Int, BigFraction>.tighten(id: Int, value: BigFraction, upper: Boolean): Boolean {
    val old = this[id]
    if (old != null && if (upper) value >= old else value <= old) return false
    this[id] = value
    return true
}

@InternalKlauseApi
class PolynomialTheoryService private constructor(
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

    fun invocation(
        params: QfNraParams = QfNraParams(),
        sharedSubresultantCache: ProjectionSubresultantCache? = null,
        preparedRoot: PreparedPolynomialRoot? = null,
        onPreparedRoot: ((PreparedPolynomialRoot) -> Unit)? = null,
    ): PolynomialTheoryInvocation = PolynomialTheoryInvocation(
        formula, boolCount, realCount, params, fixedReals,
        sharedSubresultantCache = sharedSubresultantCache,
        preparedRoot = preparedRoot,
        onPreparedRoot = onPreparedRoot,
    )
}

private fun withFixedReals(
    formula: PolynomialRealFormula,
    fixedReals: Map<Int, BigFraction>,
): PolynomialRealFormula = if (fixedReals.isEmpty()) formula else PolynomialRealFormula.And(
    listOf(formula) + fixedReals.map { (id, value) ->
        PolynomialRealFormula.Atom(
            PolynomialExpression.Variable(SourceRealId(id)), PolynomialRelation.EQ,
            PolynomialExpression.Constant.of(value),
        )
    },
)

@Suppress("LongParameterList")
@InternalKlauseApi
class PolynomialTheoryInvocation(
    private val formula: PolynomialRealFormula,
    private val boolCount: Int,
    private val realCount: Int,
    private val params: QfNraParams,
    private val fixedReals: Map<Int, BigFraction>,
    sharedSubresultantCache: ProjectionSubresultantCache? = null,
    preparedRoot: PreparedPolynomialRoot? = null,
    private val onPreparedRoot: ((PreparedPolynomialRoot) -> Unit)? = null,
) : AutoCloseable {
    private var closed = false
    private var active = false
    private var completedStats = QfNraStats(0, 0, 0)
    private var pending: PolynomialRetainedQuery? = null
    private var witness: QfNraAssignment? = null
    private val ownsSubresultantCache = sharedSubresultantCache == null
    private val subresultantCache = sharedSubresultantCache
        ?: ProjectionSubresultantCache(MAX_SHARED_SUBRESULTANT_ENTRIES)
    private var cachedPreparedRoot: PreparedPolynomialRoot? = preparedRoot?.takeIf { it.rootCondition.isEmpty }
    private var unconditionedRootDeclined = false
    val stats: QfNraStats get() = pending?.stats?.let { completedStats.followedBy(it) } ?: completedStats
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
            // Bound discovery is optional; reserve most of the remaining invocation for exact completion.
            val allowance = minOf(INITIAL_POLYNOMIAL_BOUND_WORK, workAllowance ?: Long.MAX_VALUE,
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
            completedStats = completedStats.followedBy(work.snapshot())
        }
    }

    private fun ensurePreparedRoot(arithmetic: PolynomialArithmetic): PreparedPolynomialRoot {
        cachedPreparedRoot?.let { return it }
        return arithmetic.execution.operation {
            formula.requireVariableCounts(boolCount, realCount, arithmetic::step)
            val normalized = PolynomialFormula.normalize(formula, arithmetic)
            PreparedPolynomialRoot(normalized).also { root ->
                cachedPreparedRoot = root
                onPreparedRoot?.invoke(root)
            }
        }
    }

    private fun queryBounds(condition: PolynomialCondition, variables: Set<Int>,
        arithmetic: PolynomialArithmetic, work: QfNraWork): PolynomialLpBounds {
        if (condition.isEmpty) {
            val normalized = ensurePreparedRoot(arithmetic).normalized
            val atoms = normalized.forcedAtoms(arithmetic)
                ?: return PolynomialLpBounds(infeasible = true, conflictCore = PolynomialConflictCore.EMPTY)
            val bounds = queryExactPolynomialBounds(
                atoms, realCount, variables, arithmetic, work, params.bnbTuning, params.lpEngineTuning,
            )
            return if (bounds.infeasible) bounds.withCore(PolynomialConflictCore.EMPTY) else bounds
        }
        for ((col, lo) in condition.lower) {
            arithmetic.step()
            val hi = condition.upper[col]
            if (hi != null && lo > hi) {
                work.envelopeRefutations++
                return PolynomialLpBounds(
                    infeasible = true,
                    conflictCore = PolynomialConflictCore(lower = setOf(col), upper = setOf(col)),
                )
            }
        }
        for (id in condition.bools.keys) {
            arithmetic.step()
            require(id in 0 until boolCount) { "conditioned Boolean id out of range" }
        }
        for (id in condition.lower.keys) {
            arithmetic.step()
            require(id in 0 until realCount) { "conditioned real id out of range" }
        }
        for (id in condition.upper.keys) {
            arithmetic.step()
            require(id in 0 until realCount) { "conditioned real id out of range" }
        }
        val baseNormalized = ensurePreparedRoot(arithmetic).normalized
        val assumptions = baseNormalized.conditionedAssumptions(condition, arithmetic)
        val forced = when (val result = assumptions.forcedAtomsWithAssumptions(arithmetic)) {
            is ForcedAssumptionState.Conflict -> return PolynomialLpBounds(
                infeasible = true,
                conflictCore = result.core,
            )
            is ForcedAssumptionState.Consistent -> result
        }
        val bounds = queryExactPolynomialBounds(
            forced.atoms, realCount, variables, arithmetic, work, params.bnbTuning, params.lpEngineTuning,
        )
        return if (bounds.infeasible) {
            bounds.withCore(assumptions.coreForAtomIndices(forced, bounds.coreAtomIndices))
        } else {
            bounds
        }
    }

    fun check(
        condition: PolynomialCondition = PolynomialCondition(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        collectConflictCore: Boolean = false,
    ): QfNraResult {
        val query = prepareCheck(condition, cancellation, collectConflictCore)
        while (true) query.next()?.let { return it }
    }

    fun prepareCheck(
        condition: PolynomialCondition = PolynomialCondition(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        collectConflictCore: Boolean = false,
    ): Iterator<QfNraResult?> {
        check(!closed) { "polynomial invocation is closed" }
        check(!active) { "polynomial invocation has an active query" }
        active = true
        val remaining = params.maximumWork?.let { (it - completedStats.workSpent).coerceAtLeast(0) }
        val query = PolynomialRetainedQuery(
            formula, boolCount, realCount,
            params.copy(cancellation = queryControls(cancellation), maximumWork = remaining),
            PolynomialCondition(condition.bools, fixedReals + condition.lower, fixedReals + condition.upper),
            witness.takeIf { condition.lower.isEmpty() && condition.upper.isEmpty() },
            collectConflictCore,
            subresultantCache = subresultantCache,
            existingRoot = cachedPreparedRoot,
            skipUnconditionedRoot = unconditionedRootDeclined,
            onPreparedRoot = { root ->
                cachedPreparedRoot = root
                onPreparedRoot?.invoke(root)
            },
            onUnconditionedRootDeclined = { unconditionedRootDeclined = true },
        )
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
                        completedStats = completedStats.followedBy(result.stats)
                        if (result is QfNraResult.Satisfiable) witness = result.assignment
                        lastUnknown = result as? QfNraResult.Unknown
                        finished = true
                        pending = null
                        active = false
                    }
                    return result
                } catch (failure: Throwable) {
                    completedStats = completedStats.followedBy(query.stats)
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
            completedStats = completedStats.followedBy(work.snapshot())
        }
    }

    private fun queryControls(cancellation: ExecutionControl): ExecutionControl {
        val owner = if (params.cancellation.accounting != null) params.cancellation else cancellation
        return params.cancellation.withAccounting(owner) or cancellation
    }

    override fun close() {
        pending?.let {
            completedStats = completedStats.followedBy(it.stats)
            it.close()
        }
        pending = null
        active = false
        witness = null
        if (ownsSubresultantCache) subresultantCache.clear()
        cachedPreparedRoot = null
        closed = true
    }
}

@InternalKlauseApi
class PolynomialLpBounds(
    val lower: Map<Int, BigFraction> = emptyMap(),
    val upper: Map<Int, BigFraction> = emptyMap(),
    val infeasible: Boolean = false,
    val stopped: Boolean = false,
    val coreAtomIndices: IntArray? = null,
    val conflictCore: PolynomialConflictCore? = null,
) {
    fun withCore(core: PolynomialConflictCore): PolynomialLpBounds =
        PolynomialLpBounds(lower, upper, infeasible, stopped, coreAtomIndices, core)
}

@Suppress("LongParameterList")
private class PolynomialRetainedQuery(
    formula: PolynomialRealFormula,
    boolCount: Int,
    realCount: Int,
    params: QfNraParams,
    condition: PolynomialCondition,
    witness: QfNraAssignment?,
    collectConflictCore: Boolean = false,
    subresultantCache: ProjectionSubresultantCache? = null,
    existingRoot: PreparedPolynomialRoot? = null,
    skipUnconditionedRoot: Boolean = false,
    onPreparedRoot: ((PreparedPolynomialRoot) -> Unit)? = null,
    onUnconditionedRootDeclined: (() -> Unit)? = null,
) {
    private val work = QfNraWork(params)
    private var query: QfNraQuery? = null
    val stats: QfNraStats get() = query?.stats?.let { work.snapshot().followedBy(it) } ?: work.snapshot()
    private val preparation = sequence<QfNraResult?> {
        if (witness != null) {
            val arithmetic = PolynomialArithmetic(work, params.polynomialLimits)
            try {
                val compatible = arithmetic.execution.operation {
                    arithmetic.step()
                    var ok = true
                    for ((id, value) in condition.bools) {
                        arithmetic.step()
                        require(id in 0 until boolCount) { "conditioned Boolean id out of range" }
                        if (witness.boolValue(id) != value) ok = false
                    }
                    arithmetic.step()
                    ok
                }
                if (compatible) {
                    yield(QfNraResult.Satisfiable(witness, work.snapshot()))
                    return@sequence
                }
            } catch (_: PolynomialInterrupted) {
                yield(work.interrupted())
                return@sequence
            }
        }
        val hasFixed = condition.lower.any { (id, lo) -> condition.upper[id] == lo }
        val preparedRoot: PreparedPolynomialRoot? = existingRoot ?: if (skipUnconditionedRoot) {
            null
        } else {
            val arithmetic = PolynomialArithmetic(work, params.polynomialLimits).also {
                work.execution = it.execution
            }
            try {
                // When pins fix coordinates, keep unconditioned cache preparation optional and bounded so
                // expressions that collapse under fixed pins still fall through to fixed-aware normalization.
                if (hasFixed) {
                    val remaining = params.maximumWork?.let { (it - work.snapshot().workSpent).coerceAtLeast(0L) }
                    val allowance = minOf(
                        INITIAL_POLYNOMIAL_BOUND_WORK,
                        remaining?.div(4) ?: Long.MAX_VALUE,
                        work.admission.quotaAvailable?.div(4) ?: Long.MAX_VALUE,
                    )
                    val built = work.envelope(allowance) {
                        arithmetic.execution.operation {
                            formula.requireVariableCounts(boolCount, realCount, arithmetic::step)
                            PreparedPolynomialRoot(PolynomialFormula.normalize(formula, arithmetic))
                        }
                    }
                    if (built != null) {
                        onPreparedRoot?.invoke(built)
                    } else if (!work()) {
                        onUnconditionedRootDeclined?.invoke()
                    }
                    built
                } else {
                    arithmetic.execution.operation {
                        formula.requireVariableCounts(boolCount, realCount, arithmetic::step)
                        PreparedPolynomialRoot(PolynomialFormula.normalize(formula, arithmetic)).also {
                            onPreparedRoot?.invoke(it)
                        }
                    }
                }
            } catch (_: PolynomialInterrupted) {
                yield(work.interrupted())
                return@sequence
            } catch (stop: PolynomialResourceLimit) {
                if (hasFixed) {
                    onUnconditionedRootDeclined?.invoke()
                    null
                } else {
                    yield(QfNraResult.Unknown(QfNraReason.ResourceLimit, work.snapshot(), stop.resource))
                    return@sequence
                }
            } finally {
                arithmetic.execution.flush()
            }
        }
        val remaining = params.maximumWork?.let { (it - work.snapshot().workSpent).coerceAtLeast(0) }
        val native = QfNraQuery(
            formula, boolCount, realCount, params.copy(maximumWork = remaining), condition,
            sharedSubresultantCache = subresultantCache,
            preparedRoot = preparedRoot,
            collectConflictCore = collectConflictCore,
        )
        query = native
        while (true) {
            val result = native.next()
            yield(result?.withStats(stats))
            if (result != null) return@sequence
        }
    }.iterator()

    fun next(): QfNraResult? = preparation.next()

    fun close() = query?.close() ?: Unit
}
