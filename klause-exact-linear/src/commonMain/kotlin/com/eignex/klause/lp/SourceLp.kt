package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.inequalityLpModel
import com.eignex.klause.lp.engine.refinementCache
import com.eignex.klause.lp.engine.solve
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MutableExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class SourceLp(
    private val inputRows: List<ExactRationalInequality>,
    private val variables: Int,
    private val budget: SourceLpBudget,
    private val columnBounds: (Int) -> ExactLpBounds = { ExactLpBounds() },
) : AutoCloseable {
    private var frozenRows: List<ExactRationalInequality>? = null
    private val rows: List<ExactRationalInequality> get() = checkNotNull(frozenRows)
    private var owner: LpScopedSolver? = null
    private val ownerToken = MutableExecutionControl()
    private val definitions = LinkedHashMap<List<Pair<Int, BigFraction>>, Int>()
    private val definitionRows = ArrayList<ExactRationalInequality>()
    private var installedRhs: List<BigFraction>? = null
    private var witness = 0L
    private var recordedPreparation = 0L
    private val observer = object : LpCertificationObserver {
        override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) = Unit
        override fun observeExactInput(accepted: Boolean) = Unit
        override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
        override fun observeContinuation(metrics: ExactContinuationMetrics) {
            budget.observe(continuation = metrics.work)
        }
    }
    private var failed = false
    private var closed = false

    @Suppress("TooGenericExceptionCaught")
    fun solve(
        cancellation: ExecutionControl,
        activity: Int? = null,
        rhs: List<BigFraction>? = null,
        branches: List<ExactRationalInequality> = emptyList(),
    ): CertifiedLpResult? {
        if (failed || closed) return null
        val admittedRows = frozenRows ?: inputRows
        require(activity == null || activity in admittedRows.indices)
        require(rhs == null || rhs.size == admittedRows.size)
        require(rhs == null || (branches.isEmpty() && definitions.isEmpty()))
        try {
            return budget.run(
                admittedRows,
                variables,
                cancellation,
                listOf(definitionRows, branches),
            ) { admitted ->
                val token = budget.solveToken(admitted)
                ownerToken.delegate = token
                if (token()) return@run null
                if (frozenRows == null) {
                    frozenRows = admittedRows.map {
                        ExactRationalInequality(it.columns.copyOf(), it.coefficients.toList(), it.rhs, it.strict)
                    }
                }
                val requestedRhs = rhs?.toList() ?: rows.map { it.rhs }
                val currentRows = rows.mapIndexed { i, row ->
                    ExactRationalInequality(row.columns, row.coefficients, requestedRhs[i], row.strict)
                }
                val current = owner ?: LpScopedSolver(
                    LpExactState(model(token) ?: return@run null),
                    ownerToken,
                    context = budget.context,
                    iterationLimit = 0,
                    workLimit = 0L,
                    maxRetainedRows = Int.MAX_VALUE,
                ).also {
                    owner = it
                    installedRhs = rows.map { row -> row.rhs }
                }
                if (installedRhs != requestedRhs) {
                    if (definitions.isNotEmpty()) return@run null
                    if (!current.resetRoot(
                            LpExactState(current.state.baseModel.copy(rhs = requestedRhs.map(ExactLpNumber::of))),
                            token,
                        )
                    ) {
                        return@run null
                    }
                    installedRhs = requestedRhs
                }
                for (row in branches) {
                    if (row.columns.size == 1 && !row.coefficients.single().isZero) continue
                    val terms = row.columns.indices.map { row.columns[it] to row.coefficients[it] }
                    if (terms in definitions) continue
                    val column = current.state.model.numVars
                    val appended = budget.run(
                        rows,
                        variables,
                        token,
                        listOf(definitionRows, listOf(row)),
                    ) { appendToken ->
                        current.append(
                            LpScopedRow(
                                current.state.rows.entries().maxOfOrNull { it.id }?.plus(1L) ?: 0L,
                                ExactLpRowTerms.generate(terms.size, { terms[it].first }) {
                                    ExactLpNumber.of(terms[it].second)
                                },
                                ExactLpNumber.of(0L),
                                ExactLpColumn(ExactLpBounds(), integral = false),
                            ),
                            false,
                            appendToken,
                        )
                    }
                    if (appended != true) return@run null
                    definitions[terms] = column
                    definitionRows += ExactRationalInequality(
                        row.columns.copyOf(),
                        row.coefficients.toList(),
                        BigFraction.ZERO,
                    )
                }
                val objective = ExactLpObjective(
                    List(current.state.model.numVars) { j ->
                        ExactLpNumber.of(if (activity != null && j == variables + activity) -1L else 0L)
                    },
                    ExactLpNumber.of(activity?.let { currentRows[it].rhs } ?: BigFraction.ZERO),
                )
                if (!current.replaceObjective(objective, token)) return@run null
                if (branches.isNotEmpty() && !current.push(token)) return@run null
                AutoCloseable {
                    if (branches.isNotEmpty() && !current.pop(0, ExecutionControl.Never)) failed = true
                }.use {
                    val assertions = ArrayList<LpBoundAssertion>(branches.size)
                    for (row in branches) {
                        val singleton = row.columns.size == 1 && !row.coefficients.single().isZero
                        val column = if (singleton) {
                            row.columns.single()
                        } else {
                            definitions.getValue(
                                row.columns.indices.map { row.columns[it] to row.coefficients[it] },
                            )
                        }
                        val side = if (singleton) {
                            row.rhs * row.coefficients.single().reciprocal()
                        } else {
                            row.rhs.negated()
                        }
                        assertions += LpBoundAssertion(
                            column,
                            singleton && row.coefficients.single() > BigFraction.ZERO,
                            ExactLpSide(ExactLpNumber.of(side), row.strict),
                            witness++,
                            current.state.depth,
                        )
                    }
                    if (current.assertBounds(assertions, token) is LpBoundBatchResult.Declined) return@run null
                    val refinementBefore = current.refinementCache.work
                    val solved = try {
                        current.solve(token = token, observer = observer,
                            claim = if (activity == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM)
                    } finally {
                        budget.observe(
                            floatWork = current.lastMetrics.workOps,
                            refinement = (current.refinementCache.work - refinementBefore).coerceAtLeast(0L),
                        )
                    }
                    val result = solved ?: return@run null
                    val point = result.exactPrimal?.take(variables)
                    if (point != null && (
                            !point.satisfiesSourceRows(currentRows, token) ||
                                !point.satisfiesSourceRows(branches, token)
                            )
                    ) {
                        return@run null
                    }
                    result
                }
            }.also { if (it == null) failed = true }
        } catch (failure: Throwable) {
            failed = true
            failure.suppressing { close() }
            throw failure
        } finally {
            recordPreparation()
        }
    }

    private fun recordPreparation() {
        val preparation = owner?.metrics?.preparationWork ?: return
        budget.observe(preparation = (preparation - recordedPreparation).coerceAtLeast(0L))
        recordedPreparation = preparation
    }

    private fun model(token: ExecutionControl): ExactLpModel? = inequalityLpModel(
        rows,
        List(variables) { ExactLpColumn(columnBounds(it), integral = false) },
        ExactLpObjective(List(variables + rows.size) { ExactLpNumber.of(0L) }),
        token,
    )

    override fun close() {
        if (closed) return
        closed = true
        recordPreparation()
        val current = owner
        owner = null
        budget.closeOwner(current)
    }
}

internal fun List<BigFraction>.satisfiesSourceRows(
    rows: List<ExactRationalInequality>,
    cancellation: ExecutionControl = ExecutionControl.Never,
    closure: Boolean = false,
    direction: Boolean = false,
): Boolean = rows.all { row ->
    if (cancellation()) return@all false
    var value = BigFraction.ZERO
    for (i in row.columns.indices) {
        if (cancellation()) return@all false
        val term = this[row.columns[i]] * row.coefficients[i]
        if (cancellation.accounting != null) cancellation.charge(1L + (term.maxBitLength() / 64L))
        value += term
    }
    when {
        direction -> value <= BigFraction.ZERO
        row.strict && !closure -> value < row.rhs
        else -> value <= row.rhs
    }
}

internal fun sourceEqualityRows(
    rows: List<ExactRationalInequality>,
    variables: Int,
    budget: SourceLpBudget,
    cancellation: ExecutionControl,
): List<ExactRationalInequality>? = budget.run(rows, variables, cancellation) { token ->
    val paired = pairedSourceLowerBounds(rows, token) ?: return@run null
    val selected = BooleanArray(rows.size)
    for (index in rows.indices) {
        if (token()) return@run null
        if (paired.lower[index] != rows[index].rhs) continue
        selected[index] = true
        paired.opposite[index].takeIf { it >= 0 }?.let { selected[it] = true }
    }
    rows.filterIndexed { index, _ -> selected[index] }
}

internal class SourcePairedBounds(val lower: List<BigFraction?>, val opposite: IntArray)

internal fun pairedSourceLowerBounds(
    rows: List<ExactRationalInequality>,
    token: ExecutionControl,
): SourcePairedBounds? {
    val scales = rows.map { row ->
        if (token()) return null
        row.coefficients.firstOrNull { !it.isZero }?.abs()
    }
    val directions = rows.mapIndexed { index, row ->
        if (token()) return null
        val inverse = scales[index]?.reciprocal() ?: BigFraction.ONE
        row.columns.indices.filter { !row.coefficients[it].isZero }.map {
            row.columns[it] to row.coefficients[it] * inverse
        }
    }
    val upperByDirection = HashMap<List<Pair<Int, BigFraction>>, Pair<BigFraction, Int>>()
    for (index in rows.indices) {
        if (token()) return null
        val upper = rows[index].rhs * (scales[index]?.reciprocal() ?: BigFraction.ONE)
        val key = directions[index]
        val previous = upperByDirection[key]
        if (previous == null || upper < previous.first) upperByDirection[key] = upper to index
    }
    val oppositeRows = IntArray(rows.size) { -1 }
    val lower = rows.indices.map { index ->
        if (token()) return null
        if (scales[index] == null) {
            BigFraction.ZERO
        } else {
            val opposite = directions[index].map { it.first to it.second.negated() }
            upperByDirection[opposite]?.let {
                oppositeRows[index] = it.second
                it.first.negated() * checkNotNull(scales[index])
            }
        }
    }
    return SourcePairedBounds(lower, oppositeRows)
}

// Whether the cone of some rows holds a direction along which an objective strictly decreases.
@InternalKlauseApi
sealed interface DescendingDirection {
    @InternalKlauseApi
    data class Found(val direction: List<BigFraction>) : DescendingDirection

    @InternalKlauseApi
    data object None : DescendingDirection
}

// Null when undecided.
internal fun sourceDescendingDirection(
    rows: List<ExactRationalInequality>,
    activity: ExactRationalInequality,
    variables: Int,
    cancellation: ExecutionControl,
    budget: SourceLpBudget,
): DescendingDirection? {
    return budget.run(rows, variables, cancellation, additional = listOf(listOf(activity))) { token ->
        val homogeneous = (rows + activity).map {
            ExactRationalInequality(
                it.columns,
                it.coefficients,
                BigFraction.ZERO,
            )
        }
        SourceLp(homogeneous, variables, budget, { UNIT_BOX }).use { cone ->
            val result = cone.solve(token, activity = rows.size) ?: return@run null
            if (result.witness?.objective?.let { it < BigFraction.ZERO } == true) {
                return@run result.exactPrimal?.let { DescendingDirection.Found(it.take(variables)) }
            }
            DescendingDirection.None.takeIf { result.lowerBound?.let { it >= BigFraction.ZERO } == true }
        }
    }
}

internal fun closeSourceLpOwners(owners: List<AutoCloseable>) = owners.runAll { it.close() }

private val UNIT_BOX = ExactLpBounds(
    ExactLpSide(ExactLpNumber.of(-1L)),
    ExactLpSide(ExactLpNumber.of(1L)),
)
