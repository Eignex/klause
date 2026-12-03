package com.eignex.klause.lp

import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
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
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.simplex.exact.ExactDoubleBoundedRow
import com.eignex.klause.simplex.exact.ExactDoubleBoundedSplit
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.result.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.nanoseconds
import kotlin.time.TimeSource.Monotonic

internal data class SourceLpInput(
    val rows: List<ExactRationalInequality>,
    val variables: Int,
    val rhs: List<BigFraction>,
)

internal class SourceLpSparseAdmission internal constructor(
    internal val budget: SourceLpBudget,
    val prepared: SparseSourceLp,
) : AutoCloseable {
    internal var closed = false
        private set
    override fun close() {
        closed = true
    }
}

internal class SourceLpBudget(
    private val maxOperations: Int = 256,
    // Unset by default: operation count and each operation's work and pivot limits bound the work, and only a caller
    // that asks for one gets a clock cap.
    private val maxActiveNanos: Long? = null,
    private val solveContext: () -> LpSolveContext = { LpSolveContext.Production },
    private val onWork: (SourceLpWorkStats) -> Unit = {},
    val onBasisVerification: ((ExactBasisMetrics) -> Unit)? = null,
    val funding: SourceLpFunding? = null,
) {
    val context: LpSolveContext get() = solveContext()
    private var finishingExactQuery = false
    val paused: Boolean get() = if (finishingExactQuery) funding?.exhausted == true else funding?.paused == true

    fun <T> finishExactQuery(block: () -> T): T {
        check(!finishingExactQuery)
        finishingExactQuery = true
        return try {
            block()
        } finally {
            finishingExactQuery = false
        }
    }

    var operations: Int = 0
        private set
    var operationDenied = false
        private set
    var reservedWork: Long = 0L
        private set
    var reservedAllocation: Long = 0L
        private set
    var activeNanos: Long = 0L
        private set

    var measuredPreparationWork: Long = 0L
        private set
    var measuredFloatWork: Long = 0L
        private set
    var measuredContinuationWork: Long = 0L
        private set
    var measuredRefinementWork: Long = 0L
        private set
    var measuredBoundCertificationWork: Long = 0L
        private set
    var measuredConflictCertificationWork: Long = 0L
        private set

    private var reported = SourceLpWorkStats()
    private var boundMeasurements = false

    private class WorkMeasurementExhausted : RuntimeException()

    fun <T> withinChargedWorkAllowance(work: Long, block: () -> T): T? {
        val enclosing = boundMeasurements
        boundMeasurements = true
        return try {
            checkNotNull(funding).withinWorkAllowance(work, block)
        } catch (_: WorkMeasurementExhausted) {
            null
        } finally {
            boundMeasurements = enclosing
        }
    }

    fun observe(
        preparation: Long = 0L,
        floatWork: Long = 0L,
        continuation: Long = 0L,
        refinement: Long = 0L,
        boundCertification: Long = 0L,
        conflictCertification: Long = 0L,
    ) {
        if (boundMeasurements) {
            var remaining = checkNotNull(funding).availableWork
            var declined = false
            fun pay(requested: Long): Long {
                val paid = minOf(requested, remaining)
                remaining -= paid
                if (paid < requested) declined = true
                return paid
            }
            recordWork(pay(preparation), pay(floatWork), pay(continuation), pay(refinement),
                pay(boundCertification), pay(conflictCertification))
            if (declined) throw WorkMeasurementExhausted()
        } else recordWork(preparation, floatWork, continuation, refinement, boundCertification, conflictCertification)
    }

    private fun recordWork(preparation: Long, floatWork: Long, continuation: Long, refinement: Long,
        boundCertification: Long, conflictCertification: Long) {
        funding?.charge(preparation)
        funding?.charge(floatWork)
        funding?.charge(continuation)
        funding?.charge(refinement)
        funding?.charge(boundCertification)
        funding?.charge(conflictCertification)
        measuredPreparationWork += minOf(preparation, Long.MAX_VALUE - measuredPreparationWork)
        measuredFloatWork += minOf(floatWork, Long.MAX_VALUE - measuredFloatWork)
        measuredContinuationWork += minOf(continuation, Long.MAX_VALUE - measuredContinuationWork)
        measuredRefinementWork += minOf(refinement, Long.MAX_VALUE - measuredRefinementWork)
        measuredBoundCertificationWork += minOf(boundCertification, Long.MAX_VALUE - measuredBoundCertificationWork)
        measuredConflictCertificationWork += minOf(conflictCertification,
            Long.MAX_VALUE - measuredConflictCertificationWork)
        if (activeStart == null) publish()
    }

    private fun publish() {
        val current = SourceLpWorkStats(
            operations.toLong(),
            reservedWork,
            reservedAllocation,
            activeNanos,
            measuredPreparationWork,
            measuredFloatWork,
            measuredContinuationWork,
            measuredRefinementWork,
            measuredBoundCertificationWork,
            measuredConflictCertificationWork,
        )
        val previous = reported
        reported = current
        val delta = SourceLpWorkStats(
            current.operations - previous.operations,
            current.modeledWork - previous.modeledWork,
            current.modeledAllocation - previous.modeledAllocation,
            current.activeNs - previous.activeNs,
            current.preparationWork - previous.preparationWork,
            current.floatWork - previous.floatWork,
            current.continuationWork - previous.continuationWork,
            current.refinementWork - previous.refinementWork,
            current.boundCertificationWork - previous.boundCertificationWork,
            current.conflictCertificationWork - previous.conflictCertificationWork,
        )
        onWork(delta)
    }

    fun closeOwner(owner: AutoCloseable?) {
        val start = Monotonic.markNow()
        try {
            owner?.close()
        } finally {
            if (activeStart == null) {
                activeNanos += minOf(
                    start.elapsedNow().inWholeNanoseconds,
                    Long.MAX_VALUE - activeNanos,
                )
                publish()
            }
        }
    }

    private var activeStart: ComparableTimeMark? = null

    fun <T> run(
        rows: List<ExactRationalInequality>,
        variables: Int,
        cancellation: ExecutionControl,
        additional: List<List<ExactRationalInequality>> = emptyList(),
        rhs: List<BigFraction> = emptyList(),
        block: (ExecutionControl) -> T?,
    ): T? = runAdmitted(rows, variables, cancellation, additional, rhs, false, block)

    fun <T> runPairing(
        rows: List<ExactRationalInequality>,
        variables: Int,
        cancellation: ExecutionControl,
        block: (ExecutionControl) -> T?,
    ): T? = runAdmitted(rows, variables, cancellation, emptyList(), emptyList(), true, block)

    fun <T> runPrepared(
        cancellation: ExecutionControl,
        prepare: (ExecutionControl) -> SourceLpInput?,
        onDecline: (String) -> Unit = {},
        block: (ExecutionControl) -> T?,
    ): T? = runAdmitted(emptyList(), 0, cancellation, emptyList(), emptyList(), false, block, prepare,
        onDecline = onDecline)

    fun <T> runSparse(
        cancellation: ExecutionControl,
        prepare: (ExecutionControl) -> SparseSourceLpPreparation,
        block: (SparseSourceLp, ExecutionControl) -> T?,
    ): T? {
        var prepared: SparseSourceLp? = null
        return runAdmitted(
            emptyList(), 0, cancellation, emptyList(), emptyList(), false,
            block = { token -> prepared?.let { block(it, token) } },
            sparse = { token -> prepare(token).also { prepared = it.prepared } },
        )
    }

    fun admitSparse(
        cancellation: ExecutionControl,
        prepare: (ExecutionControl) -> SparseSourceLpPreparation,
    ): SourceLpSparseAdmission? = runSparse(cancellation, prepare) { prepared, _ ->
        SourceLpSparseAdmission(this, prepared)
    }

    fun admitSparse(prepared: SparseSourceLp, cancellation: ExecutionControl): SourceLpSparseAdmission? =
        admitSparse(cancellation) {
            SparseSourceLpPreparation(prepared, null, SparseSourceLpMetrics(0L, 0L, 0L, 0L, 0L))
        }

    fun <T> resumeSparse(
        admission: SourceLpSparseAdmission,
        cancellation: ExecutionControl,
        block: (SparseSourceLp, ExecutionControl) -> T?,
    ): T? {
        require(admission.budget === this)
        if (admission.closed) return null
        return runAdmitted(emptyList(), 0, cancellation, emptyList(), emptyList(), false,
            block = { token -> block(admission.prepared, token) }, resumed = admission)
    }

    fun admitsDimensions(variables: Int, rows: Long): Boolean =
        variables >= 0 && rows >= 0L && variables.toLong() + rows <= 128L

    private fun <T> runAdmitted(
        rows: List<ExactRationalInequality>,
        variables: Int,
        cancellation: ExecutionControl,
        additional: List<List<ExactRationalInequality>>,
        rhs: List<BigFraction>,
        pairing: Boolean,
        block: (ExecutionControl) -> T?,
        prepare: ((ExecutionControl) -> SourceLpInput?)? = null,
        sparse: ((ExecutionControl) -> SparseSourceLpPreparation)? = null,
        resumed: SourceLpSparseAdmission? = null,
        onDecline: (String) -> Unit = {},
    ): T? {
        val activeCap = maxActiveNanos
        if (cancellation() || paused) return null
        if (boundMeasurements && checkNotNull(funding).availableWork < 1024L) return null
        if (resumed == null && operations >= maxOperations) {
            operationDenied = true
            return null
        }
        if (activeCap != null && activeNanos >= activeCap) return null
        if (resumed == null) {
            operations++
            reservedWork += minOf(1024L, Long.MAX_VALUE - reservedWork)
        }
        funding?.charge(1024L)
        val outermost = activeStart == null
        if (outermost) activeStart = Monotonic.markNow()
        val start = checkNotNull(activeStart)
        val token = if (activeCap == null) {
            cancellation
        } else {
            // A requested cap is a deadline, so a phase handed this token can budget a share of the time left.
            cancellation or ExecutionControl.until(start + (activeCap - activeNanos).nanoseconds)
        }
        try {
            if (funding?.exhausted == true) return null
            if (resumed != null) return block(token).takeUnless { token() || resumed.closed }
            if (sparse != null) {
                val preparation = sparse(token)
                reservedWork += minOf(preparation.metrics.work, Long.MAX_VALUE - reservedWork)
                reservedAllocation += minOf(preparation.metrics.allocation, Long.MAX_VALUE - reservedAllocation)
                funding?.charge(0, preparation.metrics.allocation)
                observe(preparation = preparation.metrics.work)
                if (preparation.prepared == null || token() || funding?.exhausted == true) return null
                return block(token).takeUnless { token() }
            }
            val prepared = prepare?.invoke(token)
            if (prepare != null && (prepared == null || token() || funding?.exhausted == true)) return null
            val admittedVariables = prepared?.variables ?: variables
            val admittedRhs = prepared?.rhs ?: rhs
            val groups = listOf(prepared?.rows ?: rows) + additional
            val rowCount = groups.sumOf { it.size.toLong() }
            if (!admitsDimensions(admittedVariables, rowCount) || admittedRhs.size > 128) {
                onDecline("Dimension")
                return null
            }
            var entries = 0L
            var bits = 0L
            fun admit(number: BigFraction): Boolean {
                if (token()) return false
                val numerator = number.num.magnitudeBitLength()
                val denominator = number.den.magnitudeBitLength()
                if (numerator > 4096 || denominator > 4096) {
                    onDecline("ScalarWidth")
                    return false
                }
                bits += numerator.toLong() + denominator
                return (bits <= 8192L).also { if (!it) onDecline("InputBits") }
            }
            for (group in groups) {
                for (row in group) {
                    if (token()) return null
                    entries += row.columns.size
                    if (entries > 512L) {
                        onDecline("Entries")
                        return null
                    }
                    if (row.columns.any { it !in 0 until admittedVariables }) return null
                    if (!admit(row.rhs) || row.coefficients.any { !admit(it) }) return null
                }
            }
            if (admittedRhs.any { !admit(it) }) return null
            // Hadamard's inequality: a minor of the scaled rows has at most their bits plus log2(n)/2 per row, so this
            // bounds every exact basis intermediate without charging a fixed width per row.
            val dimension = admittedVariables + rowCount
            val width = if (pairing) {
                4L * bits + 64L
            } else {
                bits + dimension * (Long.SIZE_BITS - dimension.countLeadingZeroBits()) + 64L
            }
            val visits = 32L * if (pairing) {
                entries + rowCount * entries + rowCount * rowCount + admittedVariables + 1L
            } else {
                entries + admittedVariables + rowCount * 2L + 1L
            }
            val words = (width + 63L) / 64L
            val work = (if (pairing) 0L else 400_000_000L) + visits * words * words
            val allocation = (if (pairing) 0L else 1_073_741_824L) + visits * (64L + 16L * width)
            if (work > 1_000_000_000_000L) {
                onDecline("WorkReservation")
                return null
            }
            if (allocation > 2_147_483_648L) {
                onDecline("AllocationReservation")
                return null
            }
            reservedWork += minOf(work, Long.MAX_VALUE - reservedWork)
            reservedAllocation += minOf(allocation, Long.MAX_VALUE - reservedAllocation)
            return block(token).takeUnless { token() }
        } finally {
            if (outermost) {
                activeNanos += minOf(start.elapsedNow().inWholeNanoseconds, Long.MAX_VALUE - activeNanos)
                activeStart = null
                publish()
            }
        }
    }
}

internal class SourceLp(
    private val inputRows: List<ExactRationalInequality>,
    private val variables: Int,
    private val budget: SourceLpBudget,
    private val cone: Boolean = false,
) : AutoCloseable {
    private var frozenRows: List<ExactRationalInequality>? = null
    private val rows: List<ExactRationalInequality> get() = checkNotNull(frozenRows)
    private var owner: LpScopedSolver? = null
    private var currentToken = ExecutionControl.Never
    private val definitions = LinkedHashMap<List<Pair<Int, BigFraction>>, Int>()
    private val definitionRows = ArrayList<ExactRationalInequality>()
    private var installedRhs: List<BigFraction>? = null
    private var witness = 0L
    private var recordedPreparation = 0L
    private val observer = object : LpCertificationObserver {
        override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) = Unit
        override fun observeExactInput(accepted: Boolean) = Unit
        override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
        override fun observeBasisVerification(metrics: ExactBasisMetrics) {
            budget.onBasisVerification?.invoke(metrics)
        }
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
                rhs ?: emptyList(),
            ) { token ->
                currentToken = token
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
                    LpExactState(model()),
                    cancelledWhen({ currentToken.deadline() }) { currentToken() },
                    context = budget.context,
                    iterationLimit = 1024,
                    workLimit = 2_000_000L,
                    maxRetainedRows = 128,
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
                    if (current.state.model.numVars >= 128) return@run null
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
                                terms.map { it.first to ExactLpNumber.of(it.second) },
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
                        if (!listOf(side).admittedSourcePoint()) return@run null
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
                            !point.admittedSourcePoint() || !point.satisfiesSourceRows(currentRows, token) ||
                                !point.satisfiesSourceRows(branches, token)
                            )
                    ) {
                        return@run null
                    }
                    if (result.lowerBound?.let { !listOf(it).admittedSourcePoint() } == true) return@run null
                    result
                }
            }.also { if (it == null) failed = true }
        } catch (failure: Throwable) {
            failed = true
            try {
                close()
            } catch (cleanup: Throwable) {
                failure.addSuppressed(cleanup)
            }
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

    private fun model(): ExactLpModel {
        val zero = ExactLpNumber.of(0L)
        val columns = List(variables) { column ->
            rows.mapIndexedNotNull { index, row ->
                row.columns.indexOf(column).takeIf { it >= 0 }?.let {
                    ExactLpEntry(index, ExactLpNumber.of(row.coefficients[it]))
                }
            }
        }
        return ExactLpModel(
            columns,
            rows.map { ExactLpNumber.of(it.rhs) },
            List(variables) {
                ExactLpColumn(
                    if (cone) {
                        ExactLpBounds(
                            ExactLpSide(ExactLpNumber.of(-1L)),
                            ExactLpSide(ExactLpNumber.of(1L)),
                        )
                    } else {
                        ExactLpBounds()
                    },
                    integral = false,
                )
            } + rows.map { ExactLpColumn(ExactLpBounds(ExactLpSide(zero, it.strict)), integral = false) },
            rows.map { ExactLpRow(strict = it.strict) },
            ExactLpObjective(List(variables + rows.size) { zero }),
        )
    }

    override fun close() {
        if (closed) return
        closed = true
        recordPreparation()
        val current = owner
        owner = null
        budget.closeOwner(current)
    }
}

internal fun BigFraction.admittedSourceScalar(): Boolean =
    num.magnitudeBitLength() <= 4096 && den.magnitudeBitLength() <= 4096

internal fun List<BigFraction>.admittedSourcePoint(): Boolean = all { it.admittedSourceScalar() }

internal fun List<BigFraction>.satisfiesSourceRows(
    rows: List<ExactRationalInequality>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Boolean = rows.all { row ->
    if (cancellation()) return@all false
    var value = BigFraction.ZERO
    for (i in row.columns.indices) {
        if (cancellation()) return@all false
        value += this[row.columns[i]] * row.coefficients[i]
    }
    if (row.strict) value < row.rhs else value <= row.rhs
}

internal fun sourceEqualityRows(
    rows: List<ExactRationalInequality>,
    variables: Int,
    budget: SourceLpBudget,
    cancellation: ExecutionControl,
): List<ExactRationalInequality>? = budget.runPairing(rows, variables, cancellation) { token ->
    val paired = pairedSourceLowerBounds(rows, token) ?: return@runPairing null
    val selected = BooleanArray(rows.size)
    for (index in rows.indices) {
        if (token()) return@runPairing null
        if (paired.lower[index] != rows[index].rhs) continue
        selected[index] = true
        paired.opposite[index].takeIf { it >= 0 }?.let { selected[it] = true }
    }
    rows.filterIndexed { index, _ -> selected[index] }
}

private class SourcePairedBounds(val lower: List<BigFraction?>, val opposite: IntArray)

private fun pairedSourceLowerBounds(rows: List<ExactRationalInequality>, token: ExecutionControl): SourcePairedBounds? {
    val scales = rows.map { row ->
        if (token()) return null
        row.coefficients.firstOrNull { !it.isZero }?.let { if (it < BigFraction.ZERO) it.negated() else it }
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

internal fun sourceDoubleBoundedSplit(
    rows: List<ExactRationalInequality>,
    variables: Int,
    budget: SourceLpBudget,
    cancellation: ExecutionControl,
): ExactDoubleBoundedSplit {
    return budget.run(rows, variables, cancellation) { token ->
        val pairedLower = pairedSourceLowerBounds(rows, token) ?: return@run ExactDoubleBoundedSplit.Unknown
        val homogeneous = rows.map { ExactRationalInequality(it.columns, it.coefficients, BigFraction.ZERO) }
        SourceLp(homogeneous, variables, budget, cone = true).use { cone ->
            SourceLp(rows, variables, budget).use { source ->
                val bounded = ArrayList<ExactDoubleBoundedRow>()
                val unbounded = ArrayList<Int>()
                for (index in rows.indices) {
                    if (token()) return@run ExactDoubleBoundedSplit.Unknown
                    val impliedLower = pairedLower.lower[index]
                    if (impliedLower != null) {
                        if (impliedLower > rows[index].rhs) return@run ExactDoubleBoundedSplit.Unknown
                        bounded += ExactDoubleBoundedRow(index, rows[index], impliedLower)
                        continue
                    }
                    val direction = cone.solve(token, activity = index) ?: return@run ExactDoubleBoundedSplit.Unknown
                    val activity = direction.witness?.objective
                    if (activity != null && activity < BigFraction.ZERO) {
                        unbounded += index
                        continue
                    }
                    if (direction.lowerBound?.let { it >= BigFraction.ZERO } !=
                        true
                    ) {
                        return@run ExactDoubleBoundedSplit.Unknown
                    }
                    val result = source.solve(token, activity = index) ?: return@run ExactDoubleBoundedSplit.Unknown
                    if (result.verdict == LpVerdict.INFEASIBLE) return@run ExactDoubleBoundedSplit.Infeasible
                    val lower = result.lowerBound ?: return@run ExactDoubleBoundedSplit.Unknown
                    if (lower > rows[index].rhs) return@run ExactDoubleBoundedSplit.Unknown
                    bounded += ExactDoubleBoundedRow(index, rows[index], lower)
                }
                ExactDoubleBoundedSplit.Split(bounded, unbounded)
            }
        }
    } ?: ExactDoubleBoundedSplit.Unknown
}

internal fun sourceDescendingDirection(
    rows: List<ExactRationalInequality>,
    activity: ExactRationalInequality,
    variables: Int,
    cancellation: ExecutionControl,
    budget: SourceLpBudget,
): Boolean? {
    return budget.run(rows, variables, cancellation, additional = listOf(listOf(activity))) { token ->
        val homogeneous = (rows + activity).map {
            ExactRationalInequality(
                it.columns,
                it.coefficients,
                BigFraction.ZERO,
            )
        }
        SourceLp(homogeneous, variables, budget, cone = true).use { cone ->
            val result = cone.solve(token, activity = rows.size) ?: return@run null
            if (result.witness?.objective?.let { it < BigFraction.ZERO } == true) return@run true
            false.takeIf { result.lowerBound?.let { it >= BigFraction.ZERO } == true }
        }
    }
}

@Suppress("TooGenericExceptionCaught")
internal fun closeSourceLpOwners(owners: List<AutoCloseable>) {
    var primary: Throwable? = null
    for (owner in owners) {
        try {
            owner.close()
        } catch (failure: Throwable) {
            if (primary == null) primary = failure else primary.addSuppressed(failure)
        }
    }
    primary?.let { throw it }
}
