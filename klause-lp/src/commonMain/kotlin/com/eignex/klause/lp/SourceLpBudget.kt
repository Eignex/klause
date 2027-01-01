package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.stats.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.rows.ExactRationalInequality
import kotlin.time.ComparableTimeMark
import kotlin.time.TimeSource.Monotonic

@InternalKlauseApi
class SourceLpSparseAdmission internal constructor(
    internal val budget: SourceLpBudget,
    val prepared: SparseSourceLp,
) : AutoCloseable {
    internal var closed = false
        private set
    override fun close() {
        closed = true
    }
}

@InternalKlauseApi
class SourceLpBudget(
    private val maxOperations: Int = Int.MAX_VALUE,
    private val solveContext: () -> LpFloatSolveContext = { LpFloatSolveContext.Production },
    private val onWork: (SourceLpWorkStats) -> Unit = {},
    val funding: SourceLpFunding? = null,
    val lpTuning: LpTuning = LpTuning.DEFAULT,
) {
    init {
        require(maxOperations >= 0) { "maxOperations must be >= 0" }
    }

    val context: LpFloatSolveContext get() = solveContext()
    val paused: Boolean get() = funding?.paused == true

    fun <T> withinHalfAllowance(block: () -> T): T {
        val granted = funding ?: return block()
        return granted.withinWorkAllowance(granted.availableWork / 2L, block)
    }

    // Funds work as it charges the token, and stops it when the funding pauses.
    fun metered(cancellation: ExecutionControl, onCharge: (Long) -> Unit = {}): ExecutionControl {
        val granted = funding ?: return cancellation
        val meter = WorkMeter { units ->
            cancellation.charge(units)
            granted.charge(units)
            onCharge(units)
        }
        return object : ExecutionControl(cancellation) {
            override val accounting: WorkMeter get() = meter
            override fun isCancelled(): Boolean = paused || cancellation()
        }
    }

    // An unbounded operation has no work limit of its own, so a stop for lack of work always leaves the funding paused.
    fun solveToken(cancellation: ExecutionControl): ExecutionControl {
        prepaid = 0L
        return metered(cancellation) { prepaid += minOf(it, Long.MAX_VALUE - prepaid) }
    }

    private var total = SourceLpWorkStats()
    private var unreported = SourceLpWorkStats()

    val operations: Int get() = total.operations.toInt()
    var operationDenied = false
        private set
    val reservedWork: Long get() = total.modeledWork
    val reservedAllocation: Long get() = total.modeledAllocation
    val measuredPreparationWork: Long get() = total.preparationWork
    val measuredFloatWork: Long get() = total.floatWork
    val measuredBoundCertificationWork: Long get() = total.boundCertificationWork

    private fun record(work: SourceLpWorkStats) {
        total = total.mergedWith(work)
        unreported = unreported.mergedWith(work)
    }

    // Work of the current solve that its token has already funded; the reports that follow include it.
    private var prepaid = 0L

    private fun fund(work: Long) {
        val covered = minOf(work, prepaid)
        prepaid -= covered
        funding?.charge(work - covered)
    }

    fun observe(
        preparation: Long = 0L,
        floatWork: Long = 0L,
        continuation: Long = 0L,
        refinement: Long = 0L,
        boundCertification: Long = 0L,
        conflictCertification: Long = 0L,
    ) {
        fund(preparation)
        fund(floatWork)
        fund(continuation)
        fund(refinement)
        fund(boundCertification)
        fund(conflictCertification)
        record(
            SourceLpWorkStats(
                preparationWork = preparation,
                floatWork = floatWork,
                continuationWork = continuation,
                refinementWork = refinement,
                boundCertificationWork = boundCertification,
                conflictCertificationWork = conflictCertification,
            ),
        )
        if (activeStart == null) publish()
    }

    private fun publish() {
        val delta = unreported
        unreported = SourceLpWorkStats()
        onWork(delta)
    }

    fun closeOwner(owner: AutoCloseable?) {
        val start = Monotonic.markNow()
        try {
            owner?.close()
        } finally {
            if (activeStart == null) {
                record(SourceLpWorkStats(activeNs = start.elapsedNow().inWholeNanoseconds))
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
        block: (ExecutionControl) -> T?,
    ): T? = runAdmitted(cancellation) {
        if (variables < 0) return null
        for (group in listOf(rows) + additional) {
            for (row in group) {
                if (cancellation()) return null
                cancellation.charge(row.columns.size.toLong() + 1L)
                if (row.columns.any { it !in 0 until variables }) return null
            }
        }
        if (cancellation()) return null
        block(cancellation)
    }

    fun <T> runSparse(
        cancellation: ExecutionControl,
        prepare: (ExecutionControl) -> SparseSourceLpPreparation,
        block: (SparseSourceLp, ExecutionControl) -> T?,
    ): T? = runAdmitted(cancellation) {
        val result = prepare(cancellation)
        record(SourceLpWorkStats(modeledWork = result.work, modeledAllocation = result.allocation))
        funding?.charge(0, result.allocation)
        observe(preparation = result.work)
        val prepared = result.prepared ?: return null
        if (cancellation() || funding?.exhausted == true) return null
        block(prepared, cancellation)
    }

    fun admitSparse(
        cancellation: ExecutionControl,
        prepare: (ExecutionControl) -> SparseSourceLpPreparation,
    ): SourceLpSparseAdmission? = runSparse(cancellation, prepare) { prepared, _ ->
        SourceLpSparseAdmission(this, prepared)
    }

    fun reserveSparseQuery(cancellation: ExecutionControl): Boolean =
        runAdmitted(cancellation) {
            if (cancellation()) return false
            true
        } == true

    fun <T> resumeSparse(
        admission: SourceLpSparseAdmission,
        cancellation: ExecutionControl,
        block: (SparseSourceLp, ExecutionControl) -> T?,
    ): T? {
        require(admission.budget === this)
        if (admission.closed) return null
        return runAdmitted(cancellation, admission) { block(admission.prepared, cancellation) }
    }

    private inline fun <T> runAdmitted(
        cancellation: ExecutionControl,
        resumed: SourceLpSparseAdmission? = null,
        block: () -> T?,
    ): T? {
        if (cancellation() || paused) return null
        if (resumed == null && operations >= maxOperations) {
            operationDenied = true
            return null
        }
        if (resumed == null) {
            record(SourceLpWorkStats(operations = 1L, modeledWork = SOURCE_LP_ADMISSION_WORK))
        }
        funding?.charge(SOURCE_LP_ADMISSION_WORK)
        val outermost = activeStart == null
        if (outermost) activeStart = Monotonic.markNow()
        val start = checkNotNull(activeStart)
        try {
            if (funding?.exhausted == true) return null
            return block().takeUnless { cancellation() || resumed?.closed == true }
        } finally {
            if (outermost) {
                record(SourceLpWorkStats(activeNs = start.elapsedNow().inWholeNanoseconds))
                activeStart = null
                publish()
            }
        }
    }
}
