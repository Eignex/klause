package com.eignex.klause.simplex.basis

internal enum class BasisBuildKind {
    REFACTORIZATION,
    REPAIR,
}

// A unit is one reported entry visit, pivot visit, candidate test, Schur update, or copied entry.
// It is deterministic implementation-relative work, not elapsed time or a backend-comparable total.
internal data class BasisPhaseWork(
    val attempts: Long = 0,
    val successes: Long = 0,
    val units: Long = 0,
    val declines: Long = attempts - successes,
) {
    fun mergedWith(other: BasisPhaseWork) = BasisPhaseWork(
        saturatedAdd(attempts, other.attempts),
        saturatedAdd(successes, other.successes),
        saturatedAdd(units, other.units),
        saturatedAdd(declines, other.declines),
    )
}

internal data class BasisBuildWork(
    val kind: BasisBuildKind,
    val successful: Boolean,
    val builds: Long,
    val orderingAttempts: Long,
    val reusedOrders: Long,
    val fallbacks: Long,
    val units: Long,
    val installedBuildUnits: Long?,
    val denseAttempts: Long = 0,
)

// Solve and update phases accumulate from the latest numerical build attempt. A build attempt resets the
// epoch even when it fails.
internal data class BasisWork(
    val build: BasisBuildWork? = null,
    val ftran: BasisPhaseWork = BasisPhaseWork(),
    val btran: BasisPhaseWork = BasisPhaseWork(),
    val update: BasisPhaseWork = BasisPhaseWork(),
) {
    val workSinceBuild: Long get() = saturatedAdd(saturatedAdd(ftran.units, btran.units), update.units)
}

// Monotonic owner-lifetime work is not reset by builds, retaining rejected operations and fallbacks.
internal data class BasisOperationWork(
    val refactorization: BasisPhaseWork = BasisPhaseWork(),
    val repair: BasisPhaseWork = BasisPhaseWork(),
    val ftran: BasisPhaseWork = BasisPhaseWork(),
    val btran: BasisPhaseWork = BasisPhaseWork(),
    val update: BasisPhaseWork = BasisPhaseWork(),
    val complete: Boolean = true,
) {
    fun mergedWith(other: BasisOperationWork) = BasisOperationWork(
        refactorization.mergedWith(other.refactorization),
        repair.mergedWith(other.repair),
        ftran.mergedWith(other.ftran),
        btran.mergedWith(other.btran),
        update.mergedWith(other.update),
        complete && other.complete,
    )

    val units: Long
        get() {
            var total = 0L
            total = saturatedAdd(total, refactorization.units)
            total = saturatedAdd(total, repair.units)
            total = saturatedAdd(total, ftran.units)
            total = saturatedAdd(total, btran.units)
            return saturatedAdd(total, update.units)
        }
    val saturated: Boolean
        get() = units == Long.MAX_VALUE ||
            refactorization.saturated || repair.saturated || ftran.saturated || btran.saturated || update.saturated
}

private val BasisPhaseWork.saturated: Boolean
    get() = attempts == Long.MAX_VALUE || successes == Long.MAX_VALUE ||
        declines == Long.MAX_VALUE || units == Long.MAX_VALUE

internal class BasisOperationMeter {
    private val phases = Array(BasisOperationKind.entries.size) { MutableBasisPhase() }
    private var complete = true

    fun attempt(kind: BasisOperationKind) = phases[kind.ordinal].attempt()

    fun success(kind: BasisOperationKind, units: Long) = phases[kind.ordinal].success(units)

    fun decline(kind: BasisOperationKind, units: Long) = phases[kind.ordinal].decline(units)

    fun declineUnknown(kind: BasisOperationKind, units: Long) {
        decline(kind, units)
        complete = false
    }

    fun snapshot(): BasisOperationWork = BasisOperationWork(
        phase(BasisOperationKind.REFACTORIZATION),
        phase(BasisOperationKind.REPAIR),
        phase(BasisOperationKind.FTRAN),
        phase(BasisOperationKind.BTRAN),
        phase(BasisOperationKind.UPDATE),
        complete,
    )

    private fun phase(kind: BasisOperationKind): BasisPhaseWork = phases[kind.ordinal].snapshot()
}

internal enum class BasisOperationKind {
    REFACTORIZATION,
    REPAIR,
    FTRAN,
    BTRAN,
    UPDATE,
}

private class MutableBasisPhase {
    private var attempts = 0L
    private var successes = 0L
    private var declines = 0L
    private var units = 0L

    // A solve changes one phase, but the before and after reports include all of them.
    private var report: BasisPhaseWork? = null

    fun attempt() {
        report = null
        attempts = saturatedAdd(attempts, 1)
    }

    fun success(units: Long) {
        report = null
        successes = saturatedAdd(successes, 1)
        this.units = saturatedAdd(this.units, units)
    }

    fun decline(units: Long) {
        report = null
        declines = saturatedAdd(declines, 1)
        this.units = saturatedAdd(this.units, units)
    }

    fun reset() {
        report = null
        attempts = 0
        successes = 0
        declines = 0
        units = 0
    }

    fun snapshot(): BasisPhaseWork = report ?: BasisPhaseWork(attempts, successes, units, declines).also { report = it }
}

internal class BasisWorkMeter {
    private var build: BasisBuildWork? = null
    private val ftran = MutableBasisPhase()
    private val btran = MutableBasisPhase()
    private val update = MutableBasisPhase()

    fun reset(build: BasisBuildWork?) {
        this.build = build
        ftran.reset()
        btran.reset()
        update.reset()
    }

    private fun solve(transpose: Boolean): MutableBasisPhase = if (transpose) btran else ftran

    fun solveAttempt(transpose: Boolean) = solve(transpose).attempt()

    fun solveSuccess(transpose: Boolean, units: Long) = solve(transpose).success(units)

    fun solveDecline(transpose: Boolean, units: Long) = solve(transpose).decline(units)

    fun updateAttempt() = update.attempt()

    fun updateSuccess(units: Long) = update.success(units)

    fun updateDecline(units: Long) = update.decline(units)

    fun snapshot(): BasisWork = BasisWork(build, ftran.snapshot(), btran.snapshot(), update.snapshot())
}

internal class BasisBuildAccumulator(private val kind: BasisBuildKind) {
    private var builds = 0L
    private var orderingAttempts = 0L
    private var reusedOrders = 0L
    private var fallbacks = 0L
    private var denseAttempts = 0L
    private var units = 0L

    fun add(report: LuBuildReport) {
        builds = saturatedAdd(builds, 1)
        if (report.dense || report.denseRejectedWork != null) denseAttempts = saturatedAdd(denseAttempts, 1)
        if (report.proposedOrder) orderingAttempts = saturatedAdd(orderingAttempts, 1)
        if (report.reusedOrder) reusedOrders = saturatedAdd(reusedOrders, 1)
        if (report.fallback) fallbacks = saturatedAdd(fallbacks, 1)
        units = saturatedAdd(units, report.units)
    }

    fun report(successful: Boolean, installed: LuBuildReport? = null): BasisBuildWork = BasisBuildWork(
        kind,
        successful,
        builds,
        orderingAttempts,
        reusedOrders,
        fallbacks,
        units,
        installed?.units,
        denseAttempts,
    )
}

internal val LuBuildWork.units: Long
    get() = saturatedAdd(
        saturatedAdd(inputEntries.toLong(), candidates),
        saturatedAdd(
            saturatedAdd(columnMaximumEntries, schurUpdates),
            saturatedAdd(factorEntries.toLong() * 2, denseEntryVisits),
        ),
    )

internal val BasisSolveWork.units: Long
    get() = saturatedAdd(
        saturatedAdd(first.units, second.units),
        saturatedAdd(transformEntries, outputSupport.toLong()),
    )

internal val TriangularSolveWork.units: Long
    get() = saturatedAdd(saturatedAdd(reachEntries, pivotVisits.toLong()), arithmeticEntries)

internal val ForrestTomlinWork.units: Long
    get() = saturatedAdd(saturatedAdd(columnProducts, rowProducts), saturatedAdd(copiedEntries, clearedSlices))

internal fun saturatedAdd(left: Long, right: Long): Long {
    require(left >= 0 && right >= 0)
    return com.eignex.util.numbers.saturatedAdd(left, right)
}
