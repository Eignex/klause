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
    private var receipt: BasisOperationWork? = null

    fun attempt(kind: BasisOperationKind) {
        phases[kind.ordinal].attempt()
        receipt = null
    }

    fun success(kind: BasisOperationKind, units: Long) {
        phases[kind.ordinal].success(units)
        receipt = null
    }

    fun decline(kind: BasisOperationKind, units: Long) {
        phases[kind.ordinal].decline(units)
        receipt = null
    }

    fun declineUnknown(kind: BasisOperationKind, units: Long) {
        decline(kind, units)
        complete = false
    }

    fun snapshot(): BasisOperationWork = receipt ?: BasisOperationWork(
        phase(BasisOperationKind.REFACTORIZATION),
        phase(BasisOperationKind.REPAIR),
        phase(BasisOperationKind.FTRAN),
        phase(BasisOperationKind.BTRAN),
        phase(BasisOperationKind.UPDATE),
        complete,
    ).also { receipt = it }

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
    private var receipt: BasisPhaseWork? = null

    fun attempt() {
        attempts = saturatedAdd(attempts, 1)
        receipt = null
    }

    fun success(spent: Long) {
        successes = saturatedAdd(successes, 1)
        units = saturatedAdd(units, spent)
        receipt = null
    }

    fun decline(spent: Long) {
        declines = saturatedAdd(declines, 1)
        units = saturatedAdd(units, spent)
        receipt = null
    }

    fun snapshot(): BasisPhaseWork = receipt ?: BasisPhaseWork(attempts, successes, units, declines).also { receipt = it }
}

internal class BasisWorkMeter {
    private var build: BasisBuildWork? = null
    private var ftranAttempts = 0L
    private var ftranSuccesses = 0L
    private var ftranDeclines = 0L
    private var ftranUnits = 0L
    private var btranAttempts = 0L
    private var btranSuccesses = 0L
    private var btranDeclines = 0L
    private var btranUnits = 0L
    private var updateAttempts = 0L
    private var updateSuccesses = 0L
    private var updateDeclines = 0L
    private var updateUnits = 0L

    fun reset(build: BasisBuildWork?) {
        this.build = build
        ftranAttempts = 0
        ftranSuccesses = 0
        ftranDeclines = 0
        ftranUnits = 0
        btranAttempts = 0
        btranSuccesses = 0
        btranDeclines = 0
        btranUnits = 0
        updateAttempts = 0
        updateSuccesses = 0
        updateDeclines = 0
        updateUnits = 0
    }

    fun solveAttempt(transpose: Boolean) {
        if (transpose) {
            btranAttempts = saturatedAdd(btranAttempts, 1)
        } else {
            ftranAttempts = saturatedAdd(ftranAttempts, 1)
        }
    }

    fun solveSuccess(transpose: Boolean, units: Long) {
        if (transpose) {
            btranSuccesses = saturatedAdd(btranSuccesses, 1)
            btranUnits = saturatedAdd(btranUnits, units)
        } else {
            ftranSuccesses = saturatedAdd(ftranSuccesses, 1)
            ftranUnits = saturatedAdd(ftranUnits, units)
        }
    }

    fun solveDecline(transpose: Boolean, units: Long = 0) {
        if (transpose) {
            btranDeclines = saturatedAdd(btranDeclines, 1)
            btranUnits = saturatedAdd(btranUnits, units)
        } else {
            ftranDeclines = saturatedAdd(ftranDeclines, 1)
            ftranUnits = saturatedAdd(ftranUnits, units)
        }
    }

    fun updateAttempt() {
        updateAttempts = saturatedAdd(updateAttempts, 1)
    }

    fun updateSuccess(units: Long) {
        updateSuccesses = saturatedAdd(updateSuccesses, 1)
        updateUnits = saturatedAdd(updateUnits, units)
    }

    fun updateDecline(units: Long) {
        updateDeclines = saturatedAdd(updateDeclines, 1)
        updateUnits = saturatedAdd(updateUnits, units)
    }

    fun snapshot(): BasisWork = BasisWork(
        build,
        BasisPhaseWork(ftranAttempts, ftranSuccesses, ftranUnits, ftranDeclines),
        BasisPhaseWork(btranAttempts, btranSuccesses, btranUnits, btranDeclines),
        BasisPhaseWork(updateAttempts, updateSuccesses, updateUnits, updateDeclines),
    )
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
    get() = saturatedAdd(saturatedAdd(columnProducts, rowProducts), copiedEntries)

internal fun saturatedAdd(left: Long, right: Long): Long {
    require(left >= 0 && right >= 0)
    return com.eignex.util.numbers.saturatedAdd(left, right)
}
