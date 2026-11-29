package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal class ExactCertificationProbe(
    private val visit: Int,
    private val depth: Int,
    private val postBegin: Boolean,
    private val fine: Boolean,
) {
    private val timings = LinkedHashMap<String, Pair<Int, Long>>()
    private val costs = ArrayList<String>()
    private val started = TimeSource.Monotonic.markNow()
    private var phase = "FEASIBLE_COMPLETION"
    private var numerical = "-"
    private val results = ArrayList<String>()

    inline fun <T> measure(part: String, detailed: Boolean = false, block: () -> T): T {
        val start = mark(detailed) ?: return block()
        return try {
            block()
        } finally {
            addTime(part, start.elapsedNow().inWholeNanoseconds)
        }
    }

    fun mark(detailed: Boolean) = if (!detailed || fine) TimeSource.Monotonic.markNow() else null

    fun addTime(part: String, ns: Long) {
        val key = "$phase.$part"
        val previous = timings[key]
        timings[key] = ((previous?.first ?: 0) + 1) to ((previous?.second ?: 0L) + ns)
    }

    fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
        val debit = when (cost) {
            is LpCertifierCost.Metered -> "${cost.work}:${cost.allocation}"
            LpCertifierCost.Reported -> "-"
        }
        costs += "$phase:$certifier:$success:$debit"
    }

    fun basis(metrics: ExactBasisMetrics) {
        costs += "$phase:BASIS_WORK:${metrics.work}:${metrics.allocation}"
    }

    fun continuation(work: Long, allocation: Long) {
        costs += "$phase:CONTINUATION_WORK:$work:$allocation"
    }

    fun floated(metrics: LpSolveMetrics, termination: LpFloatTermination?, preparation: Long) {
        numerical = listOf(metrics.pivots, metrics.workOps, preparation, metrics.preparationOps,
            metrics.initialRefactorizations, metrics.backendRequestedRefactorizations, metrics.updateLimitRefactorizations,
            metrics.warmStartRefactorizations, metrics.singularRecoveryRefactorizations,
            metrics.reconcileRecoveryRefactorizations, metrics.numericalRecoveryRefactorizations,
            metrics.primalRefactorizations, termination).joinToString(":")
    }

    fun result(result: CertifiedLpResult?) {
        results += if (result == null) {
            "$phase/$numerical/NULL"
        } else {
            val conflict = result.rationalConflict
            val support = result.conflictSupport ?: result.bound?.support
            listOf(phase, numerical, result.verdict, result.lowerBound, result.witness?.objective,
                result.exactPrimal?.hashCode(), result.boundConflict?.hashCode(),
                conflict?.rows?.contentHashCode(), conflict?.multipliers?.hashCode(), conflict?.bounds?.hashCode(),
                result.farkasRay?.contentHashCode(), support?.rows?.map { it.first }?.hashCode(),
                support?.sides?.hashCode(), result.certificationReused).joinToString("/")
        }
        phase = "BOUND"
        numerical = "-"
    }

    fun report(sourcePoint: Int?) {
        val elapsed = started.elapsedNow().inWholeNanoseconds
        val times = timings.entries.joinToString(",") { (key, value) -> "$key:${value.first}:${value.second}" }
        println("; phase13-cert $visit $depth $postBegin $elapsed ${results.joinToString(",")} " +
            "${costs.joinToString(",").ifEmpty { "-" }} ${times.ifEmpty { "-" }} ${sourcePoint ?: "-"}")
    }
}

internal inline fun <T> ExactCertificationProbe?.measureExact(part: String, block: () -> T): T =
    if (this == null) block() else measure(part, detailed = true, block)

internal inline fun <T> ExactCertificationProbe?.measureBoundary(part: String, block: () -> T): T =
    if (this == null) block() else measure(part, block = block)
