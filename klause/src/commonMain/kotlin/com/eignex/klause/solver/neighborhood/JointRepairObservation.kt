package com.eignex.klause.solver.neighborhood

import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal data class JointRepairObservedBound(
    val coordinate: SourceCoordinate,
    val upper: Boolean,
    val value: BigFraction?,
)

internal data class JointRepairObservation(
    val proposal: Long,
    val query: Long,
    val phase: String,
    val disposition: String,
    val operator: Int? = null,
    val schedulingRound: Long? = null,
    val proposalRound: Long? = null,
    val requestedCount: Int? = null,
    val effectiveCount: Int? = null,
    val centerKind: String? = null,
    val centers: Map<Int, BigFraction> = emptyMap(),
    val bools: Map<Int, Boolean> = emptyMap(),
    val lower: Map<Int, BigFraction> = emptyMap(),
    val upper: Map<Int, BigFraction> = emptyMap(),
    val freed: List<Int> = emptyList(),
    val refutationRoots: List<Int> = emptyList(),
    val support: List<JointRepairObservedBound> = emptyList(),
    val cutoff: BigFraction? = null,
    val integerCount: Int? = null,
    val realCount: Int? = null,
    val booleanCount: Int? = null,
)

internal class JointRepairObservationCapture(
    private val budget: SourceLpBudget,
    private val stop: ExecutionControl,
    private val report: (JointRepairObservation) -> Unit,
) {
    private var records = 0L
    private var entries = 0L
    private var bytes = 0L
    private var dropped = 0L
    private var nanos = 0L
    private var decline: String? = null

    fun observations(): Map<String, Long> = mapOf(
        "jointRepairObservationRecords" to records,
        "jointRepairObservationEntries" to entries,
        "jointRepairObservationBytes" to bytes,
        "jointRepairObservationDropped" to dropped,
        "jointRepairObservationNs" to nanos,
    ) + (decline?.let { mapOf("jointRepairObservationDeclined$it" to 1L) } ?: emptyMap())

    private fun pay(work: Long, allocation: Long): Boolean {
        val funding = budget.funding
        decline = when {
            stop() -> "Cancelled"
            bytes + allocation > REPAIR_OBSERVATION_MAX_BYTES -> "Bytes"
            funding == null || funding.remainingWork <= work || funding.remainingAllocation <= allocation -> "Funding"
            else -> null
        }
        if (decline != null) return false
        budget.observe(preparation = work)
        requireNotNull(funding).charge(0L, allocation)
        bytes += allocation
        return true
    }

    private fun entry(): Boolean {
        if (entries >= REPAIR_OBSERVATION_MAX_ENTRIES) {
            decline = "Entries"
            return false
        }
        if (!pay(1L, 64L)) return false
        entries++
        return true
    }

    private fun scalar(value: BigFraction?): Boolean {
        if (value == null) return true
        val bits = value.numeratorBitLength().toLong() + value.denominatorBitLength()
        if (bits > REPAIR_OBSERVATION_MAX_SCALAR_BITS) {
            decline = "Scalar"
            return false
        }
        return pay(1L + bits, 64L + bits)
    }

    private fun capture(build: () -> JointRepairObservation?) {
        if (decline != null) {
            dropped++
            return
        }
        val mark = TimeSource.Monotonic.markNow()
        try {
            if (records >= REPAIR_OBSERVATION_MAX_RECORDS) decline = "Records"
            if (decline != null || !pay(1L, 256L)) {
                dropped++
                return
            }
            val observation = build()
            if (observation == null || stop()) {
                if (decline == null) decline = "Cancelled"
                dropped++
                return
            }
            records++
            report(observation)
        } finally {
            nanos += mark.elapsedNow().inWholeNanoseconds
        }
    }

    private fun bounds(values: Map<Int, BigFraction>): Map<Int, BigFraction>? {
        val result = linkedMapOf<Int, BigFraction>()
        for ((id, value) in values) {
            if (!entry() || !scalar(value)) return null
            result[id] = value
        }
        return result
    }

    fun proposal(sequence: Long, operator: Int, schedulingRound: Long, proposalRound: Long,
        requested: Int, effective: Int, kind: String, centers: List<BigFraction>, integers: Int,
        eligible: IntArray?, condition: ExactNeighborhoodCondition) = capture {
        val copied = linkedMapOf<Int, BigFraction>()
        val freed = mutableListOf<Int>()
        for (id in eligible?.asIterable() ?: (0 until integers)) {
            if (!entry() || !scalar(centers[id])) return@capture null
            copied[id] = centers[id]
            if (id !in condition.lower && id !in condition.upper) freed += id
        }
        val bools = linkedMapOf<Int, Boolean>()
        for ((id, value) in condition.bools) {
            if (!entry()) return@capture null
            bools[id] = value
        }
        val lower = bounds(condition.lower) ?: return@capture null
        val upper = bounds(condition.upper) ?: return@capture null
        if (!scalar(condition.cutoff)) return@capture null
        JointRepairObservation(sequence, 0L, "proposal", "constructed", operator, schedulingRound,
            proposalRound, requested, effective, kind, copied, bools, lower, upper, freed,
            cutoff = condition.cutoff, integerCount = integers, realCount = centers.size - integers,
            booleanCount = condition.bools.size)
    }

    fun event(proposal: Long, query: Long, phase: String, disposition: String) = capture {
        JointRepairObservation(proposal, query, phase, disposition)
    }
}
