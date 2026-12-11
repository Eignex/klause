package com.eignex.klause.portfolio

// Experimental observation of work claims made by the regular elapsed scheduler.
internal class OrdinaryClaimTrace(private val workers: List<PortfolioWorker>) {
    private val claims = arrayOfNulls<Entry>(14)
    var reason = Reason.NOT_RECORDED
    var floorTarget = -1L
    var floorSpent = -1L
    var floorArm = -1
    var minimumShortfall = -1L

    fun reset(segment: Long) {
        if (segment >= claims.size) return
        reason = Reason.NOT_RECORDED
        floorTarget = -1L
        floorSpent = -1L
        floorArm = -1
        minimumShortfall = -1L
    }

    fun selected(
        segment: Long,
        arm: Int,
        work: Long,
        millis: Long,
        totalActive: Long,
        elapsed: LongArray,
        charged: DoubleArray,
        flags: IntArray,
    ) {
        claims[segment.toInt()] = Entry(arm, reason, work, millis, totalActive, elapsed.copyOf(),
            charged.copyOf(), flags, floorTarget, floorSpent, floorArm, minimumShortfall)
    }

    fun elapsed(segment: Long, nanos: Long) {
        entry(segment)?.nanos = nanos
    }

    fun settled(segment: Long, rawWork: Long, charge: Long, offeredMillis: Long?, repaid: Long?) {
        val entry = entry(segment) ?: return
        entry.rawWork = rawWork
        entry.charge = charge
        entry.offeredMillis = offeredMillis ?: -1L
        entry.repaid = repaid ?: -1L
    }

    fun accepts(segment: Long): Boolean = segment in 0L until claims.size.toLong()

    private fun entry(segment: Long): Entry? = if (accepts(segment)) claims[segment.toInt()] else null

    fun record(output: MutableMap<String, Long>) {
        output["ordinaryClaimTraceCount"] = claims.count { it != null }.toLong()
        for ((arm, worker) in workers.withIndex()) output["ordinaryClaimTraceArm${arm}Label${worker.label}"] = 1L
        for ((index, entry) in claims.withIndex()) {
            entry ?: continue
            val prefix = "ordinaryClaimTrace$index"
            output[prefix + "Arm"] = entry.arm.toLong()
            output[prefix + "Reason"] = entry.reason.ordinal.toLong()
            output[prefix + "WorkOffer"] = entry.work
            output[prefix + "NominalMillis"] = entry.millis
            output[prefix + "OfferedMillis"] = entry.offeredMillis
            output[prefix + "TotalActive"] = entry.totalActive
            output[prefix + "RawWork"] = entry.rawWork
            output[prefix + "Charge"] = entry.charge
            output[prefix + "Repaid"] = entry.repaid
            output[prefix + "Nanos"] = entry.nanos
            output[prefix + "FloorTarget"] = entry.floorTarget
            output[prefix + "FloorSpent"] = entry.floorSpent
            output[prefix + "FloorArm"] = entry.floorArm.toLong()
            output[prefix + "MinimumShortfall"] = entry.minimumShortfall
            for (arm in workers.indices) {
                val slot = prefix + "Arm$arm"
                output[slot + "Elapsed"] = entry.elapsed[arm]
                output[slot + "Charged"] = entry.charged[arm].toLong()
                output[slot + "Flags"] = entry.flags[arm].toLong()
            }
        }
    }

    internal enum class Reason {
        NOT_RECORDED, DEDICATED, EARLY_CORE, PROBE, MINIMUM_SHARE, COMPLETE_FLOOR, REVISIT, CORE_FUNDING,
        AUXILIARY_PROOF, IMPROVEMENT_TRIAL, PROOF_FLOOR, CONTINUING_PREPARATION, NUMERICAL_CONTINUATION,
        FAMILY_LEAST_WORK, FAMILY_BANDIT,
    }

    private class Entry(
        val arm: Int,
        val reason: Reason,
        val work: Long,
        val millis: Long,
        val totalActive: Long,
        val elapsed: LongArray,
        val charged: DoubleArray,
        val flags: IntArray,
        val floorTarget: Long,
        val floorSpent: Long,
        val floorArm: Int,
        val minimumShortfall: Long,
    ) {
        var rawWork = -1L
        var charge = -1L
        var offeredMillis = -1L
        var repaid = -1L
        var nanos = -1L
    }
}
