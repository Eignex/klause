package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.LpOpeningWorkObserver
import com.eignex.klause.solver.result.LpPhaseStats
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision

// Single-lane observation of portable keys at the LP-aggressive producer.
internal class SatDonorTrace(watched: List<Pair<Int, Long>>) : SearchBranchAttemptObserver, LpOpeningWorkObserver {
    private val watchedKeys = LongArray(watched.size) { watched[it].second }
    private val donors = IntArray(watched.size) { watched[it].first }
    private val keyEvents = Array(watched.size) { Entry() }
    private val slices = ArrayList<Slice>(SLICE_LIMIT)
    private val drains = ArrayList<Drain>(DRAIN_LIMIT)
    private val primalBoundaries = ArrayList<PrimalBoundary>(PRIMAL_LIMIT)
    private var activeSlice: Slice? = null
    private var activeDrain: Drain? = null
    private var segment = -1L
    private var order = 0L
    private var importCount = 0L
    private var importHash = 1L
    private var commits = 0L
    private var branchHash = 1L
    private var exportWork = -1L
    private var firstCheckWork = -1L
    private var firstOfferWork = -1L
    private var firstAcceptedCheckWork = -1L
    private var droppedDrains = 0L
    private var firstBranchOrder = -1L
    private var firstBranchHash = 0L
    private var firstBranchSlice = -1
    private var firstImportOrder = -1L
    private var firstImportKey = 0L
    private var firstImportOrigin = -1
    private var firstImportSlice = -1

    fun begin(segment: Long, producer: Boolean, grant: Long, work: Long) {
        this.segment = segment
        if (!producer || slices.size == SLICE_LIMIT) return
        val slice = Slice(segment, grant, work, commits, branchHash)
        slices.add(slice)
        activeSlice = slice
    }

    fun finish(work: Long, offeredMillis: Long?) {
        activeSlice?.let { slice ->
            slice.end = work
            slice.millis = offeredMillis ?: -1L
            slice.endCommits = commits
            slice.endHash = branchHash
        }
        activeSlice = null
        activeDrain = null
        segment = -1L
        exportWork = -1L
    }

    fun beforeExport(origin: Int, sessionWork: Long) {
        if (origin == PRODUCER_SLOT && activeSlice != null) exportWork = sessionWork
    }

    fun witnessOffered(work: Long) {
        if (activeSlice != null && firstOfferWork < 0L) firstOfferWork = work
    }

    override fun onPrimalBoundary(
        before: Boolean, paid: Long, lp: Long, cp: Long, roundingPending: Boolean,
        continuedBound: Double?, measuredBound: Double?, phases: Map<String, LpPhaseStats>,
    ) {
        if (activeSlice == null || primalBoundaries.size == PRIMAL_LIMIT) return
        primalBoundaries += PrimalBoundary(
            slices.size, before, paid, lp, cp, commits, importCount, roundingPending,
            continuedBound, measuredBound, phases,
        )
    }

    fun checked(work: Long, accepted: Boolean) {
        if (activeSlice == null) return
        if (firstCheckWork < 0L) firstCheckWork = work
        if (accepted && firstAcceptedCheckWork < 0L) firstAcceptedCheckWork = work
    }

    fun offered(key: Long, origin: Int) {
        val index = watchedKeys.indexOf(key)
        if (index < 0) return
        val entry = keyEvents[index]
        if (entry.offer == null) entry.offer = event(origin)
        if (origin == donors[index] && entry.donorOffer == null) {
            entry.donorOffer = event(origin)
        }
    }

    fun appended(key: Long, origin: Int, endCursor: Long) {
        val index = watchedKeys.indexOf(key)
        if (index < 0) return
        val entry = keyEvents[index]
        if (entry.append == null) {
            entry.append = event(origin)
            entry.endCursor = endCursor
        }
    }

    private fun event(origin: Int): Point {
        val sequence = ++order
        if (origin != PRODUCER_SLOT || activeSlice == null) return Point(segment, sequence, origin)
        return Point(segment, sequence, origin, slices.size, exportWork, commits, branchHash, importCount, importHash)
    }

    fun beginDrain(from: Long, to: Long, sessionWork: Long) {
        activeDrain = null
        if (activeSlice == null) return
        if (drains.size == DRAIN_LIMIT) {
            droppedDrains++
            return
        }
        val drain = Drain(++order, slices.size, from, to, sessionWork, commits, branchHash, importCount, importHash)
        drains.add(drain)
        activeDrain = drain
    }

    fun scanned(key: Long, origin: Int, admission: Boolean?) {
        val drain = activeDrain ?: return
        if (admission == true) {
            if (firstImportOrder < 0L) {
                firstImportOrder = ++order
                firstImportKey = key
                firstImportOrigin = origin
                firstImportSlice = slices.size
            }
            importCount++
            importHash = mix(mix(importHash, key), origin.toLong())
            drain.importCountAfter = importCount
            drain.importHashAfter = importHash
            if (origin == LP_DEFAULT) drain.lpDefault++
            if (origin == PRODUCER_SLOT) drain.lpAggressive++
        }
        val index = watchedKeys.indexOf(key)
        if (index < 0) return
        val mark = 1L shl index
        if (admission == true) drain.delivered = drain.delivered or mark
        if (admission == false) drain.duplicate = drain.duplicate or mark
        if (admission == null) drain.declined = drain.declined or mark
        if (origin == donors[index]) drain.fromDonor = drain.fromDonor or mark
    }

    override fun onAttempt(decision: SearchDecision, context: SearchContext) = Unit

    override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
        if (activeSlice == null) return
        commits++
        val prefix = mix(branchHash, decisionLevel.toLong())
        branchHash = when (decision) {
            is SearchDecision.Bool -> mix(mix(prefix, 0), decision.literal.toLong())
            is SearchDecision.IntAtMost -> mix(mix(mix(prefix, 1), decision.variable.toLong()), decision.upper)
            is SearchDecision.IntAtLeast -> mix(mix(mix(prefix, 2), decision.variable.toLong()), decision.lower)
            is SearchDecision.IntEqual -> mix(mix(mix(prefix, 3), decision.variable.toLong()), decision.value)
            is SearchDecision.Theory -> mix(prefix, 4)
        }
        if (firstBranchOrder < 0L) {
            firstBranchOrder = ++order
            firstBranchHash = branchHash
            firstBranchSlice = slices.size
        }
    }

    fun stats(): Map<String, Long> {
        if (slices.isEmpty()) return emptyMap()
        return buildMap {
            put("satDonorSlices", slices.size.toLong())
            put("satDonorDrains", drains.size.toLong())
            put("satDonorDroppedDrains", droppedDrains)
            put("satDonorFirstCheckWork", firstCheckWork)
            put("satDonorFirstOfferWork", firstOfferWork)
            put("satDonorFirstBranchOrder", firstBranchOrder)
            if (firstBranchOrder >= 0L) {
                put("satDonorFirstBranchHash", firstBranchHash)
                put("satDonorFirstBranchSlice", firstBranchSlice.toLong())
            }
            put("satDonorFirstImportOrder", firstImportOrder)
            if (firstImportOrder >= 0L) {
                put("satDonorFirstImportKey", firstImportKey)
                put("satDonorFirstImportOrigin", firstImportOrigin.toLong())
                put("satDonorFirstImportSlice", firstImportSlice.toLong())
            }
            put("satDonorPrimalBoundaries", primalBoundaries.size.toLong())
            for ((index, boundary) in primalBoundaries.withIndex()) {
                val key = "satDonorPrimal$index"
                put(key + "Slice", boundary.slice.toLong())
                put(key + "Before", if (boundary.before) 1L else 0L)
                put(key + "Paid", boundary.paid)
                put(key + "Lp", boundary.lp)
                put(key + "Cp", boundary.cp)
                put(key + "Commits", boundary.commits)
                put(key + "Imports", boundary.imports)
                put(key + "Pending", if (boundary.roundingPending) 1L else 0L)
                boundary.continuedBound?.let { put(key + "BoundBits", it.toBits()) }
                boundary.measuredBound?.let { put(key + "MeasuredBoundBits", it.toBits()) }
                for ((name, phase) in boundary.phases) {
                    val phaseKey = key + "Phase_" + name
                    put(phaseKey + "_Calls", phase.calls)
                    put(phaseKey + "_Work", phase.work)
                    for ((outcome, count) in phase.outcomes) put(phaseKey + "_" + outcome, count)
                }
            }
            put("satDonorFirstAcceptedCheckWork", firstAcceptedCheckWork)
            for ((index, entry) in keyEvents.withIndex()) {
                val key = "satDonorKey$index"
                put(key, watchedKeys[index])
                put(key + "ExpectedOrigin", donors[index].toLong())
                put(key + "EndCursor", entry.endCursor)
                entry.offer?.let { point -> recordPoint(key + "Offer", point) }
                entry.donorOffer?.let { point -> recordPoint(key + "DonorOffer", point) }
                entry.append?.let { point -> recordPoint(key + "Append", point) }
            }
            for ((index, slice) in slices.withIndex()) {
                val key = "satDonorSlice${index + 1}"
                put(key + "Segment", slice.segment)
                put(key + "Grant", slice.grant)
                put(key + "Before", slice.before)
                put(key + "End", slice.end)
                put(key + "Millis", slice.millis)
                put(key + "Commits", slice.commits)
                put(key + "Hash", slice.hash)
                put(key + "EndCommits", slice.endCommits)
                put(key + "EndHash", slice.endHash)
            }
            for ((index, drain) in drains.withIndex()) {
                val key = "satDonorDrain$index"
                put(key + "Order", drain.order)
                put(key + "Slice", drain.slice.toLong())
                put(key + "Before", drain.from)
                put(key + "After", drain.to)
                put(key + "SessionWork", drain.sessionWork)
                put(key + "Commits", drain.commits)
                put(key + "Hash", drain.hash)
                put(key + "Delivered", drain.delivered)
                put(key + "Duplicate", drain.duplicate)
                put(key + "Declined", drain.declined)
                put(key + "FromDonor", drain.fromDonor)
                put(key + "ImportCountBefore", drain.importCountBefore)
                put(key + "ImportHashBefore", drain.importHashBefore)
                put(key + "ImportCountAfter", drain.importCountAfter)
                put(key + "ImportHashAfter", drain.importHashAfter)
                put(key + "LpDefault", drain.lpDefault)
                put(key + "LpAggressive", drain.lpAggressive)
            }
        }
    }

    private fun MutableMap<String, Long>.recordPoint(key: String, point: Point) {
        put(key + "Segment", point.segment)
        put(key + "Order", point.order)
        put(key + "Origin", point.origin.toLong())
        if (point.slice == 0) return
        put(key + "Slice", point.slice.toLong())
        put(key + "Work", point.work)
        put(key + "Commits", point.commits)
        put(key + "BranchHash", point.branchHash)
        put(key + "ImportCount", point.importCount)
        put(key + "ImportHash", point.importHash)
    }

    private fun mix(hash: Long, value: Long): Long = (hash xor value) * 1_099_511_628_211L

    private class Entry {
        var offer: Point? = null
        var donorOffer: Point? = null
        var append: Point? = null
        var endCursor = -1L
    }

    private class Point(
        val segment: Long,
        val order: Long,
        val origin: Int,
        val slice: Int = 0,
        val work: Long = -1L,
        val commits: Long = -1L,
        val branchHash: Long = 0L,
        val importCount: Long = -1L,
        val importHash: Long = 0L,
    )

    private class Slice(val segment: Long, val grant: Long, val before: Long, val commits: Long, val hash: Long) {
        var end = -1L
        var millis = -1L
        var endCommits = -1L
        var endHash = 0L
    }

    private class Drain(
        val order: Long,
        val slice: Int,
        val from: Long,
        val to: Long,
        val sessionWork: Long,
        val commits: Long,
        val hash: Long,
        val importCountBefore: Long,
        val importHashBefore: Long,
    ) {
        var delivered = 0L
        var duplicate = 0L
        var declined = 0L
        var fromDonor = 0L
        var importCountAfter = importCountBefore
        var importHashAfter = importHashBefore
        var lpDefault = 0L
        var lpAggressive = 0L
    }

    private class PrimalBoundary(
        val slice: Int,
        val before: Boolean,
        val paid: Long,
        val lp: Long,
        val cp: Long,
        val commits: Long,
        val imports: Long,
        val roundingPending: Boolean,
        val continuedBound: Double?,
        val measuredBound: Double?,
        val phases: Map<String, LpPhaseStats>,
    )

    companion object {
        const val PRODUCER_SLOT = 4
        private const val LP_DEFAULT = 2
        private const val SLICE_LIMIT = 8
        private const val DRAIN_LIMIT = 80
        private const val PRIMAL_LIMIT = 24
    }
}
