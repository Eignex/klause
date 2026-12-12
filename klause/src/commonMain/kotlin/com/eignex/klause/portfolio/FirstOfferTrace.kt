package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.WitnessOrigin
import com.eignex.klause.backtrack.WitnessOriginObserver
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision

// Retain feasibility slice boundaries and the first offer and check without walking or copying root state.
internal class FirstOfferTrace(
    private val label: String,
    private val frontier: ClauseFrontierTrace? = null,
) : WitnessOriginObserver {
    private val slices = ArrayList<Slice>(MAX_SLICES)
    private var active: Slice? = null
    private var firstCandidate: MinimizeResult.WithSample? = null
    private var omitted = 0L
    private var branches = 0L
    private var branchHash = 1L
    private var clauses = 0L
    private var clauseHash = 1L
    private var models = 0L
    private var theoryBranches = 0L

    val recording: Boolean get() = active != null

    fun begin(segment: Long, grant: Long, work: Long, opening: Boolean) {
        if (slices.size == MAX_SLICES) {
            omitted++
            return
        }
        active = Slice(segment, grant, prefix(work), opening).also { slices.add(it) }
        frontier?.begin(slices.size)
    }

    override fun onAttempt(decision: SearchDecision, context: SearchContext) = Unit

    override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
        if (active == null) return
        branches++
        val prefix = mix(branchHash, decisionLevel.toLong())
        branchHash = when (decision) {
            is SearchDecision.Bool -> mix(mix(prefix, 0), decision.literal.toLong())
            is SearchDecision.IntAtMost -> mix(mix(mix(prefix, 1), decision.variable.toLong()), decision.upper)
            is SearchDecision.IntAtLeast -> mix(mix(mix(prefix, 2), decision.variable.toLong()), decision.lower)
            is SearchDecision.IntEqual -> mix(mix(mix(prefix, 3), decision.variable.toLong()), decision.value)
            is SearchDecision.Theory -> {
                theoryBranches++
                mix(prefix, 4)
            }
        }
    }

    override fun onModel(model: AssembledSearchModel) {
        if (active != null) models++
    }

    override fun onWitnessOrigin(origin: WitnessOrigin) {
        active?.origin = origin
    }

    fun draining(before: Long, after: Long, inspected: Int, work: Long) {
        if (active == null) return
        frontier?.drain(before, after, inspected, work, branches, branchHash)
    }

    fun imported(clause: SharedClause, origin: Int, index: Int) {
        if (active == null) return
        clauses++
        clauseHash = mix(mix(clauseHash, clause.key), origin.toLong())
        frontier?.imported(clause, origin, index)
    }

    fun offered(candidate: MinimizeResult.WithSample, work: Long) {
        val slice = active ?: return
        if (slice.offer == null) {
            firstCandidate = candidate
            slice.offer = prefix(work)
            slice.offerOrigin = slice.origin
        }
        slice.offers++
    }

    fun checked(candidate: MinimizeResult.WithSample, work: Long, result: Long) {
        val slice = active ?: return
        if (slice.check == null) {
            slice.check = prefix(work)
            slice.checkedFirstOffer = candidate === firstCandidate
            slice.checkResult = result
        }
        slice.checks++
    }

    fun finish(work: Long, millis: Long, repaid: Long) {
        val slice = active ?: return
        slice.end = prefix(work)
        slice.millis = millis
        slice.repaid = repaid
        firstCandidate = null
        active = null
    }

    fun stats(): Map<String, Long> = buildMap {
        val key = "firstOffer" + label
        put(key + "Slices", slices.size.toLong())
        put(key + "Omitted", omitted)
        put(key + "TheoryBranches", theoryBranches)
        for ((index, slice) in slices.withIndex()) {
            val row = key + "Slice" + (index + 1)
            put(row + "Segment", slice.segment)
            put(row + "Grant", slice.grant)
            put(row + "Opening", if (slice.opening) 1L else 0L)
            put(row + "Millis", slice.millis)
            put(row + "Repaid", slice.repaid)
            put(row + "Offers", slice.offers)
            put(row + "Checks", slice.checks)
            put(row + "OfferOrigin", slice.offerOrigin?.ordinal?.toLong() ?: -1L)
            put(row + "CheckResult", slice.checkResult)
            put(row + "CheckedFirstOffer", if (slice.checkedFirstOffer) 1L else 0L)
            putPrefix(row + "Start", slice.start)
            putPrefix(row + "End", slice.end)
            putPrefix(row + "Offer", slice.offer)
            putPrefix(row + "Check", slice.check)
        }
        frontier?.let { putAll(it.stats()) }
    }

    private fun prefix(work: Long): Prefix = Prefix(work, branches, branchHash, clauses, clauseHash, models)

    private fun MutableMap<String, Long>.putPrefix(key: String, prefix: Prefix?) {
        if (prefix == null) return
        put(key + "Work", prefix.work)
        put(key + "Branches", prefix.branches)
        put(key + "BranchHash", prefix.branchHash)
        put(key + "Clauses", prefix.clauses)
        put(key + "ClauseHash", prefix.clauseHash)
        put(key + "Models", prefix.models)
    }

    private fun mix(hash: Long, value: Long): Long = (hash xor value) * 1_099_511_628_211L

    private class Prefix(
        val work: Long,
        val branches: Long,
        val branchHash: Long,
        val clauses: Long,
        val clauseHash: Long,
        val models: Long,
    )

    private class Slice(val segment: Long, val grant: Long, val start: Prefix, val opening: Boolean) {
        var end: Prefix? = null
        var offer: Prefix? = null
        var check: Prefix? = null
        var origin: WitnessOrigin? = null
        var offerOrigin: WitnessOrigin? = null
        var checkResult = -1L
        var checkedFirstOffer = false
        var offers = 0L
        var checks = 0L
        var millis = -1L
        var repaid = -1L
    }

    private companion object {
        const val MAX_SLICES = 64
    }
}
