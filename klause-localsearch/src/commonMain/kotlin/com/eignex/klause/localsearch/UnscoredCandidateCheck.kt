package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.FinitePointChecker
import com.eignex.klause.propagation.RootBakeSupport
import com.eignex.klause.propagation.attachedFactorProjections
import com.eignex.klause.propagation.rootBakeSupport
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.validation.checkPointRestrictions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.fitsLong

@InternalKlauseApi
class UnscoredCandidateCheck(
    problem: Problem,
    private val selection: PreparedFactorProjections? = problem.attachedFactorProjections(),
    enforcingPeers: Set<Int>? = null,
    private val pointChecker: RootBakeSupport? = (problem as? BakedProblem)?.rootBaker ?: selection?.rootBakeSupport,
) {
    private val factorIds = if (selection?.uniformExactScoring == true) emptyIntArray() else IntArrayList().apply {
        val enforcedParityRows: Set<ParityRowKey> by lazy(LazyThreadSafetyMode.NONE) {
            val rows = HashSet<ParityRowKey>()
            for (id in problem.factors.indices) {
                val peer = problem.factors[id] as? Xor ?: continue
                val assignmentCheck = selection?.capabilities(id)?.assignmentCheck ?: peer.scoringAssignmentCheck()
                if (enforcingPeers?.contains(id) == true || assignmentCheck == AssignmentCheckCapability.EXACT) {
                    rows.add(parityRowKey(peer))
                }
            }
            rows
        }
        for ((id, factor) in problem.factors.withIndex()) {
            if (enforcingPeers?.contains(id) == true) continue
            val assignmentCheck = selection?.capabilities(id)?.assignmentCheck ?: factor.scoringAssignmentCheck()
            val needsCheck = if (factor is GaussianXor && assignmentCheck != AssignmentCheckCapability.EXACT) {
                factor.constraints.any { row ->
                    val key = parityRowKey(row)
                    !(key.vars.isEmpty() && key.parity == 0) && key !in enforcedParityRows
                }
            } else assignmentCheck == AssignmentCheckCapability.UNSUPPORTED ||
                selection?.requiresOriginalScoringCheck(id) == true
            if (needsCheck) add(id)
        }
    }.toIntArray()
    private val unchecked = if (factorIds.isEmpty()) null else
        problem.withFactors(Array(factorIds.size) { problem.factors[factorIds[it]] })
    private val uncheckedSelection = unchecked?.let { selection?.projected(it, factorIds) }
    val required: Boolean get() = unchecked != null
    val requiresReals: Boolean = factorIds.any { problem.factors[it].variables.reals.isNotEmpty() }

    // A baked source has already materialized its closed domains, so one bake of the unchecked view serves every
    // candidate. Open declarations get singleton domains per candidate instead.
    private val reusable = problem is BakedProblem &&
        (0 until problem.numIntVars).all { problem.intBounds.hasLower(it) && problem.intBounds.hasUpper(it) }
    private var retained: FinitePointChecker? = null

    private fun withinDeclared(source: Problem, candidate: Sample): Boolean = (0 until source.numIntVars).all { id ->
        val value = candidate.intValue(id)
        value >= source.intBounds.lower(id) && value <= source.intBounds.upper(id) &&
            source.intDomainOrNull(id)?.let { value in it } != false
    }

    private fun retainedCheck(
        support: RootBakeSupport,
        source: Problem,
        cancellation: ExecutionControl,
    ): FinitePointChecker? {
        retained?.let { return it }
        // A cancelled bake keeps sound but weaker root deductions; the next candidate bakes again.
        return support.openPointChecker(source, uncheckedSelection, cancellation, bake = true)?.also {
            if (!cancellation()) retained = it
        }
    }

    private fun checkDirectGaussianXor(
        source: Problem,
        candidate: Sample,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): Completion? {
        if (selection != null && factorIds.any { selection.requiresOriginalScoringCheck(it) }) return null
        if (source.factors.any { it !is GaussianXor }) return null
        if (candidate.numBoolVars < source.numBoolVars || candidate.numIntVars < source.numIntVars) {
            return Completion.Refuted(factorIds)
        }
        if (candidate.exactInts?.any { !it.fitsLong() } == true) return Completion.Undecided()
        when (checkPointRestrictions(candidate, assumptions, cancellation)) {
            is Verification.Rejected -> return Completion.Refuted(factorIds)
            is Verification.Indeterminate -> return Completion.Undecided()
            else -> Unit
        }
        for (factor in source.factors) {
            factor as GaussianXor
            for (row in factor.constraints) {
                var parity = 0
                for (lit in row.literals) {
                    if (cancellation.stoppedAfter()) return Completion.Undecided()
                    if (Lit.evaluate(lit, candidate.boolValue(Lit.variable(lit)))) parity = parity xor 1
                }
                if (parity != row.targetParity) return Completion.Refuted(factorIds)
            }
        }
        return if (cancellation()) Completion.Undecided() else Completion.Witness(candidate)
    }

    fun check(candidate: Sample, assumptions: Assumptions, cancellation: ExecutionControl): Completion {
        val source = unchecked ?: return Completion.Witness(candidate)
        if (cancellation()) return Completion.Undecided()
        val support = pointChecker
            ?: return checkDirectGaussianXor(source, candidate, assumptions, cancellation) ?: Completion.Undecided()
        val points = if (reusable && withinDeclared(source, candidate)) {
            retainedCheck(support, source, cancellation)
        } else {
            // Singleton integer declarations avoid materializing an open source domain, and leave a value outside
            // the declared domains to the factors alone.
            val domains = Array(source.numIntVars) {
                IntDomain(candidate.intValue(it), candidate.intValue(it))
            }
            val point = source.withDeclaredIntDomains(SourceIntDomains.ofDomains(domains))
            support.openPointChecker(point, uncheckedSelection, cancellation, bake = false)
        } ?: return Completion.Undecided()
        val checked = points.check(Candidate(candidate, Unit), cancellation, assumptions)
        if (cancellation()) return Completion.Undecided()
        return when (checked) {
            is Verification.Accepted -> Completion.Witness(candidate)
            is Verification.Rejected -> Completion.Refuted(factorIds)
            is Verification.Indeterminate -> Completion.Undecided()
        }
    }
}

private class ParityRowKey(val vars: IntArray, val parity: Int) {
    override fun equals(other: Any?): Boolean = other is ParityRowKey &&
        parity == other.parity && vars.contentEquals(other.vars)

    override fun hashCode(): Int = 31 * vars.contentHashCode() + parity
}

// Canonical odd-multiplicity variable set and folded parity, so equivalent Xor rows match regardless of literal
// order, duplicate cancellations, or negation signs.
private fun parityRowKey(row: Xor): ParityRowKey {
    var parity = row.targetParity
    val raw = IntArray(row.literals.size)
    for (i in row.literals.indices) {
        val lit = row.literals[i]
        if (!Lit.isPositive(lit)) parity = parity xor 1
        raw[i] = Lit.variable(lit)
    }
    raw.sort()
    val odd = IntArrayList(raw.size)
    var i = 0
    while (i < raw.size) {
        val v = raw[i]
        var count = 1
        while (i + count < raw.size && raw[i + count] == v) count++
        if (count and 1 == 1) odd.add(v)
        i += count
    }
    return ParityRowKey(odd.toIntArray(), parity)
}
