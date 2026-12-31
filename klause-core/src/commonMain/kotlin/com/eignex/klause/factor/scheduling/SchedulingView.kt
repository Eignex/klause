package com.eignex.klause.factor.scheduling

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.work.CONSTRUCTION_BATCH_SIZE
import com.eignex.klause.util.work.constructionLongArray
import com.eignex.util.arrays.argsortBy
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

// A `Cumulative` with constant durations, minimum demands and the declared maximum capacity, which keeps
// every derived constraint a relaxation. Only cases `CumulativeRelaxation`, `buildCumulativeTimeIndexed`
// and `CumulativeFlowBound` all handle soundly are surfaced: a variable duration is no two-variable
// makespan link, and a presence literal makes every obligation conditional.
@InternalKlauseApi
class SchedulingView(
    val starts: IntArray,
    val durations: LongArray,
    val resources: LongArray,
    val capacity: Long,
)

@InternalKlauseApi
fun schedulingViews(problem: Problem): List<SchedulingView> {
    var result: List<SchedulingView> = emptyList()
    sequence<Unit> { result = prepareSchedulingViews(problem) }.forEach { }
    return result
}

@InternalKlauseApi
suspend fun SequenceScope<Unit>.prepareSchedulingViews(problem: Problem): List<SchedulingView> {
    var visits = 0
    val out = ArrayList<SchedulingView>()
    for (f in problem.factors) {
        if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
        when (f) {
            is Cumulative -> {
                if (f.durationVars.isNotEmpty() || f.presents.isNotEmpty() || f.starts.isEmpty()) continue
                val cap = declaredCapacityOf(problem, f) ?: continue
                val res = prepareMinimumResources(problem, f) ?: continue
                out.add(SchedulingView(f.starts, f.durations, res, cap))
            }

            else -> Unit
        }
    }
    return out
}

// Null when the model states no capacity above 0. A capacity open above states no ceiling, so the factor is
// dropped rather than capped at a search-box endpoint the model never declared.
@InternalKlauseApi
fun declaredCapacityOf(problem: Problem, f: Cumulative): Long? {
    if (f.capacityVar < 0) return f.capacity.takeIf { it > 0L }
    if (!problem.intBounds.hasUpper(f.capacityVar)) return null
    return problem.finiteIntDomain(f.capacityVar).max.takeIf { it > 0L }
}

// Null when a demand is open below: its minimum would be an invented search-box endpoint.
@InternalKlauseApi
fun minimumResourcesOf(problem: Problem, f: Cumulative): LongArray? {
    if (f.resourceVars.isEmpty()) return LongArray(f.starts.size) { i -> f.resources[i] }
    if (f.resourceVars.any { !problem.intBounds.hasLower(it) }) return null
    return LongArray(f.starts.size) { i -> problem.finiteIntDomain(f.resourceVars[i]).min }
}

@InternalKlauseApi
suspend fun SequenceScope<Unit>.prepareMinimumResources(problem: Problem, f: Cumulative): LongArray? {
    if (f.resourceVars.isEmpty()) return constructionLongArray(f.starts.size) { f.resources[it] }
    for (i in f.resourceVars.indices) {
        if (!problem.intBounds.hasLower(f.resourceVars[i])) return null
        if ((i + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
    }
    return constructionLongArray(f.starts.size) { problem.finiteIntDomain(f.resourceVars[it]).min }
}

// max over t1 of cap·t1 + Σ rᵢ·clamp(ectᵢ − t1, 0, durᵢ). The maximand is piecewise-linear in t1 with
// + → − slope changes only at the earliest starts, so the maximum over t1 ≤ max ectᵢ is at some estᵢ or
// at max ectᵢ. The sweep keeps the energy partition incrementally in O(n log n); overflow throws.
@InternalKlauseApi
fun energeticRhs(cap: Long, est: LongArray, dur: LongArray, res: LongArray): Long {
    val n = est.size
    val ect = LongArray(n) { addExact(est[it], dur[it]) }
    // A = {est ≥ t1}: full energy rᵢ·durᵢ. B = {est < t1 < ect}: rᵢ·(ectᵢ − t1). C = {ect ≤ t1}: 0.
    var fullEnergy = 0L // Σ_A rᵢ·durᵢ
    var bSumREct = 0L // Σ_B rᵢ·ectᵢ
    var bSumR = 0L // Σ_B rᵢ
    for (k in 0 until n) fullEnergy = addExact(fullEnergy, mulExact(res[k], dur[k]))

    val estOrder = argsortBy(n) { left, right -> est[left].compareTo(est[right]) }
    val ectOrder = argsortBy(n) { left, right -> ect[left].compareTo(ect[right]) }
    var ei = 0 // next est event (task entering B)
    var ci = 0 // next ect event (task leaving B for C)
    var maxEct = Long.MIN_VALUE
    for (k in 0 until n) if (ect[k] > maxEct) maxEct = ect[k]

    // Candidate left edges: the distinct earliest-starts, then the right endpoint max ectᵢ.
    var best = Long.MIN_VALUE
    var idx = 0
    while (idx <= n) {
        val t1 = if (idx < n) est[estOrder[idx]] else maxEct
        if (idx < n && idx > 0 && est[estOrder[idx]] == est[estOrder[idx - 1]]) {
            idx++
            continue // dedupe equal earliest-starts
        }
        // Advance events strictly below / at t1: est_k < t1 enters B; ect_k ≤ t1 leaves to C.
        while (ei < n && est[estOrder[ei]] < t1) {
            val k = estOrder[ei]
            fullEnergy = subExact(fullEnergy, mulExact(res[k], dur[k]))
            bSumREct = addExact(bSumREct, mulExact(res[k], ect[k]))
            bSumR = addExact(bSumR, res[k])
            ei++
        }
        while (ci < n && ect[ectOrder[ci]] <= t1) {
            val k = ectOrder[ci]
            if (est[k] < t1) { // only tasks that had entered B leave to C
                bSumREct = subExact(bSumREct, mulExact(res[k], ect[k]))
                bSumR = subExact(bSumR, res[k])
            }
            ci++
        }
        // energy(t1) = Σ_A rᵢ·durᵢ + Σ_B rᵢ·ectᵢ − t1·Σ_B rᵢ.
        val energy = addExact(fullEnergy, subExact(bSumREct, mulExact(t1, bSumR)))
        val f = addExact(mulExact(cap, t1), energy)
        if (f > best) best = f
        idx++
    }
    return best
}
