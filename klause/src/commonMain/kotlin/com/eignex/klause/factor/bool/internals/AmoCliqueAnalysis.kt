package com.eignex.klause.factor.bool.internals

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

// Base cliques from single factors: a cardinality with max 1, a binary clause `(l1 ∨ l2)` as at most one
// of `{¬l1, ¬l2}`, and a positive-weight knapsack's heaviest literals.
internal fun amoCliques(factors: List<Factor>): List<Set<Int>> = collectCliques(factors, includeKnapsacks = true)

// A knapsack-implied clique holds only while its knapsack is present, so redundancy elimination must not
// drop a knapsack by one; this set excludes them.
internal fun persistentAmoCliques(factors: List<Factor>): List<Set<Int>> = collectCliques(
    factors,
    includeKnapsacks = false,
)

private fun collectCliques(
    factors: List<Factor>,
    includeKnapsacks: Boolean,
    scan: ScanMeter? = null,
): List<Set<Int>> {
    val cliques = ArrayList<Set<Int>>()
    for (f in factors) {
        if (scan?.visit(CLIQUE_COLLECTION_WORK_PER_FACTOR) == false) return emptyList()
        when {
            f is Cardinality && f.max == 1 -> {
                val literals = f.distinctLiterals
                if (scan?.visit(literals.size * CLIQUE_COLLECTION_WORK_PER_LITERAL) == false) return emptyList()
                cliques.add(literals.toHashSet())
            }

            f is Clause && f.literals.size == 2 -> {
                if (scan?.visit(2 * CLIQUE_COLLECTION_WORK_PER_LITERAL) == false) return emptyList()
                cliques.add(hashSetOf(Lit.negate(f.literals[0]), Lit.negate(f.literals[1])))
            }

            includeKnapsacks && f is PseudoBoolean -> pbKnapsackClique(f)?.let { cliques.add(it) }
        }
    }
    return cliques
}

// Only `≤` and `=` bound the activity from above.
private fun pbKnapsackClique(pb: PseudoBoolean): Set<Int>? {
    val constants = pb.integerConstants ?: return null
    if (!permitsLongPseudoBoolean(constants)) return null
    if (pb.op != PbOp.LE && pb.op != PbOp.EQ) return null
    if (pb.literals.size < 2 || pb.bound < 0) return null
    val order = argsortBy(pb.size) { a, b -> constants.coeff(a).compareTo(constants.coeff(b)) }
    for (i in order) if (constants.coeff(i) <= 0) return null
    // The suffix from the first index whose pair-sum with its neighbour exceeds the bound is a clique:
    // its two smallest members already exceed b, so every pair does too.
    val b = pb.bound
    for (start in 0 until order.size - 1) {
        if (constants.coeff(order[start]) + constants.coeff(order[start + 1]) > b) {
            val clique = HashSet<Int>(order.size - start)
            for (k in start until order.size) clique.add(pb.literals[order[k]])
            return if (clique.size >= 2) clique else null
        }
    }
    return null
}

internal fun maximalAmoCliques(factors: List<Factor>, cancellation: ExecutionControl =
    ExecutionControl.Never): List<Set<Int>> =
    mergeCliques(amoCliques(factors).also { cancellation.chargeCollection(factors, it) }, cancellation)

internal fun maximalPersistentAmoCliques(
    factors: List<Factor>,
    cancellation: ExecutionControl = ExecutionControl.Never,
    fundWork: ((Long) -> Boolean)? = null,
): List<Set<Int>> {
    if (fundWork == null) {
        val cliques = persistentAmoCliques(factors)
        cancellation.chargeCollection(factors, cliques)
        return mergeCliques(cliques, cancellation)
    }
    val cliques = ScanMeter(cancellation).use { scan ->
        collectCliques(factors, includeKnapsacks = false, scan).takeIf { scan.check() }
    } ?: return emptyList()
    return maximalPersistentAmoCliquesFromBase(cliques, cancellation, fundWork)
}

internal fun maximalPersistentAmoCliquesFromBase(
    cliques: List<Set<Int>>,
    cancellation: ExecutionControl = ExecutionControl.Never,
    fundWork: ((Long) -> Boolean)? = null,
    slotCountForCharge: Int = 0,
): List<Set<Int>> {
    if (fundWork == null) {
        cancellation.charge(CLIQUE_MERGE_WORK_WEIGHT * (slotCountForCharge + cliques.sumOf { it.size.toLong() }))
        return mergeCliques(cliques, cancellation)
    }
    if (cliques.size >= 2 && !fundWork(cliques.sumOf { it.size.toLong() } * CLIQUE_GRAPH_WORK_PER_MEMBERSHIP)) {
        return emptyList()
    }
    return ScanMeter(cancellation).use { mergeCliques(cliques, cancellation, fundWork, it) }
}

// Collection visits every factor and hashes every base clique member.
private fun ExecutionControl.chargeCollection(factors: List<Factor>, cliques: List<Set<Int>>) {
    charge(CLIQUE_MERGE_WORK_WEIGHT * (factors.size + cliques.sumOf { it.size.toLong() }))
}

// Greedy extension is sound because a literal joins only when it conflicts with every current member. A
// clique whose extension is stopped by cancellation or budget is kept as it came in, losing strength, never soundness.
// Clique merging as in Achterberg, Bixby, Gu, Rothberg and Weninger, "Presolve Reductions in Mixed Integer
// Programming", INFORMS J. Comput. 2020, https://doi.org/10.1287/ijoc.2018.0857.
internal fun mergeCliques(
    cliques: List<Set<Int>>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<Set<Int>> = ScanMeter(cancellation).use { mergeCliques(cliques, cancellation, null, it) }

@Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "LongMethod", "ReturnCount")
private fun mergeCliques(
    cliques: List<Set<Int>>,
    cancellation: ExecutionControl,
    fundWork: ((Long) -> Boolean)?,
    work: ScanMeter,
): List<Set<Int>> {
    if (cliques.size < 2) return cliques
    if (cancellation()) return if (fundWork != null) emptyList() else cliques
    val graph = ConflictGraph(cliques)
    val grown = ArrayList<Set<Int>>(cliques.size)
    var stopped = false
    for (i in cliques.indices) {
        val clique = cliques[i]
        if (!stopped && i > 0 && (i and CLIQUE_MERGE_CANCEL_POLL_MASK) == 0 && cancellation()) stopped = true
        if (stopped || work.stopped) {
            if (fundWork != null) return emptyList()
            stopped = true
            grown.add(clique)
            continue
        }
        val candidates = if (fundWork != null) {
            val cost = graph.extensionCost(clique)
            if (!fundWork(saturatedMul(CLIQUE_SOURCE_NEIGHBOUR_WORK_WEIGHT, cost))) return emptyList()
            graph.commonNeighbours(clique, null, 0L)
        } else {
            graph.commonNeighbours(clique, work, CLIQUE_MERGE_WORK_WEIGHT)
        }
        if (candidates == null) {
            if (fundWork != null) return emptyList()
            stopped = true
            grown.add(clique)
            continue
        }
        if (fundWork != null && !fundWork(saturatedMul(CLIQUE_MERGE_WORK_WEIGHT, candidates.size.toLong()))) {
            return emptyList()
        }
        val members = clique.toHashSet()
        // Candidates: lits adjacent to every base member, taken in id order for determinism. Each
        // one is then re-checked against the members added before it, which the candidate set of the
        // *base* clique does not account for.
        for (c in candidates) {
            if (fundWork == null && !work.visit(CLIQUE_MERGE_WORK_WEIGHT)) {
                stopped = true
                break
            }
            if (work.stopped) {
                stopped = true
                break
            }
            if (members.all { it == c || graph.adjacent(it, c, work) }) members.add(c)
            if (work.stopped) {
                stopped = true
                break
            }
        }
        work.flush()
        if (fundWork != null && work.stopped) return emptyList()
        grown.add(members)
    }
    if (stopped || work.stopped) return if (fundWork != null) emptyList() else grown
    if (fundWork != null) {
        val pruneWork = saturatedMul(CLIQUE_SOURCE_PRUNE_WORK_PER_MEMBERSHIP, grown.sumOf { it.size.toLong() })
        if (!fundWork(pruneWork)) return emptyList()
    }
    val pruneUnit = if (fundWork == null) CLIQUE_MERGE_WORK_WEIGHT else CLIQUE_SOURCE_PRUNE_WORK_PER_MEMBERSHIP
    return dropSubsumedCliques(grown, work, pruneUnit, stopReturnsEmpty = fundWork != null)
}

// In descending size every strict superset is already kept, and it must contain every member, so probing
// only the kept cliques of the member held by the fewest avoids the all-pairs scan.
@Suppress("NestedBlockDepth", "ReturnCount")
private fun dropSubsumedCliques(
    grown: List<Set<Int>>,
    work: ScanMeter,
    pruneUnit: Long,
    stopReturnsEmpty: Boolean,
): List<Set<Int>> {
    val sorted = grown.distinct().sortedByDescending { it.size }
    val kept = ArrayList<Set<Int>>(sorted.size)
    val keptWith = MutableIntObjectMap<IntArrayList>()
    for (idx in sorted.indices) {
        val c = sorted[idx]
        var probe: IntArrayList? = null
        var unheld = false
        for (l in c) {
            val here = keptWith[l]
            if (here == null) {
                unheld = true
                break
            }
            if (probe == null || here.size < probe.size) probe = here
        }
        val holder = if (unheld) null else probe
        var subsumed = false
        if (holder != null) {
            for (h in 0 until holder.size) {
                if (!work.visit(pruneUnit)) {
                    if (stopReturnsEmpty) return emptyList()
                    for (rest in idx until sorted.size) kept.add(sorted[rest])
                    return kept
                }
                val k = kept[holder[h]]
                if (k.size > c.size) {
                    var allPresent = true
                    for (literal in c) {
                        if (!work.visit(pruneUnit)) {
                            if (stopReturnsEmpty) return emptyList()
                            for (rest in idx until sorted.size) kept.add(sorted[rest])
                            return kept
                        }
                        if (literal !in k) {
                            allPresent = false
                            break
                        }
                    }
                    if (allPresent) {
                        subsumed = true
                        break
                    }
                }
            }
        }
        if (subsumed) continue
        val id = kept.size
        kept.add(c)
        for (l in c) keptWith.getOrPut(l) { IntArrayList() }.add(id)
    }
    return kept
}

// Held as clique membership rather than adjacency: two literals conflict exactly when some clique holds
// both, so membership needs `Σ|clique|` space where adjacency needs `Σ|clique|²`, which one wide
// at-most-one turns into heap exhaustion. CSR arrays in both directions let neighbour sweeps operate
// on dense literal positions while adjacency checks merge ascending clique ids.
private class ConflictGraph(cliques: List<Set<Int>>) {
    private val positionOf = MutableIntIntMap()
    private val cliqueStart: IntArray
    private val cliquesOf: IntArray
    private val memberStart = IntArray(cliques.size + 1)
    private val membersOf: IntArray
    private val literalAt: IntArray

    // Stamps avoid clearing `adjacentCount` and `countedFor` between calls, so an interrupted neighbour sweep
    // leaves no stale state.
    private val adjacentCount: IntArray
    private val countStamp: IntArray
    private val countedFor: IntArray
    private var callStamp = 0
    private var stamp = 0

    // Summed size of the base cliques containing each literal, for source-budget upfront admission.
    private val visitCost: LongArray

    init {
        var next = 0
        for ((id, clique) in cliques.withIndex()) {
            memberStart[id + 1] = memberStart[id] + clique.size
            for (u in clique) if (!positionOf.containsKey(u)) positionOf.put(u, next++)
        }
        val litCount = next
        cliqueStart = IntArray(litCount + 1)
        visitCost = LongArray(litCount)
        literalAt = IntArray(litCount)
        membersOf = IntArray(memberStart.last())
        for ((id, clique) in cliques.withIndex()) {
            var at = memberStart[id]
            for (u in clique) {
                val position = positionOf.getOrDefault(u, 0)
                membersOf[at++] = position
                literalAt[position] = u
                cliqueStart[position + 1]++
                visitCost[position] += clique.size
            }
        }
        for (p in 0 until litCount) cliqueStart[p + 1] += cliqueStart[p]
        val fill = cliqueStart.copyOf(litCount)
        cliquesOf = IntArray(cliqueStart[litCount])
        for (id in cliques.indices) {
            for (i in memberStart[id] until memberStart[id + 1]) cliquesOf[fill[membersOf[i]]++] = id
        }
        adjacentCount = IntArray(litCount)
        countStamp = IntArray(litCount)
        countedFor = IntArray(litCount)
    }

    fun extensionCost(clique: Set<Int>): Long {
        var cost = 0L
        for (u in clique) {
            val pu = positionOf.getOrDefault(u, -1)
            if (pu >= 0) cost = saturatedAdd(cost, saturatedMul(2L, visitCost[pu]))
        }
        return cost
    }

    // Both slices are ascending, so this is a merge.
    fun adjacent(u: Int, v: Int, work: ScanMeter): Boolean {
        val pu = positionOf.getOrDefault(u, -1)
        val pv = positionOf.getOrDefault(v, -1)
        if (pu < 0 || pv < 0) return false
        var i = cliqueStart[pu]
        var j = cliqueStart[pv]
        val endI = cliqueStart[pu + 1]
        val endJ = cliqueStart[pv + 1]
        while (i < endI && j < endJ) {
            if (!work.visit(CLIQUE_MERGE_WORK_WEIGHT)) return false
            val a = cliquesOf[i]
            val b = cliquesOf[j]
            when {
                a == b -> return true
                a < b -> i++
                else -> j++
            }
        }
        return false
    }

    // Ascending so the greedy extension is deterministic. Sweeping containing cliques rather than
    // intersecting neighbour sets keeps the working set to literals reachable from the clique.
    fun commonNeighbours(clique: Set<Int>, work: ScanMeter?, weight: Long): IntArray? {
        // Any member present in no other base clique has no external neighbours, so no literal can join.
        for (u in clique) {
            if (work != null && !work.visit(weight)) return null
            val pu = positionOf.getOrDefault(u, -1)
            if (pu < 0 || cliqueStart[pu + 1] - cliqueStart[pu] <= 1) return emptyIntArray()
        }
        val common = IntArrayList()
        if (++callStamp == 0) {
            countStamp.fill(0)
            callStamp = 1
        }
        val call = callStamp
        for (u in clique) {
            if (++stamp == 0) {
                countedFor.fill(0)
                stamp = 1
            }
            val currentStamp = stamp
            val pu = positionOf.getOrDefault(u, -1)
            if (pu < 0) continue
            for (i in cliqueStart[pu] until cliqueStart[pu + 1]) {
                val cid = cliquesOf[i]
                val start = memberStart[cid]
                val end = memberStart[cid + 1]
                var j = start
                while (j < end) {
                    val chunkEnd = minOf(end, j + 4096)
                    if (work != null && !work.visit(saturatedMul(weight, (chunkEnd - j).toLong()))) return null
                    while (j < chunkEnd) {
                        val pw = membersOf[j++]
                        if (countedFor[pw] != currentStamp) {
                            countedFor[pw] = currentStamp
                            val next = if (countStamp[pw] == call) adjacentCount[pw] + 1 else 1
                            countStamp[pw] = call
                            adjacentCount[pw] = next
                            if (next == clique.size) {
                                val w = literalAt[pw]
                                if (w !in clique) common.add(w)
                            }
                        }
                    }
                }
            }
        }
        return common.toIntArray().apply { sort() }
    }
}
