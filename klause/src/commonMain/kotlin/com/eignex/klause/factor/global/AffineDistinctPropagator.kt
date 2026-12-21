package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.global.internals.ReginGraphScratch
import com.eignex.klause.factor.global.internals.computeBoundsAllDifferent
import com.eignex.klause.factor.global.internals.reginHopcroftKarp
import com.eignex.klause.factor.global.internals.reginTarjanScc
import com.eignex.klause.factor.global.internals.reginTryAugment
import com.eignex.klause.factor.global.internals.retainMatchingRows
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

// Both the number of rows and each row's degree are bounded by the node count.
// Larger matchings use transient storage without displacing the state's scratch.
private const val RETAINED_AFFINE_GRAPH_NODES = 512

internal class AffineMatchingScratch(val n: Int) {
    val sources = Array(n) { emptyLongArray() }
    val ids = Array(n) { emptyIntArray() }
    val words = MutableLongIntMap()
    val matchVar = IntArray(n)
    val distance = IntArray(n)
    val queue = IntArray(n)
}

internal class AffineDistinctOperands(val vars: IntArray, val offsets: List<BigInt>)

internal fun AllDifferent.affineIntegerOperands(): AffineDistinctOperands? {
    if (!isAffine || activator != LinearRow.ALWAYS) return null
    val positions = operands
    if (positions.any {
            it.size != 1 || !Term.isInt(it.references.single()) ||
                it.coefficients.single() != BigFraction.ONE || it.constant.den != BIG_ONE
        }
    ) {
        return null
    }
    return AffineDistinctOperands(
        IntArray(positions.size) { Term.intVar(positions[it].references.single()) },
        positions.map { it.constant.num },
    )
}

internal fun AllDifferent.affinePropagationView(): Propagator? = affineIntegerOperands()?.let {
    AffineDistinctPropagator(it.vars, it.offsets)
}

internal class AffineDistinctPropagator(private val vars: IntArray, private val offsets: List<BigInt>) : Propagator {
    override val expensiveBake: Boolean get() = true

    private val wordOffsets = if (offsets.all { it.fitsLong() }) {
        LongArray(vars.size) { offsets[it].toLongExact() }
    } else null

    private class Cache {
        var domains: Array<IntDomain>? = null
        var matched: LongArray? = null
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? = state.propagatorFailures[this]

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        val positions = payload.copyOfRange(1, payload.size)
        if (payload[0] == 1) hallReason(state, positions, atTrail, atLevel)?.let { return it }
        return sourceReason(state, positions, atTrail, atLevel)
    }

    private fun sourceReason(state: PropagationState, positions: IntArray, atTrail: Int, atLevel: Int): IntArray {
        val out = linkedSetOf<Int>()
        fun add(lit: Int) {
            if (lit != Lit.NONE) out.add(lit)
        }
        for (v in positions.map { vars[it] }.distinct()) {
            val d = state.domainAt(v, atTrail)
            val root = state.rootDomains[v]
            add(state.boundLiteral(v, true, d.min, atTrail, atLevel))
            add(state.boundLiteral(v, false, d.max, atTrail, atLevel))
            fun hole(k: Long) {
                if (k in d.min..d.max && k in root && !state.inDomainAt(v, k, atTrail, d)) {
                    add(state.exclusionLiteral(v, k, atTrail, d))
                }
            }
            val members = root.spanOrNull(d.holeCount)
            if (members != null) members.forEach(::hole) else d.forEachHole(::hole)
        }
        return out.toIntArray()
    }

    private fun hallReason(state: PropagationState, positions: IntArray, atTrail: Int, atLevel: Int): IntArray? {
        val roots = positions.map { state.rootDomains[vars[it]].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return null }
        val domains = positions.map { state.domainAt(vars[it], atTrail) }
        val union = HashSet<BigInt>()
        for (k in positions.indices) {
            val i = positions[k]
            val d = domains[k]
            roots[k].forEach { value ->
                if (value in d.min..d.max && state.inDomainAt(vars[i], value, atTrail, d)) {
                    union.add(bigIntOf(value) + offsets[i])
                }
            }
        }
        // The Hall witness already occupies the translated union. Premises only
        // need to exclude outside values, so bounds can lift and holes inside
        // that union need no literal.
        val out = linkedSetOf<Int>()
        fun add(lit: Int) {
            if (lit != Lit.NONE) out.add(lit)
        }
        for (k in positions.indices) {
            val i = positions[k]
            val v = vars[i]
            val d = domains[k]
            val root = state.rootDomains[v]
            var lower = d.min
            while (lower > root.min) {
                val previous = root.lower(lower)
                if (bigIntOf(previous) + offsets[i] !in union) break
                lower = previous
            }
            var upper = d.max
            while (upper < root.max) {
                val next = root.higher(upper)
                if (bigIntOf(next) + offsets[i] !in union) break
                upper = next
            }
            add(state.boundLiteral(v, true, lower, atTrail, atLevel))
            add(state.boundLiteral(v, false, upper, atTrail, atLevel))
            roots[k].forEach { value ->
                if (value in d.min..d.max && !state.inDomainAt(v, value, atTrail, d) &&
                    bigIntOf(value) + offsets[i] !in union
                ) add(state.exclusionLiteral(v, value, atTrail, d))
            }
        }
        return out.toIntArray()
    }

    private fun reason(state: PropagationState, positions: IntArray, hall: Boolean = false): IntArray? {
        if (state.currentLevel == 0) return null
        val payload = intArrayOf(if (hall) 1 else 0) + positions
        return if (state.undoLogging) {
            state.lazyReason(payload)
        } else {
            explain(state, state.currentFactor, payload, state.undo.size, state.currentLevel)
        }
    }

    private fun fail(state: PropagationState, positions: IntArray, hall: Boolean = false): Boolean {
        state.propagatorFailures[this] = explain(
            state,
            state.currentFactor,
            intArrayOf(if (hall) 1 else 0) + positions,
            state.undo.size,
            state.currentLevel,
        )
        return false
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        val n = vars.size
        if (n < 2) return true
        val cache = (state.refPayload[factorId] as? Cache) ?: Cache().also { state.refPayload[factorId] = it }
        if (cache.domains?.let { old -> vars.indices.all { old[it] === state.intDomains[vars[it]] } } ==
            true
        ) {
            return true
        }
        val domains = Array(n) { state.intDomains[vars[it]] }
        val enumerable = domains.all { it.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null }
        val result = if (enumerable && wordOffsets != null && translationsFit(domains, wordOffsets)) {
            matching(state, cache, domains, wordOffsets)
        } else {
            val lo = List(n) { bigIntOf(domains[it].min) + offsets[it] }
            val hi = List(n) { bigIntOf(domains[it].max) + offsets[it] }
            val origin = lo.reduce { a, b -> if (a < b) a else b }
            val ceiling = hi.reduce { a, b -> if (a > b) a else b }
            val compact = (ceiling - origin).fitsLong()
            if (enumerable) {
                // Even translations outside Long can share a compact coordinate system.
                val bases = if (compact) LongArray(n) { (lo[it] - origin).toLongExact() } else null
                matching(state, cache, domains, bases, relative = true)
            } else {
                bounds(state, lo, hi, origin, compact)
            }
        }
        cache.domains = if (result && vars.indices.all { domains[it] === state.intDomains[vars[it]] }) domains else null
        return result
    }

    private fun bounds(
        state: PropagationState,
        lo: List<BigInt>,
        hi: List<BigInt>,
        origin: BigInt,
        compact: Boolean,
    ): Boolean {
        val all = IntArray(vars.size) { it }
        if (!compact) return fixed(state, lo, hi)
        val lower = LongArray(vars.size) { (lo[it] - origin).toLongExact() }
        val upper = LongArray(vars.size) { (hi[it] - origin).toLongExact() }
        val newLower = lower.copyOf()
        val newUpper = upper.copyOf()
        if (!computeBoundsAllDifferent(lower, upper, newLower, newUpper)) return fail(state, all)
        for (i in vars.indices) {
            if (newLower[i] > lower[i] && !state.tightenIntMin(
                    vars[i],
                    (origin + bigIntOf(newLower[i]) - offsets[i]).toLongExact(),
                    reason(state, all),
                )
            ) {
                return fail(state, all)
            }
            if (newUpper[i] < upper[i] && !state.tightenIntMax(
                    vars[i],
                    (origin + bigIntOf(newUpper[i]) - offsets[i]).toLongExact(),
                    reason(state, all),
                )
            ) {
                return fail(state, all)
            }
        }
        return fixed(state, lo, hi)
    }

    private fun fixed(state: PropagationState, lo: List<BigInt>, hi: List<BigInt>): Boolean {
        val owners = HashMap<BigInt, Int>()
        for (i in vars.indices) {
            if (lo[i] != hi[i]) continue
            val previous = owners.put(lo[i], i)
            if (previous != null) return fail(state, intArrayOf(previous, i), hall = true)
        }
        for ((value, owner) in owners) {
            for (i in vars.indices) {
                if (i == owner) continue
                val source = value - offsets[i]
                if (source.fitsLong() && !state.excludeIntValue(
                        vars[i],
                        source.toLongExact(),
                        reason(state, intArrayOf(owner), hall = true),
                    )
                ) {
                    return fail(state, intArrayOf(owner, i))
                }
            }
        }
        return true
    }

    // Translation is monotone. Checking both endpoints covers every member, including sparse domains.
    private fun translationsFit(domains: Array<IntDomain>, shifts: LongArray): Boolean =
        domains.indices.all { i ->
            addExactOrNull(domains[i].min, shifts[i]) != null && addExactOrNull(domains[i].max, shifts[i]) != null
        }

    private fun matching(
        state: PropagationState,
        cache: Cache,
        domains: Array<IntDomain>,
        shifts: LongArray?,
        relative: Boolean = false,
    ): Boolean {
        val n = vars.size
        val scratch = if (retainMatchingRows(n) { domains[it].values.size }) {
            state.affineMatchingScratch?.takeIf { it.n == n }
                ?: AffineMatchingScratch(n).also { state.affineMatchingScratch = it }
        } else {
            AffineMatchingScratch(n)
        }
        val sourceValues = scratch.sources
        val values = scratch.ids
        val words = scratch.words
        words.clear()
        val wide = if (shifts == null) HashMap<BigInt, Int>() else null
        var count = 0
        for (i in vars.indices) {
            val span = domains[i].values
            if (sourceValues[i].size != span.size) {
                sourceValues[i] = LongArray(span.size)
                values[i] = IntArray(span.size)
            }
            val start = if (relative) domains[i].min else 0L
            var k = 0
            span.forEachValue { source ->
                sourceValues[i][k] = source
                values[i][k++] = if (shifts != null) {
                    val value = shifts[i] + (source - start)
                    val old = words.getOrDefault(value, -1)
                    if (old >= 0) old else count++.also { words.put(value, it) }
                } else {
                    checkNotNull(wide).getOrPut(bigIntOf(source) + offsets[i]) { count++ }
                }
            }
        }
        val all = IntArray(n) { it }
        if (count < n) return fail(state, all, hall = true)
        val matchVar = scratch.matchVar
        matchVar.fill(-1)
        val matchVal = IntArray(count) { -1 }
        cache.matched?.let { old ->
            for (i in vars.indices) {
                val k = sourceValues[i].indexOf(old[i])
                if (k < 0) continue
                val id = values[i][k]
                if (matchVal[id] >= 0) continue
                matchVar[i] = id
                matchVal[id] = i
            }
        }
        if (!reginHopcroftKarp(n, values, matchVar, matchVal, scratch.distance, scratch.queue)) {
            val first = matchVar.indexOf(-1)
            val visited = BooleanArray(count)
            reginTryAugment(first, values, matchVar, matchVal, visited)
            val hall = IntArrayList()
            hall.add(first)
            for (id in visited.indices) {
                if (visited[id] && matchVal[id] >= 0) hall.add(matchVal[id])
            }
            return fail(state, hall.toIntArray(), hall = true)
        }
        val total = n + count
        val graph = if (total <= RETAINED_AFFINE_GRAPH_NODES) {
            state.affineDistinctGraph ?: ReginGraphScratch().also { state.affineDistinctGraph = it }
        } else {
            ReginGraphScratch()
        }
        val (adj, reverse) = graph.buffers(total)
        for (i in vars.indices) {
            for (id in values[i]) {
                val from = if (matchVar[i] == id) n + id else i
                val to = if (matchVar[i] == id) i else n + id
                adj[from].add(to)
                reverse[to].add(from)
            }
        }
        val reached = BooleanArray(total)
        val queue = IntArray(total)
        var head = 0
        var tail = 0
        for (id in matchVal.indices) {
            if (matchVal[id] >= 0) continue
            reached[n + id] = true
            queue[tail++] = n + id
        }
        while (head < tail) {
            val neighbors = reverse[queue[head++]]
            for (k in 0 until neighbors.size) {
                val next = neighbors[k]
                if (reached[next]) continue
                reached[next] = true
                queue[tail++] = next
            }
        }
        val scc = state.reginTarjanScc(adj, total)
        val reasons = if (state.currentLevel == 0) null else HashMap<Int, IntArray?>()
        for (i in vars.indices) {
            for (k in values[i].indices) {
                val id = values[i][k]
                val node = n + id
                if (matchVar[i] == id || reached[node] || scc[i] == scc[node]) continue
                val ant = reasons?.getOrPut(scc[node]) { reason(state, hall(adj, node, n, total), hall = true) }
                if (!state.excludeIntValue(vars[i], sourceValues[i][k], ant)) return fail(state, all)
            }
        }
        cache.matched = LongArray(n) { i -> sourceValues[i][values[i].indexOf(matchVar[i])] }
        return true
    }

    private fun hall(adj: Array<IntArrayList>, start: Int, n: Int, total: Int): IntArray {
        val seen = BooleanArray(total)
        val queue = IntArray(total)
        val positions = IntArrayList()
        var head = 0
        var tail = 1
        queue[0] = start
        seen[start] = true
        while (head < tail) {
            val node = queue[head++]
            if (node < n) positions.add(node)
            val neighbors = adj[node]
            for (k in 0 until neighbors.size) {
                val next = neighbors[k]
                if (seen[next]) continue
                seen[next] = true
                queue[tail++] = next
            }
        }
        return positions.toIntArray()
    }
}
