package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.global.internals.ReginGraphScratch
import com.eignex.klause.factor.global.internals.ReginReachability
import com.eignex.klause.factor.global.internals.computeBoundsAllDifferent
import com.eignex.klause.factor.global.internals.fixedHallReason
import com.eignex.klause.factor.global.internals.forEachMatchedArc
import com.eignex.klause.factor.global.internals.reginHallViolator
import com.eignex.klause.factor.global.internals.reginHopcroftKarp
import com.eignex.klause.factor.global.internals.reginTarjanScc
import com.eignex.klause.factor.global.internals.retainMatchingRows
import com.eignex.klause.factor.global.internals.withHallScratch
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.LAZY_PAYLOAD
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.lazyReasonSlots
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

internal class AffineMatchingScratch(val n: Int) {
    val sources = Array(n) { emptyLongArray() }
    val ids = Array(n) { emptyIntArray() }
    val words = MutableLongIntMap()
    private var byOffset = emptyIntArray()
    val matchVar = IntArray(n)
    val distance = IntArray(n)
    val queue = IntArray(n)

    var origin = 0L
        private set

    fun compactIds(domains: Array<IntDomain>, shifts: LongArray): IntArray? {
        var lower = Long.MAX_VALUE
        var upper = Long.MIN_VALUE
        for (i in domains.indices) {
            lower = minOf(lower, domains[i].min + shifts[i])
            upper = maxOf(upper, domains[i].max + shifts[i])
        }
        // A negative difference means the distance between the endpoints overflowed Long.
        val extent = upper - lower
        if (extent !in 0L until RETAINED_AFFINE_GRAPH_NODES.toLong()) return null
        origin = lower
        val size = extent.toInt() + 1
        if (byOffset.size < size) byOffset = IntArray(size)
        byOffset.fill(-1, 0, size)
        return byOffset
    }
}

internal class AffineDistinctOperands(val vars: IntArray, val offsets: List<BigInt>)

internal fun AllDifferent.affineIntegerOperands(): AffineDistinctOperands? {
    if (!isAffine || activator != LinearRow.ALWAYS) return null
    val positions = operands
    if (positions.any {
            it.size != 1 || !Term.isInt(it.references.single()) ||
                it.coefficients.single() != BigFraction.ONE || !it.constant.isInteger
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
        if (positions.size == 1) {
            val v = vars[positions[0]]
            val d = state.domainAt(v, atTrail)
            if (d.isFixed) return state.fixedHallReason(v, d.min, atTrail, atLevel)
        }
        val roots = positions.map { state.rootDomains[vars[it]].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) ?: return null }
        val domains = positions.map { state.domainAt(vars[it], atTrail) }
        // Lifting can inspect values outside the historical bounds. Check the full root endpoints.
        val shifts = wordOffsets?.takeIf { words ->
            positions.all { i ->
                val root = state.rootDomains[vars[i]]
                addExactOrNull(root.min, words[i]) != null && addExactOrNull(root.max, words[i]) != null
            }
        }
        val wide = if (shifts == null) HashSet<BigInt>() else null
        return state.withHallScratch {
            for (k in positions.indices) {
                val i = positions[k]
                val d = domains[k]
                roots[k].forEachValue { value ->
                    if (value in d.min..d.max && state.inDomainAt(vars[i], value, atTrail, d)) {
                        if (shifts != null) values.add(value + shifts[i])
                        else checkNotNull(wide).add(bigIntOf(value) + offsets[i])
                    }
                }
            }
            fun occupied(i: Int, value: Long): Boolean =
                if (shifts != null) value + shifts[i] in values else bigIntOf(value) + offsets[i] in checkNotNull(wide)

            // Values occupied by the Hall witness need no exclusion premise.
            for (k in positions.indices) {
                val i = positions[k]
                val v = vars[i]
                val d = domains[k]
                val root = state.rootDomains[v]
                var lower = d.min
                while (lower > root.min && occupied(i, root.lower(lower))) lower = root.lower(lower)
                var upper = d.max
                while (upper < root.max && occupied(i, root.higher(upper))) upper = root.higher(upper)
                add(state.boundLiteral(v, true, lower, atTrail, atLevel))
                add(state.boundLiteral(v, false, upper, atTrail, atLevel))
                roots[k].forEachValue { value ->
                    if (value in d.min..d.max && !state.inDomainAt(v, value, atTrail, d) && !occupied(i, value)) {
                        add(state.exclusionLiteral(v, value, atTrail, d))
                    }
                }
            }
        }
    }

    private fun reason(state: PropagationState, positions: IntArray, hall: Boolean = false): IntArray? {
        if (state.currentLevel == 0) return null
        val tag = if (hall) 1 else 0
        if (!state.undoLogging) {
            return explain(state, state.currentFactor, intArrayOf(tag) + positions, state.undo.size, state.currentLevel)
        }
        val reason = state.lazyReasonSlots(positions.size + 1)
        reason[LAZY_PAYLOAD] = tag
        positions.copyInto(reason, LAZY_PAYLOAD + 1)
        return reason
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
        val compact = if (shifts != null && !relative) scratch.compactIds(domains, shifts) else null
        val origin = scratch.origin
        val words = scratch.words
        if (compact == null) words.clear()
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
                    if (compact != null) {
                        val index = (value - origin).toInt()
                        val old = compact[index]
                        if (old >= 0) old else count++.also { compact[index] = it }
                    } else {
                        val old = words.getOrDefault(value, -1)
                        if (old >= 0) old else count++.also { words.put(value, it) }
                    }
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
        if (!reginHopcroftKarp(n, values, matchVar, matchVal, scratch.distance, scratch.queue, state)) {
            return fail(state, reginHallViolator(values, matchVar, matchVal, state = state), hall = true)
        }
        val total = n + count
        val graph = if (total <= RETAINED_AFFINE_GRAPH_NODES) {
            state.affineDistinctGraph ?: ReginGraphScratch().also { state.affineDistinctGraph = it }
        } else {
            ReginGraphScratch()
        }
        val (adj, reverse) = graph.buffers(total)
        forEachMatchedArc(n, values, { matchVar[it] }) { from, to ->
            adj[from].add(to)
            reverse[to].add(from)
        }
        val reached = ReginReachability(n, total)
        reached.markFreePaths(reverse) { matchVal[it] < 0 }
        val scc = state.reginTarjanScc(adj, total)
        val reasons = if (state.currentLevel == 0) null else HashMap<Int, IntArray?>()
        for (i in vars.indices) {
            for (k in values[i].indices) {
                val id = values[i][k]
                val node = n + id
                if (matchVar[i] == id || reached[node] || scc[i] == scc[node]) continue
                val ant = reasons?.getOrPut(scc[node]) { reason(state, reached.hall(node, adj), hall = true) }
                if (!state.excludeIntValue(vars[i], sourceValues[i][k], ant)) return fail(state, all)
            }
        }
        cache.matched = LongArray(n) { i -> sourceValues[i][values[i].indexOf(matchVar[i])] }
        return true
    }
}
