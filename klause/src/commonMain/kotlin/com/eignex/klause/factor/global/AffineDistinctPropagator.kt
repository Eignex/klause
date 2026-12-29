package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.global.internals.ReginCache
import com.eignex.klause.factor.global.internals.ReginValueIndex
import com.eignex.klause.factor.global.internals.computeBoundsAllDifferent
import com.eignex.klause.factor.global.internals.fixedHallReason
import com.eignex.klause.factor.global.internals.reginIncremental
import com.eignex.klause.factor.global.internals.withHallScratch
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.LAZY_PAYLOAD
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.lazyReasonSlots
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.toLongExact

internal class AffineMatchingScratch {
    val owners = MutableLongIntMap()
}

// Coordinates are anchored at the root so a hole, a new bound or undo cannot
// change the meaning of an id in the reversible matching.
private class AffineValueIndex(
    domains: Array<IntDomain>,
    private val offsets: List<BigInt>,
    private val shifts: LongArray?,
) : ReginValueIndex {
    private val wide = if (shifts == null) HashMap<BigInt, Int>() else null
    private val words = MutableLongIntMap()
    private val origin: Long
    private val compact: IntArray
    override var size = 0
        private set

    init {
        origin = if (shifts == null) 0L else domains.indices.minOf { domains[it].min + shifts[it] }
        val extent = if (shifts == null) -1L else domains.indices.maxOf { domains[it].max + shifts[it] } - origin
        // A negative extent includes a distance that overflows Long.
        compact = if (extent in 0L until RETAINED_AFFINE_GRAPH_NODES.toLong()) IntArray(extent.toInt() + 1) { -1 }
        else emptyIntArray()
    }

    override fun idFor(row: Int, source: Long): Int {
        if (shifts == null) return checkNotNull(wide).getOrPut(bigIntOf(source) + offsets[row]) { size++ }
        val value = source + shifts[row]
        if (compact.isNotEmpty()) {
            val k = (value - origin).toInt()
            val old = compact[k]
            return if (old >= 0) old else size++.also { compact[k] = it }
        }
        val old = words.getOrDefault(value, -1)
        return if (old >= 0) old else size++.also { words.put(value, it) }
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

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? = state.failureReason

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
        state.failureReason = explain(
            state,
            state.currentFactor,
            intArrayOf(if (hall) 1 else 0) + positions,
            state.undo.size,
            state.currentLevel,
        )
        return false
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val n = vars.size
        if (n < 2) return true
        val cache = (state.refPayload[factorId] as? ReginCache) ?: run {
            val roots = Array(n) { state.rootDomains[vars[it]] }
            val shifts = wordOffsets?.takeIf { translationsFit(roots, it) }
            val index = AffineValueIndex(roots, offsets, shifts)
            ReginCache(index) { current, hall -> reason(current, hall, hall = true) }.also {
                state.refPayload[factorId] = it
            }
        }
        if (cache.fixpointHolds(state, vars)) return true
        val domains = Array(n) { state.intDomains[vars[it]] }
        if (domains.all { it.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null }) {
            val singles = cache.newlyFixed(state, vars)
            if (!singles.isEmpty()) {
                if (wordOffsets != null && translationsFit(domains, wordOffsets)) {
                    if (!filterFixedWords(state, singles, wordOffsets)) return false
                    if (singles.size == n) return true
                } else {
                    val lo = List(n) { bigIntOf(domains[it].min) + offsets[it] }
                    val hi = List(n) { bigIntOf(domains[it].max) + offsets[it] }
                    if (!fixed(state, lo, hi)) return false
                }
            }
            val hall = reginIncremental(state, vars, cache, emptyIntArray(), null) ?: return true
            return fail(state, hall, hall = true)
        }
        val lo = List(n) { bigIntOf(domains[it].min) + offsets[it] }
        val hi = List(n) { bigIntOf(domains[it].max) + offsets[it] }
        val origin = lo.reduce { a, b -> if (a < b) a else b }
        val ceiling = hi.reduce { a, b -> if (a > b) a else b }
        return bounds(state, lo, hi, origin, (ceiling - origin).fitsLong())
    }

    private fun filterFixedWords(state: PropagationState, singles: IntArrayList, shifts: LongArray): Boolean {
        if (singles.size == vars.size) {
            val scratch = state.affineMatchingScratch
                ?: AffineMatchingScratch().also { state.affineMatchingScratch = it }
            val owners = scratch.owners
            owners.clear()
            for (i in vars.indices) {
                val value = state.intDomains[vars[i]].min + shifts[i]
                val previous = owners.getOrDefault(value, -1)
                if (previous >= 0) return fail(state, intArrayOf(previous, i), hall = true)
                owners.put(value, i)
            }
            return true
        }
        for (k in 0 until singles.size) {
            val owner = singles[k]
            val value = state.intDomains[vars[owner]].min + shifts[owner]
            for (i in vars.indices) {
                if (i == owner) continue
                val source = subExactOrNull(value, shifts[i]) ?: continue
                val domain = state.intDomains[vars[i]]
                if (source !in domain) continue
                if (domain.isFixed ||
                    !state.excludeIntValue(vars[i], source, reason(state, intArrayOf(owner), hall = true))
                ) {
                    return fail(state, intArrayOf(owner, i), hall = true)
                }
            }
        }
        return true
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
}
