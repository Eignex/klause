package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.global.internals.HallHoles
import com.eignex.klause.factor.global.internals.ReginCache
import com.eignex.klause.factor.global.internals.ReginValueIndex
import com.eignex.klause.factor.global.internals.citeHallBound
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
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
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

// Retain a representative source edge per id. Wide coordinates are reconstructed
// from the factor only while comparing members of the same hash bucket.
private class WideAffineValueIndex(private val translate: (Int, Long) -> BigInt) : ReginValueIndex {
    private val heads = MutableIntIntMap()
    private val rows = IntArrayList()
    private val sources = LongArrayList()
    private val next = IntArrayList()
    override val size: Int get() = rows.size

    override fun findId(row: Int, source: Long): Int {
        val value = translate(row, source)
        var id = heads.getOrDefault(value.hashCode(), -1)
        while (id >= 0) {
            if (value == translate(rows[id], sources[id])) return id
            id = next[id]
        }
        return -1
    }

    override fun idFor(row: Int, source: Long): Int {
        val value = translate(row, source)
        val hash = value.hashCode()
        val first = heads.getOrDefault(hash, -1)
        var id = first
        while (id >= 0) {
            if (value == translate(rows[id], sources[id])) return id
            id = next[id]
        }
        id = size
        heads.put(hash, id)
        rows.add(row)
        sources.add(source)
        next.add(first)
        return id
    }
}

// Coordinates are anchored at the root so a hole, a new bound or undo cannot
// change the meaning of an id in the reversible matching.
private class AffineValueIndex(
    domains: Array<IntDomain>,
    private val shifts: LongArray,
) : ReginValueIndex {
    private val words = MutableLongIntMap()
    private val valueOfId = LongArrayList()
    private val origin: Long
    private val compact: IntArray
    override val size: Int get() = valueOfId.size

    init {
        origin = domains.indices.minOf { domains[it].min + shifts[it] }
        val extent = domains.indices.maxOf { domains[it].max + shifts[it] } - origin
        // A negative extent includes a distance that overflows Long.
        compact = if (extent in 0L until RETAINED_AFFINE_GRAPH_NODES.toLong()) IntArray(extent.toInt() + 1) { -1 }
        else emptyIntArray()
    }

    override fun findId(row: Int, source: Long): Int {
        val value = source + shifts[row]
        if (compact.isNotEmpty()) {
            val offset = value - origin
            return if (offset in 0L until compact.size.toLong()) compact[offset.toInt()] else -1
        }
        return words.getOrDefault(value, -1)
    }

    override fun idFor(row: Int, source: Long): Int {
        val value = source + shifts[row]
        if (compact.isNotEmpty()) {
            val k = (value - origin).toInt()
            val old = compact[k]
            if (old >= 0) return old
            val id = valueOfId.size
            valueOfId.add(value)
            compact[k] = id
            return id
        }
        val old = words.getOrDefault(value, -1)
        if (old >= 0) return old
        val id = valueOfId.size
        valueOfId.add(value)
        words.put(value, id)
        return id
    }

    override fun sourceValueForRowOrNull(row: Int, vid: Int): Long? =
        subExactOrNull(valueOfId[vid], shifts[row])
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
            state.finiteWork.check()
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
                state.finiteWork.check()
                val i = positions[k]
                val d = domains[k]
                roots[k].forEachValue { value ->
                    state.finiteWork.check()
                    if (value in d.min..d.max && state.inDomainAt(vars[i], value, atTrail, d)) {
                        if (shifts != null) values.add(value + shifts[i])
                        else checkNotNull(wide).add(bigIntOf(value) + offsets[i])
                    }
                }
            }
            fun occupied(i: Int, value: Long): Boolean =
                if (shifts != null) value + shifts[i] in values else bigIntOf(value) + offsets[i] in checkNotNull(wide)

            // Values occupied by the Hall witness need no exclusion premise.
            val holes = HallHoles(state, atTrail, this)
            for (k in positions.indices) {
                state.finiteWork.check()
                val i = positions[k]
                val v = vars[i]
                val d = domains[k]
                val root = state.rootDomains[v]
                var lower = d.min
                while (lower > root.min && occupied(i, root.lower(lower))) {
                    state.finiteWork.check()
                    lower = root.lower(lower)
                }
                var upper = d.max
                while (upper < root.max && occupied(i, root.higher(upper))) {
                    state.finiteWork.check()
                    upper = root.higher(upper)
                }
                citeHallBound(state, v, true, lower, d.min, atTrail, atLevel)
                citeHallBound(state, v, false, upper, d.max, atTrail, atLevel)
                roots[k].forEachValue { value ->
                    state.finiteWork.check()
                    if (value in d.min..d.max && !state.inDomainAt(v, value, atTrail, d) && !occupied(i, value)) {
                        holes.cite(v, value, d)
                    }
                }
            }
            holes.finish()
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
            val index = if (shifts != null) AffineValueIndex(roots, shifts)
            else WideAffineValueIndex { row, value -> bigIntOf(value) + offsets[row] }
            ReginCache(index) { current, hall -> reason(current, hall, hall = true) }.also {
                state.refPayload[factorId] = it
            }
        }
        if (cache.fixpointHolds(state, vars)) return true
        val domains = Array(n) { state.intDomains[vars[it]] }
        if (domains.all { it.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null }) {
            val singles = cache.newlyFixed(state, vars)
            if (!singles.isEmpty()) {
                val initialSingles = singles.size
                val shifts = wordOffsets?.takeIf { translationsFit(domains, it) }
                if (!filterFixed(state, singles, shifts)) return false
                if (initialSingles == n) {
                    cache.recordFixpoint(state, vars)
                    return true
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun filterFixed(state: PropagationState, singles: IntArrayList, shifts: LongArray?): Boolean {
        val reasonCache = MutableIntObjectMap<IntArray>()
        fun ownerReason(owner: Int): IntArray? {
            if (state.currentLevel == 0) return null
            val cached = reasonCache[owner]
            if (cached != null) return if (cached === NO_AFFINE_FIXED_REASON) null else cached
            val v = vars[owner]
            val built = state.fixedHallReason(v, state.intDomains[v].min, state.undo.size, state.currentLevel)
            reasonCache.put(owner, if (built.isEmpty()) NO_AFFINE_FIXED_REASON else built)
            return if (built.isEmpty()) null else built
        }

        val wide = if (shifts == null && singles.size > 1) HashMap<BigInt, Int>() else null
        val owners = if (singles.size > 1 && shifts != null) {
            val scratch = state.affineMatchingScratch
                ?: AffineMatchingScratch().also { state.affineMatchingScratch = it }
            scratch.owners.also { it.clear() }
        } else null
        if (singles.size > 1) {
            for (i in vars.indices) {
                state.finiteWork.check()
                val domain = state.intDomains[vars[i]]
                if (!domain.isFixed) continue
                val previous = putFixedOwner(i, domain.min, shifts, owners, wide)
                if (previous >= 0) return fail(state, intArrayOf(previous, i), hall = true)
            }
            if (singles.size == vars.size) return true
        }
        var head = 0
        if (singles.size > 1) {
            val initialCount = singles.size
            for (i in vars.indices) {
                val domain = state.intDomains[vars[i]]
                if (domain.isFixed) continue
                if (!filterRowAgainstBatch(state, singles, initialCount, i, shifts, owners, wide, ::ownerReason)) {
                    return false
                }
                val after = state.intDomains[vars[i]]
                if (after.isFixed) {
                    val previous = putFixedOwner(i, after.min, shifts, owners, wide)
                    if (previous >= 0) return fail(state, intArrayOf(previous, i), hall = true)
                    singles.add(i)
                }
            }
            head = initialCount
        }
        while (head < singles.size) {
            val owner = singles[head++]
            val raw = state.intDomains[vars[owner]].min
            val reason = ownerReason(owner)
            for (i in vars.indices) {
                state.finiteWork.check()
                if (i == owner) continue
                val source = translatedSourceOrNull(raw, owner, i, shifts) ?: continue
                if (source !in state.intDomains[vars[i]]) continue
                if (!excludeFixed(state, i, source, owner, reason)) return false
                val after = state.intDomains[vars[i]]
                if (after.isFixed) {
                    val previous = if (owners != null || wide != null) {
                        putFixedOwner(i, after.min, shifts, owners, wide)
                    } else -1
                    if (previous >= 0) return fail(state, intArrayOf(previous, i), hall = true)
                    singles.add(i)
                }
            }
        }
        return true
    }

    private fun putFixedOwner(
        row: Int,
        value: Long,
        shifts: LongArray?,
        owners: MutableLongIntMap?,
        wide: HashMap<BigInt, Int>?,
    ): Int = if (shifts == null) {
        checkNotNull(wide).put(bigIntOf(value) + offsets[row], row) ?: -1
    } else {
        val translated = value + shifts[row]
        val map = checkNotNull(owners)
        val old = map.getOrDefault(translated, -1)
        map.put(translated, row)
        old
    }

    private fun translatedSourceOrNull(raw: Long, owner: Int, target: Int, shifts: LongArray?): Long? =
        if (shifts == null) {
            val translated = bigIntOf(raw) + offsets[owner] - offsets[target]
            if (translated.fitsLong()) translated.toLongExact() else null
        } else {
            subExactOrNull(raw + shifts[owner], shifts[target])
        }

    @Suppress("LongParameterList")
    private fun filterRowAgainstBatch(
        state: PropagationState,
        singles: IntArrayList,
        initialCount: Int,
        row: Int,
        shifts: LongArray?,
        owners: MutableLongIntMap?,
        wide: HashMap<BigInt, Int>?,
        ownerReason: (Int) -> IntArray?,
    ): Boolean {
        val domain = state.intDomains[vars[row]]
        val span = domain.spanOrNull(initialCount.toLong())
        if (span != null) {
            span.forEachValue { source ->
                state.finiteWork.check()
                val owner = if (shifts == null) checkNotNull(wide)[bigIntOf(source) + offsets[row]] ?: -1
                else checkNotNull(owners).getOrDefault(source + shifts[row], -1)
                if (owner >= 0 && !excludeFixed(state, row, source, owner, ownerReason(owner))) return false
            }
            return true
        }
        for (k in 0 until initialCount) {
            state.finiteWork.check()
            val owner = singles[k]
            if (row == owner) continue
            val source = translatedSourceOrNull(state.intDomains[vars[owner]].min, owner, row, shifts) ?: continue
            if (source in state.intDomains[vars[row]] &&
                !excludeFixed(state, row, source, owner, ownerReason(owner))
            ) return false
        }
        return true
    }

    private fun excludeFixed(
        state: PropagationState,
        row: Int,
        source: Long,
        owner: Int,
        ownerReason: IntArray?,
    ): Boolean {
        if (!state.intDomains[vars[row]].isFixed &&
            state.excludeIntValue(vars[row], source, ownerReason)
        ) return true
        return fail(state, intArrayOf(owner, row), hall = true)
    }

    private fun bounds(
        state: PropagationState,
        lo: List<BigInt>,
        hi: List<BigInt>,
        origin: BigInt,
        compact: Boolean,
    ): Boolean {
        val all = IntArray(vars.size) { it }
        if (!compact) return fixed(state)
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
        return fixed(state)
    }

    private fun fixed(state: PropagationState): Boolean {
        val singles = IntArrayList()
        for (i in vars.indices) if (state.intDomains[vars[i]].isFixed) singles.add(i)
        return singles.isEmpty() || filterFixed(state, singles, null)
    }

    // Translation is monotone. Checking both endpoints covers every member, including sparse domains.
    private fun translationsFit(domains: Array<IntDomain>, shifts: LongArray): Boolean =
        domains.indices.all { i ->
            addExactOrNull(domains[i].min, shifts[i]) != null && addExactOrNull(domains[i].max, shifts[i]) != null
        }
}

private val NO_AFFINE_FIXED_REASON = IntArray(0)
