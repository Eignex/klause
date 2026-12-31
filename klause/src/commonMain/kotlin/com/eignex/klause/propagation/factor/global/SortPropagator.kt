package com.eignex.klause.propagation.factor.global

import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.siftHeapDown
import com.eignex.util.collections.siftHeapUp
import com.eignex.util.graph.StrongComponentScratch
import com.eignex.util.graph.labelStrongComponents

// Bound consistency after K. Mehlhorn and S. Thiel, "Faster Algorithms for Bound-Consistency of the
// Sortedness and the Alldifferent Constraint", CP 2000, https://doi.org/10.1007/3-540-45349-0_23: normalize
// `ys` to a non-decreasing chain, tighten `ys` from two greedy matchings, then tighten each `xs` to the range
// its SCC's `ys` span. Working state lives in `state.refPayload` because the propagator instance is shared
// across concurrently running propagation states.
internal class SortPropagator(
    val intVars: IntArray,
    private val xs: IntArray,
    private val ys: IntArray,
) : Propagator {

    // Reads only bounds, so it subscribes to bound events and skips interior `VALUE_REMOVED` wakes.
    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        (state.refPayload[factorId] as? SortWork)?.failure
            ?: collectLinearTightenAntecedents(state, intVars, excludeIdx = -1, extraLit = 0)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val work = (state.refPayload[factorId] as? SortWork)
            ?: SortWork(xs, ys, intVars).also { state.refPayload[factorId] = it }
        return work.propagate(state)
    }
}

// Each fire rebuilds its scratch from current bounds, so the scratch needs no trailing.
internal class SortWork(private val xs: IntArray, private val ys: IntArray, private val intVars: IntArray) {

    private val n = xs.size

    private val f = IntArray(n)
    private val fPrime = IntArray(n)
    private val bounds = LongArray(n)
    private val aliased = run {
        val inputVars = IntHashSet(n)
        for (v in xs) inputVars.add(v)
        BooleanArray(n) { inputVars.contains(ys[it]) }
    }
    private val sccMembers = IntArray(n)
    private val sccOffsets = IntArray(n + 1)
    private val sccNumbers = IntArray(n)
    private val pq = MinHeap(n)
    private val scratch = StrongComponentScratch(n)
    private var currentScc = 0
    private var rematch = false

    private fun xlb(i: Int) = state.intDomains[xs[i]].min
    private fun xub(i: Int) = state.intDomains[xs[i]].max
    private fun ylb(i: Int) = state.intDomains[ys[i]].min
    private fun yub(i: Int) = state.intDomains[ys[i]].max

    // The active state, set per propagate() so the bound accessors above stay terse.
    private lateinit var state: PropagationState

    var failure: IntArray? = null
        private set

    private fun ReasonLiterals.bound(v: Int, lower: Boolean, need: Long) =
        add(state.boundLiteral(v, lower, need, state.undo.size, state.currentLevel))

    // `ys` is `xs` sorted, so y(i) is the (i+1)-th smallest x: it is at most `b` once a later y is, or once
    // i+1 of the xs are.
    private fun ReasonLiterals.yAtMost(i: Int, b: Long): Boolean {
        for (k in i + 1 until n) {
            if (yub(k) <= b) {
                bound(ys[k], false, b)
                return true
            }
        }
        val under = (0 until n).filter { xub(it) <= b }.sortedBy { xub(it) }
        if (under.size < i + 1) return false
        for (c in 0..i) bound(xs[under[c]], false, b)
        return true
    }

    private fun ReasonLiterals.yAtLeast(i: Int, l: Long): Boolean {
        for (k in 0 until i) {
            if (ylb(k) >= l) {
                bound(ys[k], true, l)
                return true
            }
        }
        val over = (0 until n).filter { xlb(it) >= l }.sortedByDescending { xlb(it) }
        if (over.size < n - i) return false
        for (c in 0 until n - i) bound(xs[over[c]], true, l)
        return true
    }

    // x(j) is at least `l` once the ys that may lie below l are all taken by other xs that must.
    private fun ReasonLiterals.xAtLeast(j: Int, l: Long): Boolean {
        val k0 = (0 until n).firstOrNull { ylb(it) >= l } ?: return false
        val below = (0 until n).filter { it != j && xub(it) <= l - 1 }
        if (below.size < k0) return false
        bound(ys[k0], true, l)
        for (c in 0 until k0) bound(xs[below[c]], false, l - 1)
        return true
    }

    private fun ReasonLiterals.xAtMost(j: Int, u: Long): Boolean {
        val k1 = (n - 1 downTo 0).firstOrNull { yub(it) <= u } ?: return false
        val above = (0 until n).filter { it != j && xlb(it) >= u + 1 }
        if (above.size < n - 1 - k1) return false
        bound(ys[k1], false, u)
        for (c in 0 until n - 1 - k1) bound(xs[above[c]], true, u + 1)
        return true
    }

    // The reason `witness` finds, or every variable's bounds when it finds none.
    private fun reason(witness: ReasonLiterals.() -> Boolean): IntArray? {
        if (state.currentLevel == 0) return null
        val lits = ReasonLiterals()
        return if (lits.witness()) lits.literals() else collectLinearTightenAntecedents(state, intVars, -1, 0)
    }

    private fun tighten(v: Int, bound: Long, isMin: Boolean, witness: ReasonLiterals.() -> Boolean): Boolean {
        val domain = state.intDomains[v]
        if (if (isMin) bound <= domain.min else bound >= domain.max) return true
        val ant = reason(witness)
        if (if (isMin) state.tightenIntMin(v, bound, ant) else state.tightenIntMax(v, bound, ant)) return true
        failure = (ant ?: IntArray(0)) + (collectHoleAndBoundAntecedents(state, intArrayOf(v)) ?: IntArray(0))
        return false
    }

    fun propagate(state: PropagationState): Boolean {
        this.state = state
        failure = null

        if (!stabilizeYs()) return false

        // (c) Condense the xy-intersection graph into SCCs, then tighten each xs to the range its
        // component's ys span.
        currentScc = labelStrongComponents(
            n, scratch, sccNumbers,
            first = { 0 },
            next = { _, i -> if (i + 1 < n) i + 1 else -1 },
            target = { j, i -> if (i != j && intersect(i, f[j])) i else -1 },
        )
        collectSccMembers()
        return tightenSccLowerBounds() && tightenSccUpperBounds()
    }

    // Repeat normalization and both greedy matchings until ys stabilizes. A domain gap can snap a
    // tightened y bound past a neighbor or break the matching f, and tightening an output that also
    // appears among the inputs changes input bounds; without either, one pass satisfies all invariants
    // needed by the SCC condensation.
    private fun stabilizeYs(): Boolean {
        while (true) {
            if (!normalizeYs() || !matchUpper()) return false
            rematch = false
            if (!tightenYsUpper()) return false
            if (rematch || !ysMonotone() || !matchingValid(f)) continue

            if (!matchLower() || !tightenYsLower()) return false
            if (!rematch && ysMonotone() && matchingValid(f)) return true
        }
    }

    private fun tightenYsUpper(): Boolean {
        // Snapshot matched input bounds before mutating outputs, which may alias inputs.
        for (i in 0 until n) bounds[i] = xub(f[i])
        for (i in 0 until n) {
            val b = bounds[i]
            val before = yub(i)
            if (!tighten(ys[i], b, isMin = false) { yAtMost(i, b) }) return false
            if (yub(i) < before && (yub(i) < b || aliased[i])) rematch = true
        }
        return true
    }

    private fun tightenYsLower(): Boolean {
        for (i in 0 until n) bounds[i] = xlb(fPrime[i])
        for (i in 0 until n) {
            val b = bounds[i]
            val before = ylb(i)
            if (!tighten(ys[i], b, isMin = true) { yAtLeast(i, b) }) return false
            if (ylb(i) > before && (ylb(i) > b || aliased[i])) rematch = true
        }
        return true
    }

    // (a) Normalize ys into a non-decreasing bound chain.
    private fun normalizeYs(): Boolean {
        while (true) {
            for (i in 1 until n) {
                val b = ylb(i - 1)
                if (!tighten(ys[i], b, isMin = true) { true.also { bound(ys[i - 1], true, b) } }) return false
            }
            for (i in n - 2 downTo 0) {
                val b = yub(i + 1)
                if (!tighten(ys[i], b, isMin = false) { true.also { bound(ys[i + 1], false, b) } }) return false
            }
            if (ysMonotone()) return true
        }
    }

    private fun ysMonotone(): Boolean {
        for (i in 1 until n) {
            if (ylb(i - 1) > ylb(i) || yub(i - 1) > yub(i)) return false
        }
        return true
    }

    private fun matchingValid(matching: IntArray): Boolean {
        for (j in 0 until n) {
            if (!intersect(j, matching[j])) return false
        }
        return true
    }

    // (b1) Greedy matching f: assign each ys[j] (ascending) the available xs of smallest UB.
    private fun matchUpper(): Boolean {
        pq.clear()
        for (i in 0 until n) {
            if (intersect(0, i)) pq.add(i, xub(i))
        }
        f[0] = popF(0) ?: return false
        for (j in 1 until n) {
            for (i in 0 until n) {
                if (xlb(i) > yub(j - 1) && xlb(i) <= yub(j)) pq.add(i, xub(i))
            }
            f[j] = popF(j) ?: return false
        }
        return true
    }

    // (b2) Greedy matching f': assign each ys[j] (descending) the available xs of largest LB.
    private fun matchLower(): Boolean {
        pq.clear()
        for (i in 0 until n) {
            if (intersect(n - 1, i)) pq.add(i, xlb(i).inv())
        }
        fPrime[n - 1] = popFPrime(n - 1) ?: return false
        for (j in n - 2 downTo 0) {
            for (i in 0 until n) {
                if (xub(i) < ylb(j + 1) && xub(i) >= ylb(j)) pq.add(i, xlb(i).inv())
            }
            fPrime[j] = popFPrime(j) ?: return false
        }
        return true
    }

    private fun collectSccMembers() {
        sccOffsets.fill(0, toIndex = currentScc)
        for (component in sccNumbers) sccOffsets[component]++
        for (c in 1 until currentScc) sccOffsets[c] += sccOffsets[c - 1]
        sccOffsets[currentScc] = n

        // Fill each slice from its end to preserve ascending member order and recover its start offset.
        for (i in n - 1 downTo 0) {
            val component = sccNumbers[i]
            val memberIndex = sccOffsets[component] - 1
            sccMembers[memberIndex] = i
            sccOffsets[component] = memberIndex
        }
    }

    private fun tightenSccLowerBounds(): Boolean {
        for (c in 0 until currentScc) {
            val start = sccOffsets[c]
            val end = sccOffsets[c + 1]
            for (j in start until end) {
                val jprime = f[sccMembers[j]]
                var k = start
                while (k < end && xlb(jprime) > yub(sccMembers[k])) k++
                if (k == end) return false
                val b = ylb(sccMembers[k])
                if (!tighten(xs[jprime], b, isMin = true) { xAtLeast(jprime, b) }) return false
            }
        }
        return true
    }

    private fun tightenSccUpperBounds(): Boolean {
        for (c in 0 until currentScc) {
            val start = sccOffsets[c]
            val last = sccOffsets[c + 1] - 1
            for (j in last downTo start) {
                val jprime = f[sccMembers[j]]
                var k = last
                while (k >= start && xub(jprime) < ylb(sccMembers[k])) k--
                if (k < start) return false
                val b = yub(sccMembers[k])
                if (!tighten(xs[jprime], b, isMin = false) { xAtMost(jprime, b) }) return false
            }
        }
        return true
    }

    private fun intersect(y: Int, x: Int): Boolean {
        val xl = xlb(x)
        val xu = xub(x)
        val yl = ylb(y)
        val yu = yub(y)
        return (xl in yl..yu) || (xu in yl..yu) || (yl in xl..xu) || (yu in xl..xu)
    }

    // Null when no candidate reaches `ys(j).min`.
    private fun popF(j: Int): Int? {
        if (pq.isEmpty()) return null
        val i = pq.pop()
        if (xub(i) < ylb(j)) return null
        return i
    }

    // Null when no candidate fits below `ys(j).max`.
    private fun popFPrime(j: Int): Int? {
        if (pq.isEmpty()) return null
        val i = pq.pop()
        if (xlb(i) > yub(j)) return null
        return i
    }

    private class MinHeap(capacity: Int) {
        private val elems = IntArray(capacity)
        private val keys = LongArray(capacity)
        private var size = 0

        fun clear() {
            size = 0
        }

        fun isEmpty() = size == 0

        fun add(elem: Int, key: Long) {
            val added = size++
            elems[added] = elem
            keys[added] = key
            siftHeapUp(added, { a, b -> keys[a] < keys[b] }, { a, b -> swap(a, b) })
        }

        fun pop(): Int {
            val top = elems[0]
            size--
            if (size > 0) {
                elems[0] = elems[size]
                keys[0] = keys[size]
                siftHeapDown(0, size, { a, b -> keys[a] < keys[b] }, { a, b -> swap(a, b) })
            }
            return top
        }

        private fun swap(a: Int, b: Int) {
            val e = elems[a]
            elems[a] = elems[b]
            elems[b] = e
            val k = keys[a]
            keys[a] = keys[b]
            keys[b] = k
        }
    }
}
