package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.global.internals.GccAssignmentReplay
import com.eignex.klause.factor.global.internals.GccCover
import com.eignex.klause.factor.global.internals.GccIncrementalState
import com.eignex.klause.factor.global.internals.GccPropCache
import com.eignex.klause.factor.table.internals.allEventWatches
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.RevIntArray
import com.eignex.klause.propagation.SurvivorRestrictionHistory
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.isLazyReason
import com.eignex.klause.propagation.latestSurvivorRestriction
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap

internal class GlobalCardinalityPropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    private val xs: IntArray,
    private val coverGroups: GccCover,
    private val countVars: IntArray?,
    private val closed: Boolean,
    private val presents: IntArray,
    private val definitelyPresentGccFn: (Int, PropagationState) -> Boolean,
    private val definitelyAbsentGccFn: (Int, PropagationState) -> Boolean,
) : Propagator {

    private val cover = coverGroups.values
    private val coverIndexByValue = coverGroups.indexByValue

    override val expensiveBake: Boolean get() = xs.isNotEmpty()

    // Without presence literals a fire re-blocks only the var→cover edges of the changed variables. The
    // optional path keeps occurrence-list wakeup because presence bools are not int events.
    override val initialIntEventWatches: IntArray? =
        if (presents.isEmpty()) allEventWatches(intVars) else null

    override val consumesIntEventDelta: Boolean = presents.isEmpty()

    private val closedCover by lazy { cover.sortedArray() }

    private val xsIndexOf: MutableIntIntMap = MutableIntIntMap(xs.size)

    // A repeated var id maps to several indices, which the delta-driven block scan would miss.
    private val xsHasDups: Boolean = run {
        var dup = false
        for (i in xs.indices) {
            if (xsIndexOf.containsKey(xs[i])) dup = true else xsIndexOf.put(xs[i], i)
        }
        dup
    }

    private val countsAliasScope = countVars?.any { xsIndexOf.containsKey(it) } == true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this] ?: withPresencePremises(state, collectHoleAndBoundAntecedents(state, intVars))

    // Literals false now: the clause form of a reason over the conditions it is given.
    private inner class Reason(private val state: PropagationState) {
        private val seen = IntHashSet()
        private val out = IntArrayList()

        fun add(lit: Int) {
            if (lit != Lit.NONE && seen.add(lit)) out.add(lit)
        }

        fun pinned(x: Int, value: Long) = add(Lit.make(state.atomVarEq(x, value), false))

        fun lacks(x: Int, value: Long) = add(
            if (state.undoLogging) {
                state.exclusionLiteral(x, value, state.undo.size)
            } else if (value in state.rootDomains[x]) {
                Lit.make(state.atomVarEq(x, value), true)
            } else {
                Lit.NONE
            },
        )

        // Every value outside the cover had left x's domain.
        fun lacksOthers(x: Int) {
            collectHoleAndBoundAntecedents(state, intArrayOf(x))?.forEach { add(it) }
        }

        fun lacksOutside(x: Int) {
            val latest = state.latestSurvivorRestriction(x) ?: return lacksOutsideAfterBoundsAndHoles(x)
            val membership = latest.eagerMembershipProof() ?: return lacksOthers(x)

            fun citeOutside(value: Long) {
                state.work++
                if (!coverIndexByValue.containsKey(value)) lacks(x, value)
            }
            if (membership.level == 0) {
                membership.after.values.forEach { citeOutside(it) }
            } else {
                requireNotNull(membership.reason).forEach { add(it) }
                requireNotNull(membership.allowed).forEach { citeOutside(it) }
            }
        }

        private fun lacksOutsideAfterBoundsAndHoles(x: Int) {
            bounds(x)
            val d = state.intDomains[x]
            val holes = state.holeHistVal[x] ?: return
            for (i in 0 until holes.size) {
                state.work++
                val value = holes[i]
                if (value in d.min..d.max && !coverIndexByValue.containsKey(value)) lacks(x, value)
            }
        }

        private fun bounds(x: Int) {
            val d = state.intDomains[x]
            add(state.boundLiteral(x, true, d.min, state.undo.size, state.currentLevel))
            add(state.boundLiteral(x, false, d.max, state.undo.size, state.currentLevel))
        }

        fun countBounds(k: Int) {
            val cv = countVars ?: return
            bounds(cv[k])
        }

        fun countBound(entry: Int, isMin: Boolean) {
            val x = requireNotNull(countVars)[entry]
            val domain = state.intDomains[x]
            val value = if (isMin) domain.min else domain.max
            add(state.boundLiteral(x, isMin, value, state.undo.size, state.currentLevel))
        }

        fun presence() {
            presencePremiseLits(state).forEach { add(it) }
        }

        fun build(): IntArray? = if (state.currentLevel == 0) null else out.toIntArray()
    }

    // Count of cover[k] at least the variables pinned to it.
    private fun pinnedReason(state: PropagationState, scope: IntArray, k: Int): Reason = Reason(state).apply {
        for (x in scope) {
            val d = state.intDomains[x]
            if (d.min == d.max && d.min == cover[k]) pinned(x, cover[k])
        }
        presence()
    }

    // Count of cover[k] at most the variables that still hold it.
    private fun possibleReason(state: PropagationState, scope: IntArray, k: Int): Reason = Reason(state).apply {
        for (x in scope) if (cover[k] !in state.intDomains[x]) lacks(x, cover[k])
        presence()
    }

    private fun mayHaveOutsideValue(domain: IntDomain, walkCap: Long): Boolean {
        val values = domain.spanOrNull(walkCap) ?: return true
        var found = false
        values.forEach { if (!found && !coverIndexByValue.containsKey(it)) found = true }
        return found
    }

    private fun SurvivorRestrictionHistory.eagerMembershipProof(): SurvivorRestrictionHistory? {
        var entry: SurvivorRestrictionHistory? = this
        while (entry != null) {
            if (entry.level == 0 || (entry.reason != null && !isLazyReason(entry.reason))) return entry
            entry = entry.previous
        }
        return null
    }

    // A scoped set assumption has no literal for whole-set membership. Keep a conservative edge if a cut
    // would need to enumerate its exclusions across a wide domain.
    private fun needsOutsideEdgeForExplanation(state: PropagationState, x: Int, domain: IntDomain): Boolean {
        if (domain.holeCount <= DEFAULT_DOMAIN_WALK_CAP) return false
        val history = state.latestSurvivorRestriction(x) ?: return false
        val root = state.rootDomains[x]
        return root.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null && history.eagerMembershipProof() == null &&
            mayHaveOutsideValue(root, cover.size.toLong())
    }

    // Only an edge leaving a reached variable could reopen a path, so the reason is every var→value edge the
    // reached variables lack, plus the count bounds the capacities read.
    private fun cutReason(
        state: PropagationState,
        xs: IntArray,
        reach: BooleanArray,
        xToOther: IntArray,
        outsideAbsentAtRoot: Boolean,
    ): Reason = Reason(state).apply {
        val n = xs.size
        for (i in 0 until n) {
            if (!reach[2 + i]) continue
            val x = xs[i]
            val d = state.intDomains[x]
            for (k in cover.indices) if (cover[k] !in d) lacks(x, cover[k])
            // A missing outside edge can depend on domain restrictions even when the graph omits its node.
            if (!closed && !outsideAbsentAtRoot && xToOther[i] < 0 && state.currentLevel > 0) {
                val root = state.rootDomains[x]
                if (d !== root && mayHaveOutsideValue(root, cover.size.toLong())) lacksOutside(x)
            }
        }
        if (countVars != null) for (entry in countVars.indices) countBounds(entry)
        presence()
    }

    private fun presencePremiseLits(state: PropagationState): IntArray {
        if (presents.isEmpty()) return emptyIntArray()
        val out = IntArrayList()
        for (i in presents.indices) {
            when {
                definitelyPresentGccFn(i, state) -> out.add(Lit.negate(presents[i]))
                definitelyAbsentGccFn(i, state) -> out.add(presents[i])
            }
        }
        return out.toIntArray()
    }

    private fun withPresencePremises(state: PropagationState, base: IntArray?): IntArray? {
        val pres = presencePremiseLits(state)
        if (pres.isEmpty()) return base
        if (base == null) return pres
        val out = IntArray(base.size + pres.size)
        base.copyInto(out)
        pres.copyInto(out, base.size)
        return out
    }

    private fun restrictClosedDomain(state: PropagationState, x: Int, presencePremise: Int): Boolean {
        val d = state.intDomains[x]
        val ant = when {
            state.currentLevel == 0 -> null
            presencePremise == Lit.NONE -> emptyIntArray()
            else -> intArrayOf(presencePremise)
        }
        if (d.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null) {
            if (state.restrictIntToSurvivors(x, closedCover, ant)) return true
        } else {
            val toRemove = LongArrayList()
            var hasSurvivor = false
            d.values.forEach { value ->
                if (coverIndexByValue.containsKey(value)) hasSurvivor = true else toRemove.add(value)
            }
            if (hasSurvivor) {
                return (0 until toRemove.size).all { state.excludeIntValue(x, toRemove[it], ant) }
            }
        }
        state.propagatorFailures[this] = Reason(state).apply {
            add(presencePremise)
            for (value in cover) lacks(x, value)
        }.build()
        return false
    }

    // A delta walks both versions of a changed domain. Recount through cover membership if a walk is too large.
    private fun maintainCounts(state: PropagationState, inc: GccIncrementalState) {
        val n = inc.n
        val anyWide = (0 until n).any { state.intDomains[inc.xs[it]].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null }
        var rebuild = inc.valid.value == 0 || anyWide
        if (!rebuild) {
            for (i in 0 until n) {
                val prev = inc.domRef[i].value
                val cur = state.intDomains[inc.xs[i]]
                if (cur === prev) continue
                if (prev == null || prev.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null) {
                    rebuild = true
                    break
                }
                var widened = false
                cur.values.forEach { v -> if (v !in prev) widened = true }
                if (widened) {
                    rebuild = true
                    break
                }
            }
        }
        if (rebuild) {
            for (k in 0 until inc.m) {
                inc.definite[k] = 0
                inc.possible[k] = 0
            }
            for (i in 0 until n) {
                inc.pinnedCover[i] = -1
                val d = state.intDomains[inc.xs[i]]
                if (d.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null) {
                    d.values.forEach { v ->
                        val k = coverIndexByValue.getOrDefault(v, -1)
                        if (k >= 0) inc.possible[k] = inc.possible[k] + 1
                    }
                } else {
                    for (k in cover.indices) if (cover[k] in d) inc.possible[k] = inc.possible[k] + 1
                }
                if (d.min == d.max) {
                    val k = coverIndexByValue.getOrDefault(d.min, -1)
                    inc.pinnedCover[i] = if (k >= 0) k else -2
                    if (k >= 0) inc.definite[k] = inc.definite[k] + 1
                }
            }
            inc.valid.set(1)
        } else {
            for (i in 0 until n) {
                val prev = requireNotNull(inc.domRef[i].value)
                val cur = state.intDomains[inc.xs[i]]
                if (cur === prev) continue
                prev.values.forEach { v ->
                    if (v !in cur) {
                        val k = coverIndexByValue.getOrDefault(v, -1)
                        if (k >= 0) inc.possible[k] = inc.possible[k] - 1
                    }
                }
                if (inc.pinnedCover[i] == -1 && cur.min == cur.max) {
                    val k = coverIndexByValue.getOrDefault(cur.min, -1)
                    inc.pinnedCover[i] = if (k >= 0) k else -2
                    if (k >= 0) inc.definite[k] = inc.definite[k] + 1
                }
            }
        }
        for (i in 0 until n) inc.domRef[i].set(state.intDomains[inc.xs[i]])
    }

    private fun checkFixedCounts(
        state: PropagationState,
        effectiveXs: IntArray,
        counted: IntArray,
        definite: IntArray,
        possible: IntArray,
    ): Boolean {
        val lo = requireNotNull(coverGroups.lowerBounds)
        val hi = requireNotNull(coverGroups.upperBounds)
        for (k in cover.indices) {
            if (lo[k] > hi[k]) return false
            if (lo[k] > possible[k]) {
                state.propagatorFailures[this] = possibleReason(state, counted, k).build()
                return false
            }
            if (hi[k] < definite[k]) {
                state.propagatorFailures[this] = pinnedReason(state, effectiveXs, k).build()
                return false
            }
        }
        return true
    }

    private fun tightenVariableCounts(
        state: PropagationState,
        countVars: IntArray,
        effectiveXs: IntArray,
        counted: IntArray,
        definite: IntArray,
        possible: IntArray,
    ): Boolean {
        for (entry in countVars.indices) {
            val k = coverGroups.groupOf(entry)
            val cv = countVars[entry]
            if (definite[k] > state.intDomains[cv].min &&
                !state.tightenIntMin(cv, definite[k].toLong(), pinnedReason(state, effectiveXs, k).build())
            ) {
                state.propagatorFailures[this] =
                    pinnedReason(state, effectiveXs, k).apply { countBounds(entry) }.build()
                return false
            }
            if (possible[k] < state.intDomains[cv].max &&
                !state.tightenIntMax(cv, possible[k].toLong(), possibleReason(state, counted, k).build())
            ) {
                state.propagatorFailures[this] =
                    possibleReason(state, counted, k).apply { countBounds(entry) }.build()
                return false
            }
        }
        return !coverGroups.hasRepeatedValues || shareCountBounds(state, countVars)
    }

    // Entry equality holds independently of which counted positions are present.
    private fun shareCountBounds(state: PropagationState, countVars: IntArray): Boolean {
        val lowerEntry = IntArray(cover.size) { -1 }
        val upperEntry = IntArray(cover.size) { -1 }
        for (entry in countVars.indices) {
            val k = coverGroups.groupOf(entry)
            val domain = state.intDomains[countVars[entry]]
            val lower = lowerEntry[k]
            val upper = upperEntry[k]
            if (lower < 0 || domain.min > state.intDomains[countVars[lower]].min) lowerEntry[k] = entry
            if (upper < 0 || domain.max < state.intDomains[countVars[upper]].max) upperEntry[k] = entry
        }
        for (entry in countVars.indices) {
            val k = coverGroups.groupOf(entry)
            val cv = countVars[entry]
            val lower = lowerEntry[k]
            val upper = upperEntry[k]
            val min = state.intDomains[countVars[lower]].min
            val max = state.intDomains[countVars[upper]].max
            if (min > state.intDomains[cv].min &&
                !state.tightenIntMin(cv, min, Reason(state).apply { countBound(lower, isMin = true) }.build())
            ) {
                state.propagatorFailures[this] = Reason(state).apply {
                    countBound(lower, isMin = true)
                    countBound(entry, isMin = false)
                }.build()
                return false
            }
            if (max < state.intDomains[cv].max &&
                !state.tightenIntMax(cv, max, Reason(state).apply { countBound(upper, isMin = false) }.build())
            ) {
                state.propagatorFailures[this] = Reason(state).apply {
                    countBound(upper, isMin = false)
                    countBound(entry, isMin = true)
                }.build()
                return false
            }
        }
        return true
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val cache = (state.refPayload[factorId] as? GccPropCache) ?: run {
            val fresh = GccPropCache(state, arrayOfNulls(intVars.size))
            state.refPayload[factorId] = fresh
            fresh
        }
        val dirty = if (presents.isEmpty()) state.drainIntEventDirtyVars(factorId) else emptyIntArray()
        val rescan = cache.rescanAfterInterruption
        if (!rescan && presents.isEmpty() && intVars.isNotEmpty() && cache.cachedDoms[0] != null && dirty.isEmpty()) {
            return true
        }
        state.propagatorFailures.remove(this)
        val origIdx: IntArray = if (presents.isEmpty()) {
            IntArray(xs.size) { it }
        } else {
            val acc = IntArrayList()
            for (i in xs.indices) if (definitelyPresentGccFn(i, state)) acc.add(i)
            IntArray(acc.size) { acc[it] }
        }
        val effectiveXs: IntArray = if (presents.isEmpty()) {
            xs
        } else {
            IntArray(origIdx.size) { xs[origIdx[it]] }
        }
        val n = effectiveXs.size
        val m = cover.size
        val maybeXs: IntArray = if (presents.isEmpty()) {
            emptyIntArray()
        } else {
            val acc = IntArrayList()
            for (i in xs.indices) {
                if (!definitelyPresentGccFn(i, state) && !definitelyAbsentGccFn(i, state)) {
                    acc.add(xs[i])
                }
            }
            acc.toIntArray()
        }
        val counted = effectiveXs + maybeXs
        if (closed) {
            for ((j, x) in effectiveXs.withIndex()) {
                val presencePremise = if (presents.isEmpty()) Lit.NONE else Lit.negate(presents[origIdx[j]])
                if (!restrictClosedDomain(state, x, presencePremise)) return false
            }
        }
        val cvArr = countVars
        // `definite` counts vars pinned to cover(k), `possible` vars whose domain holds it. Only the
        // no-presence path maintains them incrementally on the trail.
        val incCounts: GccIncrementalState? = if (presents.isEmpty()) {
            val cur = cache.inc?.takeIf { it.xs.contentEquals(effectiveXs) && it.m == m }
                ?: GccIncrementalState(state, effectiveXs, m).also { cache.inc = it }
            maintainCounts(state, cur)
            cur
        } else {
            null
        }
        val definite = IntArray(m)
        val possible = IntArray(m)
        if (incCounts == null) {
            for (k in cover.indices) {
                val target = cover[k]
                for (x in effectiveXs) {
                    val d = state.intDomains[x]
                    if (d.min == d.max && d.min == target) definite[k]++
                    if (target in d) possible[k]++
                }
                for (x in maybeXs) {
                    if (target in state.intDomains[x]) possible[k]++
                }
            }
        } else {
            for (k in 0 until m) {
                definite[k] = incCounts.definite[k]
                possible[k] = incCounts.possible[k]
            }
        }
        val countsFeasible = if (cvArr == null) {
            checkFixedCounts(state, effectiveXs, counted, definite, possible)
        } else {
            tightenVariableCounts(state, cvArr, effectiveXs, counted, definite, possible)
        }
        if (!countsFeasible) return false
        if (xs.isEmpty() || maybeXs.isNotEmpty()) return true
        val lo = coverGroups.lowerBounds ?: IntArray(m)
        val hi = coverGroups.upperBounds ?: IntArray(m) { n }
        if (cvArr != null) {
            for (entry in cvArr.indices) {
                val k = coverGroups.groupOf(entry)
                val cd = state.intDomains[cvArr[entry]]
                lo[k] = maxOf(lo[k], cd.min.toInt())
                hi[k] = minOf(hi[k], cd.max.toInt())
            }
        }
        val liveCountCapacities = presents.isEmpty() && cvArr != null
        var remaining = if (liveCountCapacities) n.toLong() else 0L
        if (liveCountCapacities) {
            for (k in lo.indices) {
                if (lo[k] > hi[k]) return false
                remaining -= lo[k].toLong()
            }
        }
        if (remaining < 0L) {
            state.propagatorFailures[this] = Reason(state).apply {
                for (entry in requireNotNull(cvArr).indices) countBound(entry, isMin = true)
            }.build()
            return false
        }
        val source = 0
        val sink = 1
        // Node ids: variable i is `2 + i`, cover value k is `2 + n + k`.
        val firstValue = 2 + n
        val flow = cache.flow
        val xToCovEdgeIdx: IntArray
        val xToOtherEdgeIdx: IntArray
        val otherNode: Int
        val baseNodes: Int
        val superSource: Int
        val superSink: Int
        val requiredSSFlow: Int
        var needFlowSolve = true
        // A reuse fire that blocks no edge leaves the flow identical to the previous fire, whose SCC prune
        // already reached fixpoint.
        var residualChanged = true
        if (flow.frozen) {
            xToCovEdgeIdx = cache.pXToCov
            xToOtherEdgeIdx = cache.xToOther(n)
            otherNode = -1
            baseNodes = cache.sBaseNodes
            superSource = cache.sSuperSource
            superSink = cache.sSuperSink
            requiredSSFlow = cache.sRequiredSSFlow
            var needResolve = false
            val replay = requireNotNull(cache.assignmentReplay)
            val remainingTotal = remaining.toInt()
            val countsChanged = liveCountCapacities && !replay.countCapacitiesMatch(flow, lo, hi, remainingTotal)
            if (flow.numNodes >= 64) {
                var lost = 0
                fun inspectChoices(i: Int) {
                    val domain = state.intDomains[effectiveXs[i]]
                    for (k in 0 until m) {
                        val edge = xToCovEdgeIdx[i * m + k]
                        if (edge >= 0 && flow.flowOf(edge) > 0 && cover[k] !in domain) lost++
                    }
                }
                if (rescan || xsHasDups || countsAliasScope) {
                    for (i in 0 until n) inspectChoices(i)
                } else {
                    for (dv in dirty) {
                        val i = xsIndexOf.getOrDefault(dv, -1)
                        if (i >= 0) inspectChoices(i)
                    }
                }
                flow.profileRepairDemand(factorId, lost, countsChanged)
            }
            if (countsChanged) {
                // Capacity increases can provide the residual paths needed to repair decreases.
                replay.growCountCapacities(flow, lo, hi, remainingTotal)
                needResolve = !cache.repairResidual { replay.setCountCapacities(flow, lo, hi, remainingTotal) }
            }
            var touchedFlow = countsChanged

            // Only a variable whose domain shrank can have a newly-absent edge, so scanning the dirty
            // variables is complete.
            fun blockVar(i: Int) {
                val d = state.intDomains[effectiveXs[i]]
                for (k in 0 until m) {
                    val e = xToCovEdgeIdx[i * m + k]
                    if (e < 0 || cover[k] in d || flow.capacity(e) == 0) continue
                    touchedFlow = true
                    if (needResolve || !cache.repairResidual { flow.setCapacity(e, 0) }) {
                        needResolve = true
                    } else {
                        flow.coverResidual?.exclude(i, k)
                    }
                }
            }
            fun blockChangedChoices() {
                if (rescan || xsHasDups || countsAliasScope) {
                    for (i in 0 until n) blockVar(i)
                } else {
                    for (dv in dirty) {
                        val i = xsIndexOf.getOrDefault(dv, -1)
                        if (i >= 0) blockVar(i)
                    }
                }
            }
            if (!needResolve) blockChangedChoices()
            if (needResolve) {
                flow.resetFlow()
                if (countsChanged) check(replay.setCountCapacities(flow, lo, hi, remainingTotal))
                needResolve = false
                blockChangedChoices()
                check(!needResolve)
            } else {
                needFlowSolve = false
            }
            residualChanged = touchedFlow || rescan
        } else {
            val hasOtherVar = BooleanArray(n)
            val anyOther = !closed && run {
                var any = false
                for (i in 0 until n) {
                    val x = effectiveXs[i]
                    val d = state.intDomains[x]
                    // A domain past the walk cap is over-approximated as holding a value outside the cover.
                    val found = mayHaveOutsideValue(d, DEFAULT_DOMAIN_WALK_CAP) ||
                        needsOutsideEdgeForExplanation(state, x, d)
                    hasOtherVar[i] = found
                    if (found) any = true
                }
                any
            }
            otherNode = if (anyOther) 2 + n + m else -1
            baseNodes = 2 + n + m + (if (anyOther) 1 else 0)
            superSource = baseNodes
            superSink = baseNodes + 1
            flow.reset(baseNodes + 2)
            val replay = if (presents.isEmpty()) {
                (cache.assignmentReplay ?: GccAssignmentReplay(n, m).also { cache.assignmentReplay = it })
                    .also { it.reset() }
            } else {
                null
            }
            val excess = cache.excess(baseNodes + 2)
            // Persist only the first build, which sees the root domains and so spans every later state.
            // `anyOther` is not monotone under backtracking, so a later build could miss edges a restored
            // domain needs.
            val storePersistent = presents.isEmpty() && !anyOther && !cache.builtOnce && !state.undoLogging &&
                state.currentLevel == 0
            cache.builtOnce = true
            xToCovEdgeIdx = if (storePersistent) IntArray(n * m) { -1 } else cache.xToCov(n, m)
            xToOtherEdgeIdx = cache.xToOther(n)
            for (i in 0 until n) {
                excess[source] -= 1
                excess[2 + i] += 1
                flow.addEdge(source, 2 + i, 0)
            }
            for (i in 0 until n) {
                val d = state.intDomains[effectiveXs[i]]
                for (k in 0 until m) {
                    if (cover[k] in d) xToCovEdgeIdx[i * m + k] = flow.addEdge(2 + i, 2 + n + k, 1)
                }
                if (otherNode != -1 && hasOtherVar[i]) xToOtherEdgeIdx[i] = flow.addEdge(2 + i, otherNode, 1)
            }
            for (k in 0 until m) {
                val minimum = maxOf(0, lo[k])
                val maximum = minOf(n, hi[k])
                if (minimum > maximum) return false
                excess[2 + n + k] -= minimum
                excess[sink] += minimum
                val aboveMinimum = flow.addEdge(firstValue + k, sink, maximum - minimum)
                replay?.aboveMinimum?.set(k, aboveMinimum)
            }
            if (otherNode != -1) flow.addEdge(otherNode, sink, n)
            excess[sink] -= n
            excess[source] += n
            flow.addEdge(sink, source, 0)
            var req = 0
            for (v in 0 until baseNodes) {
                val isCover = v in firstValue until firstValue + m
                when {
                    excess[v] > 0 -> {
                        val supply = flow.addEdge(superSource, v, excess[v])
                        if (v in 2 until firstValue) replay?.supply?.set(v - 2, supply)
                        req += excess[v]
                    }

                    excess[v] < 0 || (storePersistent && liveCountCapacities && (v == sink || isCover)) -> {
                        val drain = flow.addEdge(v, superSink, -excess[v])
                        if (v == sink) replay?.remainingTotal = drain
                        if (isCover) replay?.minimum?.set(v - firstValue, drain)
                    }
                }
            }
            requiredSSFlow = req
            if (storePersistent) {
                cache.structBuilt = true
                cache.sBaseNodes = baseNodes
                cache.sSuperSource = superSource
                cache.sSuperSink = superSink
                cache.sRequiredSSFlow = req
                cache.pXToCov = xToCovEdgeIdx
            }
        }
        if (needFlowSolve) {
            cache.assignmentReplay?.let { replay ->
                val assign = cache.flowAssign ?: RevIntArray(state, n, -1).also { cache.flowAssign = it }
                for (i in 0 until n) {
                    val k = assign[i]
                    if (k !in 0 until m) continue
                    val choice = xToCovEdgeIdx[i * m + k]
                    if (choice >= 0) flow.seedAssignment(replay, i, k, choice)
                }
            }
            val obtained = flow.maxFlow(superSource, superSink)
            if (obtained < requiredSSFlow) {
                val reach = flow.residualReachable(superSource)
                state.propagatorFailures[this] =
                    cutReason(state, effectiveXs, reach, xToOtherEdgeIdx, flow.frozen).build()
                return false
            }
            if (cache.structBuilt && !flow.frozen) {
                flow.freeze(state, xToCovEdgeIdx, requireNotNull(cache.assignmentReplay), liveCountCapacities)
            }
            cache.flowAssign?.let { assign ->
                val coverResidual = flow.coverResidual
                for (i in 0 until n) {
                    if (coverResidual == null) {
                        var chosen = -1
                        for (k in 0 until m) {
                            val e = xToCovEdgeIdx[i * m + k]
                            if (e >= 0 && flow.flowOf(e) > 0) {
                                chosen = k
                                break
                            }
                        }
                        assign[i] = chosen
                    } else {
                        assign[i] = coverResidual.chosenValue(i)
                    }
                }
            }
        }
        if (!residualChanged) {
            if (presents.isEmpty()) for (i in intVars.indices) cache.cachedDoms[i] = state.intDomains[intVars[i]]
            return true
        }
        val coverResidual = flow.coverResidual
        val sccId = if (coverResidual == null) {
            cache.sccId(baseNodes).also { flow.computeSccResidual(baseNodes, it) }
        } else {
            coverResidual.computeComponents(flow, requireNotNull(cache.assignmentReplay).aboveMinimum)
            null
        }
        // A prune of x(i) = cover(k) holds because nothing the value's node reaches leads back to x(i); the cut
        // around what it reaches is shared by every value of its component.
        val cutBySource = HashMap<Int, IntArray?>()
        fun cutFrom(node: Int): IntArray? {
            val component = coverResidual?.componentOf(node - firstValue) ?: requireNotNull(sccId)[node]
            return cutBySource.getOrPut(component) {
                cutReason(state, effectiveXs, flow.residualReachable(node), xToOtherEdgeIdx, flow.frozen).build()
            }
        }
        fun pruneChoice(i: Int, k: Int): Boolean {
            val x = effectiveXs[i]
            val ant = cutFrom(firstValue + k)
            if (state.excludeIntValue(x, cover[k], ant)) return true
            state.propagatorFailures[this] = Reason(state).apply {
                ant?.forEach { add(it) }
                lacksOthers(x)
            }.build()
            return false
        }
        if (coverResidual != null) {
            for (i in 0 until n) {
                val unsupported = coverResidual.unsupportedChoices(i)
                for (j in 0 until unsupported.size) {
                    if (!pruneChoice(i, unsupported[j])) return false
                }
            }
        } else {
            val component = requireNotNull(sccId)
            for (i in 0 until n) {
                for (k in 0 until m) {
                    val eIdx = xToCovEdgeIdx[i * m + k]
                    if (eIdx < 0 || !flow.hasResidual(eIdx)) continue
                    if (component[2 + i] == component[firstValue + k]) continue
                    if (!pruneChoice(i, k)) return false
                }
                val oIdx = xToOtherEdgeIdx[i]
                if (oIdx >= 0 && flow.flowOf(oIdx) == 0 && component[2 + i] != component[otherNode]) {
                    val d = state.intDomains[effectiveXs[i]]
                    if (d.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null) {
                        val toRemove = LongArrayList()
                        d.values.forEach { if (!coverIndexByValue.containsKey(it)) toRemove.add(it) }
                        if (toRemove.size == 0) continue
                        val ant = cutFrom(otherNode)
                        for (k in 0 until toRemove.size) {
                            if (!state.excludeIntValue(effectiveXs[i], toRemove[k], ant)) {
                                state.propagatorFailures[this] = Reason(state).apply {
                                    ant?.forEach { add(it) }
                                    lacksOthers(effectiveXs[i])
                                }.build()
                                return false
                            }
                        }
                    }
                    // A domain too large to walk is skipped; the removal runs once it narrows below the cap.
                }
            }
        }
        if (presents.isEmpty()) for (i in intVars.indices) cache.cachedDoms[i] = state.intDomains[intVars[i]]
        cache.rescanAfterInterruption = false
        return true
    }
}
