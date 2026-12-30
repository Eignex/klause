package com.eignex.klause.factor.arithmetic.internals

import com.eignex.klause.factor.arithmetic.IndicatedLinearPropagator
import com.eignex.klause.factor.arithmetic.LinearIntervalPropagator
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.LAZY_PAYLOAD
import com.eignex.klause.propagation.LinearBoundReasonScratch
import com.eignex.klause.propagation.PROPAGATION_PREPARATION_BATCH_SIZE
import com.eignex.klause.propagation.PausedScan
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RETAINED_REASON_TERMS
import com.eignex.klause.propagation.ReasonScratch
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.boundAt
import com.eignex.klause.propagation.boundEstablishment
import com.eignex.klause.propagation.boundEstablishmentLevel
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.lazyReasonSlots
import com.eignex.klause.propagation.longAt
import com.eignex.klause.propagation.putLong
import com.eignex.klause.propagation.withLinearBoundReasonScratch
import com.eignex.klause.util.ceilDivLong
import com.eignex.klause.util.linearRowExtrema
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs

internal fun initLinearSum(state: LocalSearchState, factorId: Int, coeffs: LongArray, vars: IntArray) {
    var sum = 0L
    for (i in vars.indices) sum += coeffs[i] * state.assignment.intValue(vars[i])
    state.longPayload[factorId] = sum
}

// Keep a small occupancy table across alternating dense and sparse domains.
private const val HOLE_REASON_CITATION_FLOOR = 32

// For propagators that prune interior values. Cites bounds tighter than the root and `[v == value]` for every
// excluded root value, so the reason describes the filtered domains exactly rather than only their bounds. When
// any variable sits above the root, only those are cited. Null when nothing is tighter than the root.
internal fun collectHoleAndBoundAntecedents(
    state: PropagationState,
    vars: IntArray,
    extraLit: Int = 0,
    includeExtraLit: Boolean = false,
): IntArray? {
    // Atom creation may build another explanation before this one is complete.
    val retained = state.holeReasonScratch
    state.holeReasonScratch = null
    val guard = if (includeExtraLit) extraLit else Lit.NONE
    val slot = retained?.holeCheckpoint(state)
    val paused = slot?.take(state.currentFactor)?.takeIf { it.matches(state, vars, guard) }
    val scratch = paused?.scratch ?: retained?.takeIf { slot == null } ?: ReasonScratch()
    val out = scratch.literals
    val seen = paused?.seen ?: scratch.resetSeen(maxOf(HOLE_REASON_CITATION_FLOOR, vars.size, out.size))
    if (paused == null) {
        out.clear()
        if (includeExtraLit) {
            out.add(extraLit)
            seen.add(extraLit)
        }
    }
    val aboveRoot = paused?.aboveRoot ?: anyAboveRoot(state, vars.size) { state.intLevel[vars[it]] > 0 }
    for (i in (paused?.column ?: 0) until vars.size) {
        val v = vars[i]
        val domain = state.intDomains[v]
        val start = if (paused != null && i == paused.column) {
            paused.next
        } else {
            state.work++
            if (aboveRoot && state.intLevel[v] <= 0) continue
            citeBound(state, v, lower = true, seen, out)
            citeBound(state, v, lower = false, seen, out)
            domain.min
        }
        if (domain.holeCount == 0L) continue
        val root = state.rootDomains[v]
        var next = start
        try {
            visitHoleCandidates(domain, root, start) { value, fromRoot ->
                next = value
                state.checkFiniteWork()
                val removed = if (fromRoot) value !in domain else value in root
                if (removed) {
                    val lit = Lit.make(state.atomVarEq(v, value), true)
                    if (seen.add(lit)) out.add(lit)
                }
            }
        } catch (stop: FinitePropagationInterrupted) {
            val checkpoint = slot ?: state.holeCheckpoint()
            val prefix = paused ?: HoleReasonPrefix(state, vars.copyOf(), guard, scratch, seen, aboveRoot)
            prefix.column = i
            prefix.next = next
            checkpoint.park(state.currentFactor, prefix)
            state.holeReasonScratch = checkpoint.handle
            throw stop
        }
    }
    val reason = if (out.isEmpty()) null else out.toIntArray()
    if (slot != null && slot.hasPending) {
        state.holeReasonScratch = slot.handle
    } else if (out.size <= RETAINED_REASON_TERMS) {
        state.holeReasonScratch = scratch
    }
    return reason
}

// Walk the smaller side in ascending order. Resume at the first unpaid candidate without
// replaying the prefix of a bitset or run list to recover a member by rank.
private inline fun visitHoleCandidates(
    domain: IntDomain,
    root: IntDomain,
    start: Long,
    crossinline visit: (Long, Boolean) -> Unit,
) {
    val hi = minOf(domain.max, root.max)
    val members = root.spanOrNull(domain.holeCount)
    if (members == null) {
        domain.forEachHoleInRange(maxOf(start, root.min), hi) { visit(it, false) }
    } else if (start == root.min && hi == root.max) {
        members.forEachValue { visit(it, true) }
    } else {
        var value = root.ceilingOrNull(start) ?: return
        while (value <= hi) {
            visit(value, true)
            if (value == hi) break
            value = root.higher(value)
        }
    }
}

// Bounds and hole counts alone cannot distinguish different sets of excluded values.
private class HoleReasonPrefix(
    state: PropagationState,
    private val vars: IntArray,
    private val guard: Int,
    val scratch: ReasonScratch,
    val seen: IntHashSet,
    val aboveRoot: Boolean,
) {
    private val domains = Array(vars.size) { state.intDomains[vars[it]] }
    private val levels = BooleanArray(vars.size) { state.intLevel[vars[it]] > 0 }
    var column = 0
    var next = 0L

    fun matches(state: PropagationState, request: IntArray, extra: Int): Boolean =
        extra == guard && request.contentEquals(vars) && vars.indices.all {
            domains[it] === state.intDomains[vars[it]] && levels[it] == (state.intLevel[vars[it]] > 0)
        }
}

// Interrupted factors rejoin the back of the queue. Each needs its own prefix until it fires again.
// Only the handle holds the negative trail index, so it cannot enter a reason or alias another trail cell.
private class HoleReasonCheckpoint(index: Int) : Trailed {
    val handle = ReasonScratch().also { it.literals.add(index.inv()) }
    private val pending = MutableIntObjectMap<HoleReasonPrefix>()
    val hasPending: Boolean get() = pending.size != 0

    fun park(factor: Int, prefix: HoleReasonPrefix) {
        pending.put(factor, prefix)
    }

    fun take(factor: Int): HoleReasonPrefix? = pending[factor]?.also { pending.remove(factor) }

    override fun restore() {
        pending.clear()
    }
}

private fun PropagationState.holeCheckpoint(): HoleReasonCheckpoint {
    val last = undo.revTrail.lastOrNull() as? HoleReasonCheckpoint
    if (last != null && !last.hasPending) return last
    return HoleReasonCheckpoint(undo.revTrail.size).also { logReversible(it) }
}

private fun ReasonScratch.holeCheckpoint(state: PropagationState): HoleReasonCheckpoint? {
    if (literals.size != 1 || literals[0] >= 0) return null
    val slot = state.undo.revTrail.getOrNull(literals[0].inv()) as? HoleReasonCheckpoint
    return slot?.takeIf { it.handle === this }
}

// Whether any of `n` terms other than `excludeIdx` sits above the root.
private inline fun anyAboveRoot(
    state: PropagationState,
    n: Int,
    excludeIdx: Int = -1,
    aboveRoot: (Int) -> Boolean,
): Boolean {
    for (j in 0 until n) {
        state.work++
        if (j != excludeIdx && aboveRoot(j)) return true
    }
    return false
}

// Cites the live bound on one side of `v` when it is tighter than the root.
private fun citeBound(state: PropagationState, v: Int, lower: Boolean, seen: IntHashSet, out: IntArrayList) {
    val d = state.intDomains[v]
    val root = state.rootDomains[v]
    if (if (lower) d.min <= root.min else d.max >= root.max) return
    val lit = boundLiteralLiftedBy(state, v, lower, if (lower) d.min else d.max, step = 0UL)
    if (seen.add(lit)) out.add(lit)
}

// A linear deduction is driven by one sum extreme, so only the bounds on that side are cited, and only when
// tighter than the root. Sharper than `collectLinearTightenAntecedents`, so learned clauses generalise further.
internal fun collectLinearDirAntecedents(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    useLo: Boolean,
): IntArray? = collectBoundAntecedents(
    state, vars, excludeIdx = -1, extraLit = 0, includeExtraLit = false,
) { j, lower ->
    coeffs[j] != 0L && lower == ((coeffs[j] > 0L) == useLo)
}

internal fun collectLinearTightenAntecedents(
    state: PropagationState,
    vars: IntArray,
    excludeIdx: Int,
    extraLit: Int,
    includeExtraLit: Boolean = false,
): IntArray? = collectBoundAntecedents(state, vars, excludeIdx, extraLit, includeExtraLit) { _, _ -> true }

private inline fun collectBoundAntecedents(
    state: PropagationState,
    vars: IntArray,
    excludeIdx: Int,
    extraLit: Int,
    includeExtraLit: Boolean,
    cites: (j: Int, lower: Boolean) -> Boolean,
): IntArray? {
    val seen = IntHashSet(vars.size * 2)
    val out = IntArrayList()
    if (includeExtraLit) {
        out.add(extraLit)
        seen.add(extraLit)
    }
    val anyAboveRoot = anyAboveRoot(state, vars.size, excludeIdx) { state.intLevel[vars[it]] > 0 }
    for (j in vars.indices) {
        state.work++
        if (j == excludeIdx) continue
        val v = vars[j]
        if (anyAboveRoot && state.intLevel[v] <= 0) continue
        if (cites(j, true)) citeBound(state, v, lower = true, seen, out)
        if (cites(j, false)) citeBound(state, v, lower = false, seen, out)
    }
    if (out.size == 0) return null
    return out.toIntArray()
}

// `collectLinearDirAntecedents` with each bound weakened as far as the deduction allows. `slack` is how far the
// driving side may loosen before the deduction stops following; it is spent latest level first, so one conflict
// refutes every value it rules out instead of one value per conflict. A bound loosened to its root value drops out.
// Below the conflict level any weaker atom that still holds serves; at it, a literal may be resolved, so only the
// decision's bound loosens.
internal fun collectLinearLiftedAntecedents(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    useLo: Boolean,
    slack: Long,
    excludeIdx: Int = -1,
    extraLit: Int = 0,
    includeExtraLit: Boolean = false,
): IntArray? = state.withLinearBoundReasonScratch(vars.size) { scratch ->
    val n = vars.size
    val bound = scratch.bound
    val level = scratch.level
    val lift = scratch.lift
    val aboveRoot = scratch.aboveRoot
    for (j in 0 until n) {
        state.work++
        val v = vars[j]
        val citeMin = if (useLo) coeffs[j] > 0 else coeffs[j] < 0
        val d = state.intDomains[v]
        bound[j] = if (citeMin) d.min else d.max
        level[j] = if (citeMin) state.intMinLevel[v] else state.intMaxLevel[v]
        aboveRoot[j] = state.intLevel[v] > state.bindingTop
        lift[j] = liftable(state, v, citeMin, level[j])
    }
    liftedAntecedents(
        state,
        coeffs,
        vars,
        useLo,
        slack,
        excludeIdx,
        extraLit,
        includeExtraLit,
        scratch,
    )
}

// The `collectLinearLiftedAntecedents` reason for a deduction recorded by `linearLazyReason`, rebuilt from the
// bounds as they stood at undo-log position `atTrail` and level `atLevel`. A caller explaining over part of the
// recorded row passes the excluded term's index among `vars` as `excludeIdx`.
internal fun explainLinearBound(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    payload: IntArray,
    atTrail: Int,
    atLevel: Int,
    excludeIdx: Int = payload[0],
): IntArray? = state.withLinearBoundReasonScratch(vars.size) { scratch ->
    val useLo = payload[1] != 0
    val n = vars.size
    val bound = scratch.bound
    val level = scratch.level
    val lift = scratch.lift
    val aboveRoot = scratch.aboveRoot
    level.fill(0, toIndex = n)
    lift.fill(false, toIndex = n)
    aboveRoot.fill(false, toIndex = n)
    val decisions = state.levelToDecisionVar
    val numBools = state.problem.numBoolVars
    val top = state.bindingTop
    // Above the binding top nothing at or below it moves, so a term whose live bound was set there still has it.
    val frozenTerms = top > 0 && atLevel > top
    for (j in 0 until n) {
        state.work++
        if (j == excludeIdx || coeffs[j] == 0L) continue
        val v = vars[j]
        val citeMin = if (useLo) coeffs[j] > 0 else coeffs[j] < 0
        if (frozenTerms && (if (citeMin) state.intMinLevel[v] else state.intMaxLevel[v]) <= top) {
            bound[j] = if (citeMin) state.intDomains[v].min else state.intDomains[v].max
            continue
        }
        val root = state.rootDomains[v]
        val b = state.boundAt(v, citeMin, atTrail)
        bound[j] = b
        if (if (citeMin) b <= root.min else b >= root.max) continue
        val l = state.boundEstablishmentLevel(v, b, citeMin) ?: 0
        level[j] = l
        aboveRoot[j] = l > top
        // As `liftable`, against the deduction's level: below it any weaker atom serves; at it, only a decision.
        // Only a level decided on this very variable can be one, so only then is the move's reason built.
        val decided = l in 1..decisions.size && decisions[l - 1] == numBools + v &&
            state.boundEstablishment(v, b, citeMin)?.reason == null
        lift[j] = l > 0 && (l < atLevel || decided)
    }
    liftedAntecedents(
        state,
        coeffs,
        vars,
        useLo,
        slack = longAt(payload, 2),
        excludeIdx = excludeIdx,
        extraLit = payload[4],
        includeExtraLit = payload[5] != 0,
        scratch = scratch,
    )
}

@Suppress("LongParameterList")
internal fun linearLazyReason(
    state: PropagationState,
    factorId: Int,
    excludeIdx: Int,
    useLo: Boolean,
    slack: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
): IntArray {
    val out = state.lazyReasonSlots(LINEAR_PAYLOAD_SIZE, factorId)
    out[LAZY_PAYLOAD] = excludeIdx
    out[LAZY_PAYLOAD + 1] = if (useLo) 1 else 0
    putLong(out, LAZY_PAYLOAD + 2, slack)
    out[LAZY_PAYLOAD + 4] = extraLit
    out[LAZY_PAYLOAD + 5] = if (includeExtraLit) 1 else 0
    return out
}

private const val LINEAR_PAYLOAD_SIZE = 6

// Per term: its cited `bound`, the `level` that established it, whether it may be cited weaker (`lift`), and
// whether the variable sits above the root (`aboveRoot`).
@Suppress("LongParameterList")
private fun liftedAntecedents(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    useLo: Boolean,
    slack: Long,
    excludeIdx: Int,
    extraLit: Int,
    includeExtraLit: Boolean,
    scratch: LinearBoundReasonScratch,
): IntArray? {
    val bound = scratch.bound
    val level = scratch.level
    val lift = scratch.lift
    val cited = scratch.cited
    cited.clear()
    citedTerms(state, coeffs, vars, useLo, excludeIdx, bound, scratch.aboveRoot, cited)
    // Latest level first, since only those bounds could be resolved. Without slack the order is moot.
    val order = if (slack > 0) argsortByIntKey(cited.size) { -level[cited[it]] } else null
    val seen = scratch.reason.resetSeen(cited.size)
    val out = scratch.reason.literals
    out.clear()
    if (includeExtraLit) {
        out.add(extraLit)
        seen.add(extraLit)
    }
    var remaining = slack.coerceAtLeast(0L).toULong()
    for (k in 0 until cited.size) {
        state.work++
        val j = cited[order?.get(k) ?: k]
        val c = coeffs[j]
        val v = vars[j]
        val citeMin = if (useLo) c > 0 else c < 0
        val b = bound[j]
        val orig = state.rootDomains[v]
        // `citedTerms` guarantees `b` is strictly tighter than its root bound, so the unsigned gap is exact.
        val room = if (citeMin) b.toULong() - orig.min.toULong() else orig.max.toULong() - b.toULong()
        val magnitude = if (c >= 0L) c.toULong() else 0UL - c.toULong()
        val step = if (remaining > 0UL && lift[j]) minOf(remaining / magnitude, room) else 0UL
        remaining -= step * magnitude
        if (step == room) continue
        val lit = boundLiteralLiftedBy(state, v, citeMin, b, step)
        if (seen.add(lit)) out.add(lit)
    }
    if (out.size == 0) return null
    return out.toIntArray()
}

// The terms a reason cites: every one off its root bound on the cited side, and only those above the root when any
// is. Its own method, as is `boundLiteralLiftedBy`, so the lifting loop compiles small.
@Suppress("LongParameterList")
private fun citedTerms(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    useLo: Boolean,
    excludeIdx: Int,
    bound: LongArray,
    aboveRoot: BooleanArray,
    cited: IntArrayList,
) {
    val anyAboveRoot = anyAboveRoot(state, vars.size, excludeIdx) { aboveRoot[it] }
    for (j in vars.indices) {
        state.work++
        if (j == excludeIdx) continue
        val c = coeffs[j]
        if (c == 0L) continue
        val v = vars[j]
        if (anyAboveRoot && !aboveRoot[j]) continue
        val citeMin = if (useLo) c > 0 else c < 0
        val orig = state.rootDomains[v]
        if (if (citeMin) bound[j] > orig.min else bound[j] < orig.max) cited.add(j)
    }
}

private fun boundLiteralLiftedBy(state: PropagationState, v: Int, citeMin: Boolean, b: Long, step: ULong): Int =
    if (citeMin) {
        Lit.make(state.atomVarGe(v, (b.toULong() - step).toLong()), false)
    } else {
        Lit.make(state.atomVarLe(v, (b.toULong() + step).toLong()), false)
    }

private fun liftable(state: PropagationState, v: Int, citeMin: Boolean, level: Int): Boolean {
    if (level <= 0) return false
    if (level < state.currentLevel) return true
    val reason = if (citeMin) state.intMinReason[v] else state.intMaxReason[v]
    val decisions = state.levelToDecisionVar
    return reason < 0 && decisions.size == level && decisions[level - 1] == state.problem.numBoolVars + v
}

private class CompactProgress(private val ownerState: PropagationState) : PausedScan<CompactScan>() {
    override fun park(state: PropagationState, scan: CompactScan) {
        if (!hasPending) ownerState.pausedCompactScans++
        super.park(state, scan)
    }

    override fun restore() {
        if (hasPending) {
            super.restore()
            ownerState.pausedCompactScans--
        }
    }
}

internal const val SETTLE_UNDECIDED = 0
internal const val SETTLE_TRUE = 1
internal const val SETTLE_FALSE = 2
internal const val SETTLE_NEEDS_ALL_BOUNDS = 3

internal interface CompactBoundsReason {
    fun collectAllBoundsReason(state: PropagationState, vars: IntArray): IntArray?
}

// Two full passes of at most this many terms stay within one poll batch without touching finiteWork.
private const val HALF_PREPARATION_BATCH = PROPAGATION_PREPARATION_BATCH_SIZE / 2

@Suppress("LongParameterList")
private fun newCompactScan(
    state: PropagationState,
    interruptible: Boolean,
    scanned: Int = 0,
    sumLo: Long = 0L,
    sumHi: Long = 0L,
    loOverflow: Boolean = false,
    hiOverflow: Boolean = false,
    productOverflow: Boolean = false,
    widest: ULong = 0uL,
    enforcing: Boolean = false,
    untilPoll: Int = PROPAGATION_PREPARATION_BATCH_SIZE,
): CompactScan {
    state.compactScanAllocations++
    return CompactScan(
        interruptible = interruptible,
        scanned = scanned,
        sumLo = sumLo,
        sumHi = sumHi,
        loOverflow = loOverflow,
        hiOverflow = hiOverflow,
        productOverflow = productOverflow,
        widest = widest,
        enforcing = enforcing,
        untilPoll = untilPoll,
    )
}

@Suppress("LongParameterList")
private class CompactScan(
    val interruptible: Boolean,
    private var scanned: Int = 0,
    var sumLo: Long = 0L,
    var sumHi: Long = 0L,
    var loOverflow: Boolean = false,
    var hiOverflow: Boolean = false,
    var productOverflow: Boolean = false,
    // Ordered Long endpoints span at most ULong.MAX_VALUE. The widest span also records overflow.
    private var widest: ULong = 0uL,
    var enforcing: Boolean = false,
    // The queue polls between fires. Polling across short fires can abort a trial that must
    // restart from its first row on every slice. A long fire polls in preparation-sized batches.
    private var untilPoll: Int = PROPAGATION_PREPARATION_BATCH_SIZE,
) : CompactBoundsReason {
    val maxTermWidth: Long get() = widest.toLong()
    val termWidthOverflow: Boolean get() = maxTermWidth < 0L
    var next = 0
    var feasibility: OverflowActivity? = null
    var exclusion: WideExclusion? = null
    var reason: ExclusionReason? = null

    fun visit(state: PropagationState) {
        if (interruptible && state.work >= state.workLimit) throw FinitePropagationInterrupted()
        if (untilPoll == 0) {
            untilPoll = PROPAGATION_PREPARATION_BATCH_SIZE
            state.finiteWork.checkNow(PROPAGATION_PREPARATION_BATCH_SIZE)
        }
        untilPoll--
        state.work++
    }

    fun sum(state: PropagationState, coeffs: LongArray, vars: IntArray) {
        while (scanned < vars.size && !productOverflow) {
            visit(state)
            // No domain changes during summation. Stop the batch at the next grant or poll,
            // and charge only the terms read if a product overflows before then.
            val afterFirst = scanned + 1
            val room = minOf(untilPoll, vars.size - afterFirst)
            val extra = if (interruptible) minOf(room.toLong(), state.workLimit - state.work).toInt() else room
            scanned = sumUntil(state, coeffs, vars, afterFirst + extra)
            val additional = scanned - afterFirst
            state.work += additional
            untilPoll -= additional
        }
    }

    private fun sumUntil(state: PropagationState, coeffs: LongArray, vars: IntArray, end: Int): Int {
        var loSum = sumLo
        var hiSum = sumHi
        var maxSpan = widest
        var loOv = loOverflow
        var hiOv = hiOverflow
        val domains = state.intDomains
        for (i in scanned until end) {
            val d = domains[vars[i]]
            val c = coeffs[i]
            val min = d.min
            val max = d.max
            // Signed 32-bit operands fit both endpoint products in a word.
            val productBits = (c xor (c shr 63)) or (min xor (min shr 63)) or (max xor (max shr 63))
            if (productBits ushr 31 != 0L && (mulOverflows(c, min) || mulOverflows(c, max))) {
                sumLo = loSum
                sumHi = hiSum
                widest = maxSpan
                loOverflow = loOv
                hiOverflow = hiOv
                productOverflow = true
                return i + 1
            }
            val a = c * min
            val b = c * max
            val lo = if (a <= b) a else b
            val hi = if (a <= b) b else a
            maxSpan = maxOf(maxSpan, (hi - lo).toULong())
            loOv = loOv or addOverflows(loSum, lo)
            hiOv = hiOv or addOverflows(hiSum, hi)
            loSum += lo
            hiSum += hi
        }
        sumLo = loSum
        sumHi = hiSum
        widest = maxSpan
        loOverflow = loOv
        hiOverflow = hiOv
        return end
    }

    // Skipping the second pass saves the reads but still owes its visit debits.
    fun skipPass(state: PropagationState, size: Int): Boolean {
        val remaining = size - next
        if (interruptible && state.workLimit - state.work < remaining) {
            val paid = (state.workLimit - state.work).coerceAtLeast(0L)
            state.work += paid
            next += paid.toInt()
            throw FinitePropagationInterrupted()
        }
        state.work += remaining
        return true
    }

    override fun collectAllBoundsReason(state: PropagationState, vars: IntArray): IntArray? {
        if (state.currentLevel == 0 && !state.undoLogging) return null
        if (!interruptible) return state.composeIntVarAtomAntecedents(vars)
        val pending = reason ?: ExclusionReason(
            index = -1, forbidden = 0L, extraLit = 0, includeExtraLit = false,
        ).also { reason = it }
        val premises = pending.collect(state, vars)
        reason = null
        return premises
    }
}

private class OverflowActivity {
    val lo = Int128()
    val hi = Int128()
    var next = 0
    var checked = false
}

// Detects definite violation only, so an overflowing state is still rejected exactly; tightening resumes once
// the domains narrow back into 64 bits.
private fun CompactScan.linearFeasible128(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
): Boolean {
    val activity = feasibility ?: OverflowActivity().also { feasibility = it }
    if (activity.checked) return true
    val lo = activity.lo
    val hi = activity.hi
    while (activity.next < vars.size) {
        visit(state)
        val i = activity.next++
        val d = state.intDomains[vars[i]]
        val c = coeffs[i]
        if (c >= 0L) {
            lo.addProduct(c, d.min)
            hi.addProduct(c, d.max)
        } else {
            lo.addProduct(c, d.max)
            hi.addProduct(c, d.min)
        }
    }
    activity.checked = true
    if (hasUpper) lo.addProduct(-1L, upper)
    if (hasLower) hi.addProduct(-1L, lower)
    if (lo.overflow || hi.overflow) return true
    val signLo = int128Sign(lo)
    val signHi = int128Sign(hi)
    return (!hasUpper || signLo <= 0) && (!hasLower || signHi >= 0)
}

private fun int128Sign(v: Int128): Int = when {
    v.hi < 0L -> -1
    v.hi == 0L && v.lo == 0L -> 0
    else -> 1
}

// How far the other terms' cited side may loosen while `c·x ⟨op⟩ s` still yields the bound `t` on x, in sum
// units: `c·t + |c| − 1 + offset`, where `offset` is `−s` for a `≤` row and `s` for a `≥` row (with `c` negated).
// Zero on overflow, which lifts nothing.
private fun liftBudget(c: Long, t: Long, offset: Long): Long {
    if (mulOverflows(c, t)) return 0L
    val ct = c * t
    val ac = abs(c) - 1
    if (addOverflows(ct, ac)) return 0L
    val head = ct + ac
    if (addOverflows(head, offset)) return 0L
    return (head + offset).coerceAtLeast(0L)
}

// The magnitude check spares the propagation hot loop a division on ordinary domains.
private fun mulOverflows(a: Long, b: Long): Boolean {
    if (((a xor (a shr 63)) or (b xor (b shr 63))) ushr 31 == 0L) return false
    if (a == 0L || b == 0L) return false
    if (b == -1L) return a == Long.MIN_VALUE
    return (a * b) / b != a
}

private fun addOverflows(a: Long, b: Long): Boolean = ((a xor (a + b)) and (b xor (a + b))) < 0L

private fun subOverflows(a: Long, b: Long): Boolean = ((a xor b) and (a xor (a - b))) < 0L

// Overflow skips bound tightening on the affected side. Disequalities need only the fixed terms,
// so they can still remove a value even when an endpoint product overflows.
internal fun propagateLinearBounds(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    op: LinearOp,
    bound: Long,
    extraLit: Int = 0,
    includeExtraLit: Boolean = false,
    factorId: Int = -1,
    termIndex: IntArray? = null,
): Boolean = propagateLinearInterval(
    state, coeffs, vars, bound, bound,
    hasLower = op != LinearOp.LE,
    hasUpper = op != LinearOp.GE,
    excludesPoint = op == LinearOp.NE,
    extraLit, includeExtraLit, factorId, termIndex,
)

private fun canStartCompactFast(state: PropagationState, size: Int): Boolean =
    size <= PROPAGATION_PREPARATION_BATCH_SIZE && state.workLimit - state.work >= size

// Accumulates a short row in local registers so completed fires never allocate a resumable scan.
private inline fun sumCompactFast(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    finish: (
        scanned: Int,
        sumLo: Long,
        sumHi: Long,
        widest: ULong,
        loOverflow: Boolean,
        hiOverflow: Boolean,
        productOverflow: Boolean,
    ) -> Boolean,
): Boolean {
    var sumLo = 0L
    var sumHi = 0L
    var widest = 0uL
    var loOverflow = false
    var hiOverflow = false
    var productOverflow = false
    val domains = state.intDomains
    val n = vars.size
    var scanned = 0
    while (scanned < n) {
        val d = domains[vars[scanned]]
        val c = coeffs[scanned]
        val min = d.min
        val max = d.max
        // Signed 32-bit operands fit both endpoint products in a word.
        val productBits = (c xor (c shr 63)) or (min xor (min shr 63)) or (max xor (max shr 63))
        if (productBits ushr 31 != 0L && (mulOverflows(c, min) || mulOverflows(c, max))) {
            productOverflow = true
            scanned++
            break
        }
        val a = c * min
        val b = c * max
        val lo = if (a <= b) a else b
        val hi = if (a <= b) b else a
        widest = maxOf(widest, (hi - lo).toULong())
        loOverflow = loOverflow or addOverflows(sumLo, lo)
        hiOverflow = hiOverflow or addOverflows(sumHi, hi)
        sumLo += lo
        sumHi += hi
        scanned++
    }
    state.work += scanned
    return finish(scanned, sumLo, sumHi, widest, loOverflow, hiOverflow, productOverflow)
}

@Suppress("LongParameterList")
internal fun propagateLinearInterval(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    excludesPoint: Boolean = false,
    extraLit: Int = 0,
    includeExtraLit: Boolean = false,
    factorId: Int = -1,
    termIndex: IntArray? = null,
): Boolean {
    if (hasLower && hasUpper && lower > upper) return false
    if (state.pausedCompactScans == 0 && canStartCompactFast(state, vars.size)) {
        return propagateLinearIntervalFast(
            state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
            extraLit, includeExtraLit, factorId, termIndex,
        )
    }
    return propagateLinearIntervalResumable(
        state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
        extraLit, includeExtraLit, factorId, termIndex,
    )
}

@Suppress("LongParameterList")
private fun propagateLinearIntervalFast(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    excludesPoint: Boolean,
    extraLit: Int,
    includeExtraLit: Boolean,
    factorId: Int,
    termIndex: IntArray?,
): Boolean = sumCompactFast(state, coeffs, vars) { scanned, sumLo, sumHi, widest, loOv, hiOv, prodOv ->
    if (prodOv || loOv || hiOv) {
        return@sumCompactFast finishEnforceFromScan(
            state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
            extraLit, includeExtraLit, factorId, termIndex, resumable = true, isIndicated = false,
            scanned, sumLo, sumHi, widest, loOv, hiOv, prodOv,
        )
    }
    enforceCompactFast(
        state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
        extraLit, includeExtraLit, factorId, termIndex, resumable = true, isIndicated = false,
        sumLo, sumHi, widest,
    )
}

@Suppress("LongParameterList")
private fun propagateLinearIntervalResumable(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    excludesPoint: Boolean,
    extraLit: Int,
    includeExtraLit: Boolean,
    factorId: Int,
    termIndex: IntArray?,
): Boolean {
    // Composite factors own the payload and may run several rows before they can yield.
    val owner = if (factorId in 0 until state.totalFactorCount) state.factorAt(factorId) else null
    val standalone = owner is LinearPropagator || owner is LinearIntervalPropagator
    val progress = if (standalone) state.refPayload[factorId] as? CompactProgress else null
    val paused = progress?.resume(state)
    if (paused == null && canStartCompactFast(state, vars.size)) {
        return propagateLinearIntervalFast(
            state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
            extraLit, includeExtraLit, factorId, termIndex,
        )
    }
    val direct = factorId < 0 && state.currentFactor < 0
    val scan = paused ?: newCompactScan(state, interruptible = standalone || direct)
    return runIntervalCompactScan(
        state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
        extraLit, includeExtraLit, factorId, termIndex, standalone, progress, scan,
    )
}

@Suppress("LongParameterList")
private fun runIntervalCompactScan(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    excludesPoint: Boolean,
    extraLit: Int,
    includeExtraLit: Boolean,
    factorId: Int,
    termIndex: IntArray?,
    ownsSlot: Boolean,
    progress: CompactProgress?,
    scan: CompactScan,
): Boolean = try {
    scan.sum(state, coeffs, vars)
    val ok = scan.enforce(
        state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
        extraLit, includeExtraLit, factorId, termIndex,
    )
    progress?.restore()
    ok
} catch (stop: FinitePropagationInterrupted) {
    if (ownsSlot) {
        val slot = progress ?: CompactProgress(state).also { state.refPayload[factorId] = it }
        slot.park(state, scan)
    }
    throw stop
}

// Reuses one activity scan across indicator settling and demanded bound enforcement, avoiding
// a second pass when the indicator is active and leaving pair-equality payloads untouched.
@Suppress("LongParameterList")
internal fun propagateIndicatedCompactLinear(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    factorId: Int,
    resumable: Boolean,
    indicator: IndicatedLinearPropagator,
    effectiveOp: LinearOp?,
    effectiveBound: Long,
    complementOverflow: Boolean,
    cause: Int,
): Boolean {
    if (state.pausedCompactScans == 0 && canStartCompactFast(state, vars.size)) {
        return propagateIndicatedCompactFast(
            state, coeffs, vars, factorId, resumable, indicator, effectiveOp, effectiveBound, complementOverflow, cause,
        )
    }
    return propagateIndicatedCompactResumable(
        state, coeffs, vars, factorId, resumable, indicator, effectiveOp, effectiveBound, complementOverflow, cause,
    )
}

@Suppress("LongParameterList", "ReturnCount")
private fun propagateIndicatedCompactFast(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    factorId: Int,
    resumable: Boolean,
    indicator: IndicatedLinearPropagator,
    effectiveOp: LinearOp?,
    effectiveBound: Long,
    complementOverflow: Boolean,
    cause: Int,
): Boolean = sumCompactFast(state, coeffs, vars) { scanned, sumLo, sumHi, widest, loOv, hiOv, prodOv ->
    if (prodOv || loOv || hiOv) {
        return@sumCompactFast finishIndicatedFromScan(
            state, coeffs, vars, factorId, resumable, indicator, effectiveOp, effectiveBound, complementOverflow, cause,
            scanned, sumLo, sumHi, widest, loOv, hiOv, prodOv,
        )
    }
    when (indicator.settleCompact(state, factorId, coeffs, hasRange = true, sumLo, sumHi, scan = null)) {
        SETTLE_TRUE -> return@sumCompactFast true
        SETTLE_FALSE -> return@sumCompactFast false
        SETTLE_NEEDS_ALL_BOUNDS -> return@sumCompactFast finishIndicatedFromScan(
            state, coeffs, vars, factorId, resumable, indicator, effectiveOp, effectiveBound, complementOverflow, cause,
            scanned, sumLo, sumHi, widest, loOverflow = false, hiOverflow = false, productOverflow = false,
        )
    }
    if (effectiveOp == null) return@sumCompactFast true
    if (complementOverflow) return@sumCompactFast false
    enforceCompactFast(
        state, coeffs, vars,
        lower = effectiveBound, upper = effectiveBound,
        hasLower = effectiveOp != LinearOp.LE,
        hasUpper = effectiveOp != LinearOp.GE,
        excludesPoint = effectiveOp == LinearOp.NE,
        extraLit = cause, includeExtraLit = true, factorId = factorId, termIndex = null,
        resumable = resumable, isIndicated = true,
        sumLo = sumLo, sumHi = sumHi, widest = widest,
    )
}

@Suppress("LongParameterList")
private fun propagateIndicatedCompactResumable(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    factorId: Int,
    resumable: Boolean,
    indicator: IndicatedLinearPropagator,
    effectiveOp: LinearOp?,
    effectiveBound: Long,
    complementOverflow: Boolean,
    cause: Int,
): Boolean {
    val owner = if (factorId in 0 until state.totalFactorCount) state.factorAt(factorId) else null
    val ownsSlot = resumable && owner is IndicatedLinearPropagator
    val progress = if (ownsSlot) state.refPayload[factorId] as? CompactProgress else null
    val paused = progress?.resume(state)
    if (paused == null && canStartCompactFast(state, vars.size)) {
        return propagateIndicatedCompactFast(
            state, coeffs, vars, factorId, resumable, indicator, effectiveOp, effectiveBound, complementOverflow, cause,
        )
    }
    val direct = factorId < 0 && state.currentFactor < 0
    val scan = paused ?: newCompactScan(state, interruptible = ownsSlot || direct)
    return runIndicatedCompactScan(
        state, coeffs, vars, factorId, ownsSlot, progress, scan, indicator, effectiveOp, effectiveBound,
        complementOverflow, cause,
    )
}

@Suppress("LongParameterList")
private fun finishIndicatedFromScan(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    factorId: Int,
    resumable: Boolean,
    indicator: IndicatedLinearPropagator,
    effectiveOp: LinearOp?,
    effectiveBound: Long,
    complementOverflow: Boolean,
    cause: Int,
    scanned: Int,
    sumLo: Long,
    sumHi: Long,
    widest: ULong,
    loOverflow: Boolean,
    hiOverflow: Boolean,
    productOverflow: Boolean,
): Boolean {
    val owner = if (factorId in 0 until state.totalFactorCount) state.factorAt(factorId) else null
    val ownsSlot = resumable && owner is IndicatedLinearPropagator
    val progress = if (ownsSlot) state.refPayload[factorId] as? CompactProgress else null
    val direct = factorId < 0 && state.currentFactor < 0
    val scan = newCompactScan(
        state = state,
        interruptible = ownsSlot || direct,
        scanned = scanned,
        sumLo = sumLo,
        sumHi = sumHi,
        loOverflow = loOverflow,
        hiOverflow = hiOverflow,
        productOverflow = productOverflow,
        widest = widest,
        enforcing = false,
        untilPoll = PROPAGATION_PREPARATION_BATCH_SIZE - scanned,
    )
    return runIndicatedCompactScan(
        state, coeffs, vars, factorId, ownsSlot, progress, scan, indicator, effectiveOp, effectiveBound,
        complementOverflow, cause,
    )
}

@Suppress("LongParameterList")
private fun runIndicatedCompactScan(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    factorId: Int,
    ownsSlot: Boolean,
    progress: CompactProgress?,
    scan: CompactScan,
    indicator: IndicatedLinearPropagator,
    effectiveOp: LinearOp?,
    effectiveBound: Long,
    complementOverflow: Boolean,
    cause: Int,
): Boolean = try {
    scan.sum(state, coeffs, vars)
    val settled = if (!scan.enforcing) {
        scan.settleOrStartIndicatedCompact(
            state, factorId, coeffs, indicator, effectiveOp, complementOverflow,
        )
    } else {
        null
    }
    val ok = settled ?: run {
        val op = checkNotNull(effectiveOp)
        scan.enforce(
            state, coeffs, vars,
            lower = effectiveBound, upper = effectiveBound,
            hasLower = op != LinearOp.LE,
            hasUpper = op != LinearOp.GE,
            excludesPoint = op == LinearOp.NE,
            extraLit = cause, includeExtraLit = true, factorId = factorId, termIndex = null,
        )
    }
    progress?.restore()
    ok
} catch (stop: FinitePropagationInterrupted) {
    if (ownsSlot) {
        val slot = progress ?: CompactProgress(state).also { state.refPayload[factorId] = it }
        slot.park(state, scan)
    }
    throw stop
}

@Suppress("LongParameterList", "ReturnCount")
private fun enforceCompactFast(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    excludesPoint: Boolean,
    extraLit: Int,
    includeExtraLit: Boolean,
    factorId: Int,
    termIndex: IntArray?,
    resumable: Boolean,
    isIndicated: Boolean,
    sumLo: Long,
    sumHi: Long,
    widest: ULong,
): Boolean {
    val n = vars.size
    val maxTermWidth = widest.toLong()
    if (excludesPoint) {
        if (sumLo == upper && sumHi == lower) return false
        if ((upper !in sumLo..sumHi ||
                (maxTermWidth >= 0L && (subOverflows(sumHi, sumLo) || sumHi - sumLo > maxTermWidth))) &&
            state.workLimit - state.work >= n
        ) {
            state.work += n
            return true
        }
        return finishEnforceFromScan(
            state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint = true,
            extraLit, includeExtraLit, factorId, termIndex, resumable, isIndicated,
            scanned = n, sumLo, sumHi, widest, loOverflow = false, hiOverflow = false, productOverflow = false,
        )
    }
    if ((hasUpper && sumLo > upper) || (hasLower && sumHi < lower)) return false
    if (maxTermWidth >= 0L) {
        val loSlackCoversTerms = !hasUpper || (!subOverflows(upper, sumLo) && upper - sumLo >= maxTermWidth)
        val hiSlackCoversTerms = !hasLower || (!subOverflows(sumHi, lower) && sumHi - lower >= maxTermWidth)
        if (loSlackCoversTerms && hiSlackCoversTerms) {
            if (state.workLimit - state.work >= n) {
                state.work += n
                return true
            }
            return finishEnforceFromScan(
                state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint = false,
                extraLit, includeExtraLit, factorId, termIndex, resumable, isIndicated,
                scanned = n, sumLo, sumHi, widest, loOverflow = false, hiOverflow = false, productOverflow = false,
            )
        }
    }
    if (state.workLimit == Long.MAX_VALUE && n <= HALF_PREPARATION_BATCH) {
        return tightenLinearTerms(
            state, coeffs, vars, lower, upper, hasLower, hasUpper, sumLo, sumHi,
            extraLit, includeExtraLit, factorId, termIndex, scan = null,
        )
    }
    return finishEnforceFromScan(
        state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint = false,
        extraLit, includeExtraLit, factorId, termIndex, resumable, isIndicated,
        scanned = n, sumLo, sumHi, widest, loOverflow = false, hiOverflow = false, productOverflow = false,
    )
}

@Suppress("LongParameterList")
private fun finishEnforceFromScan(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    excludesPoint: Boolean,
    extraLit: Int,
    includeExtraLit: Boolean,
    factorId: Int,
    termIndex: IntArray?,
    resumable: Boolean,
    isIndicated: Boolean,
    scanned: Int,
    sumLo: Long,
    sumHi: Long,
    widest: ULong,
    loOverflow: Boolean,
    hiOverflow: Boolean,
    productOverflow: Boolean,
): Boolean {
    val owner = if (factorId in 0 until state.totalFactorCount) state.factorAt(factorId) else null
    val ownsSlot = if (isIndicated) {
        resumable && owner is IndicatedLinearPropagator
    } else {
        owner is LinearPropagator || owner is LinearIntervalPropagator
    }
    val progress = if (ownsSlot) state.refPayload[factorId] as? CompactProgress else null
    val direct = factorId < 0 && state.currentFactor < 0
    val scan = newCompactScan(
        state = state,
        interruptible = ownsSlot || direct,
        scanned = scanned,
        sumLo = sumLo,
        sumHi = sumHi,
        loOverflow = loOverflow,
        hiOverflow = hiOverflow,
        productOverflow = productOverflow,
        widest = widest,
        enforcing = isIndicated,
        untilPoll = PROPAGATION_PREPARATION_BATCH_SIZE - scanned,
    )
    return runIntervalCompactScan(
        state, coeffs, vars, lower, upper, hasLower, hasUpper, excludesPoint,
        extraLit, includeExtraLit, factorId, termIndex, ownsSlot, progress, scan,
    )
}

@Suppress("LongParameterList")
private fun CompactScan.settleOrStartIndicatedCompact(
    state: PropagationState,
    factorId: Int,
    coeffs: LongArray,
    indicator: IndicatedLinearPropagator,
    effectiveOp: LinearOp?,
    complementOverflow: Boolean,
): Boolean? {
    val hasRange = !productOverflow && !loOverflow && !hiOverflow
    val decided = indicator.settleCompact(state, factorId, coeffs, hasRange, sumLo, sumHi, scan = this)
    return when {
        decided == SETTLE_TRUE -> true
        decided == SETTLE_FALSE -> false
        effectiveOp == null -> true
        complementOverflow -> false
        else -> {
            enforcing = true
            null
        }
    }
}

@Suppress("LongParameterList")
private fun CompactScan.enforce(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    excludesPoint: Boolean,
    extraLit: Int,
    includeExtraLit: Boolean,
    factorId: Int,
    termIndex: IntArray?,
): Boolean {
    if (productOverflow || loOverflow || hiOverflow) {
        // A product overflow loses both sides. A sum overflow can leave one side usable.
        if (excludesPoint) return excludeWideValue(state, coeffs, vars, upper, extraLit, includeExtraLit)
        val feasible = linearFeasible128(state, coeffs, vars, lower, upper, hasLower, hasUpper)
        if (!feasible || productOverflow) return feasible
    }
    if (excludesPoint) {
        if (sumLo == upper && sumHi == lower) return false
        // A value can be forbidden only if every other term is fixed. A wider sum leaves
        // some variation after removing even the widest term.
        if (upper !in sumLo..sumHi ||
            (!termWidthOverflow && (subOverflows(sumHi, sumLo) || sumHi - sumLo > maxTermWidth))
        ) {
            return skipPass(state, vars.size)
        }
        return excludeNotEqualValues(state, coeffs, vars, upper, extraLit, includeExtraLit)
    }
    val useUpper = hasUpper && !loOverflow
    val useLower = hasLower && !hiOverflow
    if ((useUpper && sumLo > upper) || (useLower && sumHi < lower)) return false
    if (!loOverflow && !hiOverflow && !termWidthOverflow) {
        val loSlackCoversTerms = !hasUpper ||
            (!subOverflows(upper, sumLo) && upper - sumLo >= maxTermWidth)
        val hiSlackCoversTerms = !hasLower ||
            (!subOverflows(sumHi, lower) && sumHi - lower >= maxTermWidth)
        if (loSlackCoversTerms && hiSlackCoversTerms) {
            return skipPass(state, vars.size)
        }
    }
    return tightenLinearTerms(
        state,
        coeffs,
        vars,
        lower,
        upper,
        useLower,
        useUpper,
        sumLo,
        sumHi,
        extraLit,
        includeExtraLit,
        factorId,
        termIndex,
        scan = this,
    )
}

internal fun propagateWordSafeLinearUpperBound(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
): Boolean {
    var minimum = 0L
    var widestTerm = 0L
    for (index in vars.indices) {
        state.work++
        val domain = state.intDomains[vars[index]]
        val coefficient = coeffs[index]
        val first = coefficient * domain.min
        val second = coefficient * domain.max
        val lower = minOf(first, second)
        minimum += lower
        widestTerm = maxOf(widestTerm, maxOf(first, second) - lower)
    }
    if (minimum > bound) return false
    if (!subOverflows(bound, minimum) && bound - minimum >= widestTerm) {
        state.work += vars.size
        return true
    }
    return propagateWordSafeLinearUpperBoundFrom(state, coeffs, vars, bound, minimum, extraLit, includeExtraLit)
}

// [propagateWordSafeLinearUpperBound] from a maintained least activity, which must equal the sum of the current bounds
// that minimize each term.
@Suppress("LongParameterList")
internal fun propagateWordSafeLinearUpperBoundFrom(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    minimum: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
): Boolean {
    if (minimum > bound) return false
    return tightenLinearTerms(
        state, coeffs, vars, lower = 0L, upper = bound, hasLower = false, hasUpper = true,
        sumLo = minimum, sumHi = 0L,
        extraLit = extraLit, includeExtraLit = includeExtraLit, factorId = -1,
    )
}

// The `≠` pass and the bound-tightening pass are their own methods so each compiles apart from the summing loop: in one
// body every loop entered on-stack recompiled the whole of it.
private fun CompactScan.excludeNotEqualValues(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
): Boolean {
    if (exclusion != null) return excludeWideValue(state, coeffs, vars, bound, extraLit, includeExtraLit)
    val pending = reason
    if (pending != null && !pending.exclude(state, vars)) return false
    reason = null
    while (next < vars.size) {
        visit(state)
        val i = next++
        val c = coeffs[i]
        if (c == 0L) continue
        val v = vars[i]
        val d = state.intDomains[v]
        val a = c * d.min
        val b = c * d.max
        val loTerm = if (a <= b) a else b
        val hiTerm = if (a <= b) b else a
        if (subOverflows(sumLo, loTerm) || subOverflows(sumHi, hiTerm)) {
            return excludeWideValue(state, coeffs, vars, bound, extraLit, includeExtraLit)
        }
        val otherLo = sumLo - loTerm
        val otherHi = sumHi - hiTerm
        if (otherLo != otherHi) continue
        if (subOverflows(bound, otherLo)) {
            return excludeWideValue(state, coeffs, vars, bound, extraLit, includeExtraLit)
        }
        val rhs = bound - otherLo
        val forbidden = integralQuotientOrNull(rhs, c) ?: continue
        if (!excludeLinearValue(state, vars, i, forbidden, extraLit, includeExtraLit)) return false
    }
    return true
}

// With two unfixed nonzero terms, each value of either term has support from the other.
// Accumulate only the fixed contributions, which can exceed even 128 bits before cancelling.
private fun CompactScan.excludeWideValue(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
): Boolean {
    reason?.let { return it.exclude(state, vars) }
    val wide = exclusion ?: WideExclusion(bound).also { exclusion = it }
    val residual = wide.residual
    while (wide.next < vars.size) {
        visit(state)
        val i = wide.next++
        val c = coeffs[i]
        if (c == 0L) continue
        val domain = state.intDomains[vars[i]]
        if (domain.isFixed) {
            residual.subtractProduct(c, domain.min)
        } else {
            if (wide.free >= 0) return true
            wide.free = i
        }
    }
    val free = wide.free
    if (free < 0) return !residual.isZero()
    val c = coeffs[free]
    val forbidden = if (residual.fitsLong()) {
        integralQuotientOrNull(residual.toLong(), c)
    } else {
        integralQuotientOrNull(residual.toBigInt(), bigIntOf(c))
    } ?: return true
    return excludeLinearValue(state, vars, free, forbidden, extraLit, includeExtraLit)
}

private class WideExclusion(bound: Long) {
    val residual = ExactIntSum().also { it.set(bound) }
    var free = -1
    var next = 0
}

private fun CompactScan.excludeLinearValue(
    state: PropagationState,
    vars: IntArray,
    index: Int,
    forbidden: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
): Boolean {
    val v = vars[index]
    if (forbidden !in state.intDomains[v]) return true
    // Conflict analysis never reads a root reason.
    if (state.currentLevel == 0) return state.excludeIntValue(v, forbidden, null)
    if (!interruptible) {
        val premises = collectLinearTightenAntecedents(state, vars, index, extraLit, includeExtraLit)
        return state.excludeIntValue(v, forbidden, premises)
    }
    val pending = ExclusionReason(index, forbidden, extraLit, includeExtraLit)
    reason = pending
    val ok = pending.exclude(state, vars)
    reason = null
    return ok
}

// A disequality cites both endpoints of every other pinned term. Keep both passes resumable
// so no exclusion reaches the trail with only a prefix of its premises.
private class ExclusionReason(
    private val index: Int,
    private val forbidden: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
) {
    private val seen = IntHashSet()
    private val out = IntArrayList()
    private var checked = 0
    private var aboveRoot = false
    private var cited = 0

    init {
        if (includeExtraLit) {
            seen.add(extraLit)
            out.add(extraLit)
        }
    }

    fun collect(state: PropagationState, vars: IntArray): IntArray? {
        while (!aboveRoot && checked < vars.size) {
            state.checkFiniteWork()
            val j = checked++
            aboveRoot = j != index && state.intLevel[vars[j]] > 0
        }
        while (cited < vars.size) {
            state.checkFiniteWork()
            val j = cited++
            if (j == index) continue
            val v = vars[j]
            if (aboveRoot && state.intLevel[v] <= 0) continue
            citeBound(state, v, lower = true, seen, out)
            citeBound(state, v, lower = false, seen, out)
        }
        return if (out.isEmpty()) null else out.toIntArray()
    }

    fun exclude(state: PropagationState, vars: IntArray): Boolean =
        state.excludeIntValue(vars[index], forbidden, collect(state, vars))
}

@Suppress("LongParameterList")
private fun tightenLinearTerms(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    lower: Long,
    upper: Long,
    hasLower: Boolean,
    hasUpper: Boolean,
    sumLo: Long,
    sumHi: Long,
    extraLit: Int,
    includeExtraLit: Boolean,
    factorId: Int,
    termIndex: IntArray? = null,
    scan: CompactScan? = null,
): Boolean {
    val rootFact = state.currentLevel == 0
    // A sum's reason costs O(arity) to build, and lifting it materializes order atoms that every later bound move
    // must wake; most are never read, so it is recorded lazily and built only if conflict analysis reaches it,
    // from the bounds the undo log recovers. A lazy reason names its term by `termIndex(i)` when given: the index
    // in the row whose factor explains it, of which these terms are part.
    val lazy = state.undoLogging && factorId >= 0
    fun reason(i: Int, useLo: Boolean, budget: Long): IntArray? = when {
        rootFact -> null

        lazy -> linearLazyReason(state, factorId, termIndex?.get(i) ?: i, useLo, budget, extraLit, includeExtraLit)

        else -> collectLinearLiftedAntecedents(
            state,
            coeffs,
            vars,
            useLo = useLo,
            slack = budget,
            excludeIdx = i,
            extraLit = extraLit,
            includeExtraLit = includeExtraLit,
        )
    }
    fun loReason(i: Int, budget: Long) = reason(i, useLo = true, budget)
    fun hiReason(i: Int, budget: Long) = reason(i, useLo = false, budget)
    for (i in (scan?.next ?: 0) until vars.size) {
        if (scan == null) {
            state.work++
        } else {
            scan.visit(state)
            scan.next = i + 1
        }
        val c = coeffs[i]
        if (c == 0L) continue
        val v = vars[i]
        val d = state.intDomains[v]
        val a = c * d.min
        val b = c * d.max
        val loTerm = if (a <= b) a else b
        val hiTerm = if (a <= b) b else a
        if (hasUpper && !subOverflows(sumLo, loTerm) && !subOverflows(upper, sumLo - loTerm)) {
            val slack0 = upper - (sumLo - loTerm)
            if (c > 0) {
                val t = slack0.floorDiv(c)
                if (!tightenLinearMax(state, v, t) { loReason(i, liftBudget(c, t, -slack0)) }) return false
            } else {
                val t = ceilDivLong(slack0, c)
                if (!tightenLinearMin(state, v, t) { loReason(i, liftBudget(c, t, -slack0)) }) return false
            }
        }
        if (hasLower && !subOverflows(sumHi, hiTerm) && !subOverflows(lower, sumHi - hiTerm)) {
            val needed = lower - (sumHi - hiTerm)
            // MIN_VALUE / -1 gives an upper bound above every Long value.
            if (c == -1L && needed == Long.MIN_VALUE) continue
            if (c > 0) {
                val t = ceilDivLong(needed, c)
                if (!tightenLinearMin(state, v, t) { hiReason(i, liftBudget(-c, t, needed)) }) return false
            } else {
                val t = needed.floorDiv(c)
                if (!tightenLinearMax(state, v, t) { hiReason(i, liftBudget(-c, t, needed)) }) return false
            }
        }
    }
    return true
}

internal fun linearSumRange(state: PropagationState, coeffs: LongArray, vars: IntArray): LongArray =
    linearSumRange(state, coeffs, vars) { minimum, maximum -> longArrayOf(minimum, maximum) }

internal inline fun <T> linearSumRange(
    state: PropagationState,
    coeffs: LongArray,
    vars: IntArray,
    finish: (Long, Long) -> T,
): T = linearRowExtrema(
    size = vars.size,
    initial = 0L,
    coefficient = { coeffs[it] },
    bounds = {
        state.work++
        state.intDomains[vars[it]]
    },
    nonNegative = { it >= 0L },
    endpoint = { domain, upper -> if (upper) domain.max else domain.min },
    addProduct = { sum, coefficient, bound ->
        // A partial range could wrongly establish an entailment after an overflow.
        if (mulOverflows(coefficient, bound)) return finish(Long.MIN_VALUE, Long.MAX_VALUE)
        val term = coefficient * bound
        if (addOverflows(sum, term)) return finish(Long.MIN_VALUE, Long.MAX_VALUE)
        sum + term
    },
    finish = finish,
)

private inline fun tightenLinearMin(state: PropagationState, v: Int, newMin: Long, reason: () -> IntArray?): Boolean =
    newMin <= state.intDomains[v].min || state.tightenIntMin(v, newMin, reason())

private inline fun tightenLinearMax(state: PropagationState, v: Int, newMax: Long, reason: () -> IntArray?): Boolean =
    newMax >= state.intDomains[v].max || state.tightenIntMax(v, newMax, reason())

internal fun integralQuotientOrNull(value: Long, divisor: Long): Long? = when {
    divisor == 0L -> null
    value == Long.MIN_VALUE && divisor == -1L -> null
    value % divisor != 0L -> null
    else -> value / divisor
}

internal fun unreachableEqualityReason(
    state: PropagationState,
    variable: Int,
    target: Long?,
    extraLit: Int? = null,
): IntArray? {
    val premise = target?.takeIf { it in state.rootDomains[variable] }?.let { value ->
        val domain = state.intDomains[variable]
        when {
            value < domain.min -> Lit.make(state.atomVarGe(variable, domain.min), false)
            value > domain.max -> Lit.make(state.atomVarLe(variable, domain.max), false)
            else -> Lit.make(state.atomVarEq(variable, value), true)
        }
    }
    return when {
        premise == null -> extraLit?.let { intArrayOf(it) }
        extraLit == null -> intArrayOf(premise)
        else -> intArrayOf(premise, extraLit)
    }
}
