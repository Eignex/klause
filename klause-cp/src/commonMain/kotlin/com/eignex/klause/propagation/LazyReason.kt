package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Lazy reasons. A deduction may record, in place of its literal array, a marker array naming the propagator,
// the trail position and level it was made at, and a propagator-specific payload. Conflict analysis reads every
// reason through `reasonOf`, which asks the propagator to build that one (`Propagator.explain`) only when the
// analysis resolves through it, so a reason that costs O(arity) to build costs nothing on deductions no conflict
// reaches (I. P. Gent, I. Miguel, N. C. A. Moore, "Lazy Explanations for Constraint Propagators", PADL 2010,
// https://doi.org/10.1007/978-3-642-11503-5_19). Layout: [LAZY_MARKER, factorId, trail position, level,
// payload...]. Literals are never negative, so the marker cannot be mistaken for one.

private const val LAZY_MARKER = -2
private const val HEADER = 4

internal const val LAZY_PAYLOAD = HEADER

// The factor slot of a lazy reason extended by literals (`extendReason`): no propagator builds it; it is its
// base, embedded after the literals, plus those literals.
private const val EXTENDED = -1

// The factor slot of a lazy reason an external deduction recorded from its premise list ([premiseReason]).
private const val PREMISES = -3

// The factor slot of a lazy reason for a pin the native lane's objective cutoff made ([objectiveCutoffReason]).
private const val OBJECTIVE_CUTOFF = -4

// The factor slot of a lazy reason for a pin a native-lane learned PB row made ([nativePbReason]).
private const val NATIVE_PB_ROW = -5

// The factor slot of a lazy reason for an atom pin a flat general-lane learned clause made ([flatClauseReason]).
private const val FLAT_LEARNED_CLAUSE = -6

// Negative values strictly below every special owner tag (-1..-6) stage a remapped learned factor id during
// two-pass compaction so aliased marker arrays are updated strictly once without allocating a visited set.
private const val REMAPPED_OWNER_BIAS = 16

// A premise bound takes three payload slots: the variable and side, then the endpoint's high and low words.
private const val PREMISE_BOUND_SLOTS = 3

internal class LinearBoundReasonScratch(val size: Int) {
    val bound = LongArray(size)
    val level = IntArray(size)
    val lift = BooleanArray(size)
    val aboveRoot = BooleanArray(size)
    val cited = IntArrayList()
    val reason = ReasonScratch()
}

internal class ReasonScratch {
    val literals = IntArrayList()

    private val seen = IntHashSet()
    private var peakSeen = 0

    fun resetSeen(citations: Int): IntHashSet {
        peakSeen = maxOf(peakSeen, seen.size)
        // A wide reason must not leave a large occupancy table to clear for narrow reasons.
        if (peakSeen / 2 > citations) {
            seen.clearToInitialCapacity()
            peakSeen = 0
        } else {
            seen.clear()
        }
        return seen
    }
}

internal inline fun <T> PropagationState.withLinearBoundReasonScratch(
    size: Int,
    use: (LinearBoundReasonScratch) -> T,
): T {
    if (size > RETAINED_REASON_TERMS) return use(LinearBoundReasonScratch(size))
    val scratch = linearBoundReasonScratch?.takeIf { it.size >= size } ?: LinearBoundReasonScratch(size)
    // Historical bound establishment can build another reason before this one is complete.
    linearBoundReasonScratch = null
    return try {
        use(scratch)
    } finally {
        if ((linearBoundReasonScratch?.size ?: 0) <= scratch.size) linearBoundReasonScratch = scratch
    }
}

internal fun isLazyReason(reason: IntArray?): Boolean =
    reason != null && reason.isNotEmpty() && reason[0] == LAZY_MARKER

internal fun isPremiseReason(reason: IntArray?): Boolean =
    reason != null && isLazyReason(reason) && reason[1] == PREMISES

internal fun PropagationState.lazyReason(payload: IntArray, factorId: Int = currentFactor): IntArray {
    val out = lazyReasonSlots(payload.size, factorId)
    payload.copyInto(out, LAZY_PAYLOAD)
    return out
}

// The reason of a deduction made now: none at the root, `payload` for its propagator to explain while the undo log
// records, else what `eager` cites from the live state.
internal inline fun PropagationState.deductionReason(
    payload: () -> IntArray,
    eager: () -> IntArray?,
): IntArray? = when {
    currentLevel == 0 || !trackExplanations -> null
    undoLogging -> lazyReason(payload())
    else -> eager()
}

// Filled in place by the caller, so a deduction made on every propagation allocates only its marker.
internal fun PropagationState.lazyReasonSlots(size: Int, factorId: Int = currentFactor): IntArray {
    check(factorId >= 0) { "a lazy reason needs the factor that explains it" }
    return lazyMarker(factorId, size)
}

private fun PropagationState.lazyMarker(owner: Int, payloadSize: Int): IntArray {
    val out = IntArray(HEADER + payloadSize)
    out[0] = LAZY_MARKER
    out[1] = owner
    out[2] = undo.size
    out[3] = currentLevel
    return out
}

internal fun PropagationState.premiseReason(payload: IntArray): IntArray {
    val out = lazyMarker(PREMISES, payload.size)
    payload.copyInto(out, LAZY_PAYLOAD)
    return out
}

// The term the native lane's objective cutoff pinned, and the overshoot its reason may leave uncited.
internal fun PropagationState.objectiveCutoffReason(term: Int, excess: Long): IntArray {
    val out = lazyMarker(OBJECTIVE_CUTOFF, 3)
    out[LAZY_PAYLOAD] = term
    putLong(out, LAZY_PAYLOAD + 1, excess)
    return out
}

// The native learned PB row and term that pinned a literal, plus the overshoot its clausal fallback may leave uncited.
internal fun PropagationState.nativePbReason(rowId: Int, termIndex: Int, excess: Long): IntArray {
    val out = lazyMarker(NATIVE_PB_ROW, 4)
    out[LAZY_PAYLOAD] = rowId
    out[LAZY_PAYLOAD + 1] = termIndex
    putLong(out, LAZY_PAYLOAD + 2, excess)
    return out
}

// The flat general-lane learned clause index and forced virtual variable for a lazy atom-pin reason.
internal fun PropagationState.flatClauseReason(learnedIndex: Int, forcedVar: Int): IntArray {
    val out = lazyMarker(FLAT_LEARNED_CLAUSE, 2)
    out[LAZY_PAYLOAD] = learnedIndex
    out[LAZY_PAYLOAD + 1] = forcedVar
    return out
}

internal fun isFlatClauseLazyReason(reason: IntArray?): Boolean =
    isLazyReason(reason) && requireNotNull(reason)[1] == FLAT_LEARNED_CLAUSE

internal fun flatClauseLazyIndex(reason: IntArray): Int = reason[LAZY_PAYLOAD]

internal fun flatClauseLazyForcedVar(reason: IntArray): Int = reason[LAZY_PAYLOAD + 1]

internal fun learnedRowIndexOfLazyMarker(reason: IntArray?, baseFactorCount: Int): Int {
    if (!isLazyReason(reason)) return -1
    val marker = requireNotNull(reason)
    var offset = 0
    while (offset + HEADER <= marker.size && marker[offset] == LAZY_MARKER) {
        val owner = marker[offset + 1]
        when {
            owner == FLAT_LEARNED_CLAUSE -> return marker[offset + LAZY_PAYLOAD]
            owner >= baseFactorCount -> return owner - baseFactorCount
            owner == EXTENDED -> {
                val count = marker[offset + HEADER]
                offset = offset + HEADER + 1 + count
            }
            else -> return -1
        }
    }
    return -1
}

internal fun stageRemapLearnedLazyMarker(reason: IntArray?, remap: IntArray, baseFactorCount: Int): Boolean {
    if (!isLazyReason(reason)) return false
    val marker = requireNotNull(reason)
    var offset = 0
    while (offset + HEADER <= marker.size && marker[offset] == LAZY_MARKER) {
        val owner = marker[offset + 1]
        when {
            owner == FLAT_LEARNED_CLAUSE -> {
                val oldIdx = marker[offset + LAZY_PAYLOAD]
                if (oldIdx >= 0 && oldIdx in remap.indices) {
                    val nextIdx = remap[oldIdx]
                    check(nextIdx >= 0) { "compaction dropped a flat learned clause referenced by a lazy reason" }
                    marker[offset + LAZY_PAYLOAD] = nextIdx.inv()
                    return true
                }
                return false
            }
            owner >= baseFactorCount -> {
                val oldIdx = owner - baseFactorCount
                if (oldIdx in remap.indices) {
                    val nextIdx = remap[oldIdx]
                    check(nextIdx >= 0) { "compaction dropped a learned row referenced by a lazy reason" }
                    val nextFid = baseFactorCount + nextIdx
                    check(nextFid <= Int.MAX_VALUE - REMAPPED_OWNER_BIAS)
                    marker[offset + 1] = -(nextFid + REMAPPED_OWNER_BIAS)
                    return true
                }
                return false
            }
            owner == EXTENDED -> {
                val count = marker[offset + HEADER]
                offset = offset + HEADER + 1 + count
            }
            else -> return false
        }
    }
    return false
}

internal fun finishRemapLearnedLazyMarker(reason: IntArray?) {
    if (!isLazyReason(reason)) return
    val marker = requireNotNull(reason)
    var offset = 0
    while (offset + HEADER <= marker.size && marker[offset] == LAZY_MARKER) {
        val owner = marker[offset + 1]
        when {
            owner == FLAT_LEARNED_CLAUSE -> {
                val encoded = marker[offset + LAZY_PAYLOAD]
                if (encoded < 0) {
                    marker[offset + LAZY_PAYLOAD] = encoded.inv()
                }
                return
            }
            owner <= -REMAPPED_OWNER_BIAS -> {
                marker[offset + 1] = -owner - REMAPPED_OWNER_BIAS
                return
            }
            owner == EXTENDED -> {
                val count = marker[offset + HEADER]
                offset = offset + HEADER + 1 + count
            }
            else -> return
        }
    }
}

internal fun isNativeObjectiveCutoffLazyReason(reason: IntArray?): Boolean =
    isLazyReason(reason) && requireNotNull(reason)[1] == OBJECTIVE_CUTOFF

// A bound the root domain implies needs no premise.
internal fun PropagationState.premiseLiterals(payload: IntArray, from: Int = 0): IntArray {
    val count = payload[from]
    val out = IntArrayList(count + (payload.size - from - 1 - count) / PREMISE_BOUND_SLOTS)
    for (i in 1..count) out.add(payload[from + i])
    var k = from + 1 + count
    while (k < payload.size) {
        val variable = payload[k] ushr 1
        val upper = payload[k] and 1 == 1
        val endpoint = longAt(payload, k + 1)
        k += PREMISE_BOUND_SLOTS
        val root = rootDomains[variable]
        if (if (upper) endpoint >= root.max else endpoint <= root.min) continue
        val domain = intDomains[variable]
        check(if (upper) domain.max <= endpoint else domain.min >= endpoint) { "a premise bound must hold when read" }
        out.add(Lit.make(if (upper) atomVarLe(variable, endpoint) else atomVarGe(variable, endpoint), false))
    }
    return out.toIntArray()
}

// A lazy `base` stays unbuilt, so a bound move that crossed holes or cites its prior bound builds no reason on
// the propagation path.
internal fun extendReason(base: IntArray?, extra: IntArray): IntArray? {
    if (extra.isEmpty()) return base
    if (base == null) return extra
    if (!isLazyReason(base)) return base + extra
    val out = IntArray(HEADER + 1 + extra.size + base.size)
    out[0] = LAZY_MARKER
    out[1] = EXTENDED
    out[HEADER] = extra.size
    extra.copyInto(out, HEADER + 1)
    base.copyInto(out, HEADER + 1 + extra.size)
    return out
}

internal fun PropagationState.isObjectiveCutoffLazyReason(reason: IntArray?): Boolean {
    if (!isLazyReason(reason)) return false
    val marker = requireNotNull(reason)
    var offset = 0
    while (offset + HEADER <= marker.size && marker[offset] == LAZY_MARKER) {
        val fid = marker[offset + 1]
        if (fid == OBJECTIVE_CUTOFF) return true
        if (objectiveCutoffIndex >= 0 && fid == baseFactorCount + objectiveCutoffIndex) return true
        if (fid != EXTENDED) return false
        val count = marker[offset + HEADER]
        offset = offset + HEADER + 1 + count
    }
    return false
}

// Built once per marker and memoized: the bounds it reads stay as they were while the deduction stands.
@InternalKlauseApi
fun PropagationState.reasonOf(reason: IntArray?): IntArray? {
    if (!isLazyReason(reason)) return reason
    val marker = requireNotNull(reason)
    if (declineCutoffReasons && isObjectiveCutoffLazyReason(marker)) {
        cutoffReasonDeclined = true
        return null
    }
    if (lazyReasonMemo.containsKey(marker)) {
        return lazyReasonMemo[marker]
    }
    val built = try {
        finiteWork.begin()
        buildLazyReason(marker)
    } catch (_: FinitePropagationInterrupted) {
        runCancelled = true
        return null
    }
    if (runCancelled || built == null) {
        return null
    }
    check(!isLazyReason(built)) { "a lazy reason must explain itself in literals" }
    lazyReasonMemo[marker] = built
    return built
}

private fun PropagationState.buildLazyReason(marker: IntArray): IntArray? {
    val fid = marker[1]
    return if (fid == EXTENDED) {
        val count = marker[HEADER]
        val extra = marker.copyOfRange(HEADER + 1, HEADER + 1 + count)
        val base = reasonOf(marker.copyOfRange(HEADER + 1 + count, marker.size)) ?: return null
        base + extra
    } else if (fid == PREMISES) {
        premiseLiterals(marker, LAZY_PAYLOAD)
    } else if (fid == OBJECTIVE_CUTOFF) {
        checkNotNull(nativeEngine?.objectiveCutoff).explain(
            marker[LAZY_PAYLOAD], longAt(marker, LAZY_PAYLOAD + 1), marker[2], marker[3],
        )
    } else if (fid == NATIVE_PB_ROW) {
        checkNotNull(nativeEngine?.pbRows).explain(
            marker[LAZY_PAYLOAD], marker[LAZY_PAYLOAD + 1], longAt(marker, LAZY_PAYLOAD + 2),
            marker[2], marker[3],
        )
    } else if (fid == FLAT_LEARNED_CLAUSE) {
        checkNotNull(generalLearnedClauses).explainAtomPin(marker[LAZY_PAYLOAD], marker[LAZY_PAYLOAD + 1])
    } else {
        // A lazily recorded deduction is never a decision, so a reason with no literals (every premise a root
        // fact) is an empty clause body, not the null that marks a decision.
        factorAt(fid).explain(this, fid, marker.copyOfRange(HEADER, marker.size), marker[2], marker[3]) ?: IntArray(0)
    }
}

// Only interior carves are journalled without a snapshot, so the bounds are exact and a hole is the hole it was
// unless `carvedAt` places it later.
internal fun PropagationState.domainAt(v: Int, atTrail: Int): IntDomain {
    val history = boundHistory
    val next = history.firstMoveAtOrAfter(v, atTrail)
    return if (next < 0) intDomains[v] else requireNotNull(undo.domain[history.movePosition(v, next)])
}

internal fun PropagationState.boundAt(v: Int, lower: Boolean, atTrail: Int): Long {
    val history = boundHistory
    val next = history.firstMoveAtOrAfter(v, atTrail)
    if (next >= 0) return history.priorBound(v, lower, next)
    return if (lower) intDomains[v].min else intDomains[v].max
}

internal fun PropagationState.inDomainAt(v: Int, k: Long, atTrail: Int, d: IntDomain = domainAt(v, atTrail)): Boolean =
    k in d || (k in d.min..d.max && carvedAt(v, k) > atTrail)

// A literal false at `atTrail` saying `k` was out of the domain then. Root holes need no premise.
@InternalKlauseApi
fun PropagationState.exclusionLiteral(
    v: Int,
    k: Long,
    atTrail: Int,
    d: IntDomain = domainAt(v, atTrail),
): Int {
    val root = rootDomains[v]
    return when {
        k !in root -> Lit.NONE
        k < d.min -> Lit.make(atomVarGe(v, d.min), false)
        k > d.max -> Lit.make(atomVarLe(v, d.max), false)
        carvedAt(v, k) >= 0 -> Lit.make(atomVarEq(v, k), true)
        else -> Lit.NONE
    }
}

// [exclusionLiteral] where the undo log may be off: no position can be looked up then, so any root value is cited.
internal fun PropagationState.absenceLiteral(
    v: Int,
    k: Long,
    atTrail: Int = undo.size,
    d: IntDomain = if (undoLogging) domainAt(v, atTrail) else intDomains[v],
): Int = when {
    undoLogging -> exclusionLiteral(v, k, atTrail, d)
    k in rootDomains[v] -> Lit.make(atomVarEq(v, k), true)
    else -> Lit.NONE
}

internal fun PropagationState.boolPinnedAt(v: Int, atTrail: Int): Boolean =
    boolValues[v] != null && (atTrail >= undo.size || booleanReasons.positionAt(v) < atTrail)

// `Lit.NONE` when the root domain guarantees `need`. A bound established below `atLevel` lifts to `need` freely,
// since only the learned clause cites it; one at `atLevel` lifts only when it is that level's decision, the one
// literal there with no reason to resolve.
internal fun PropagationState.boundLiteral(v: Int, lower: Boolean, need: Long, atTrail: Int, atLevel: Int): Int {
    val root = rootDomains[v]
    if (if (lower) need <= root.min else need >= root.max) return Lit.NONE
    val d = domainAt(v, atTrail)
    val bound = if (lower) d.min else d.max
    check(if (lower) need <= bound else need >= bound) { "a bound literal must hold when cited" }
    val cite = if (need != bound && liftableAt(v, lower, bound, atLevel)) need else bound
    return if (lower) Lit.make(atomVarGe(v, cite), false) else Lit.make(atomVarLe(v, cite), false)
}

// Only a level decided on `v` itself can make the move a decision, so only then is the move's reason built.
private fun PropagationState.liftableAt(v: Int, lower: Boolean, bound: Long, atLevel: Int): Boolean {
    val level = boundEstablishmentLevel(v, bound, lower) ?: return false
    if (level < atLevel) return true
    val decisions = levelToDecisionVar
    return level in 1..decisions.size && decisions[level - 1] == problem.numBoolVars + v &&
        boundEstablishment(v, bound, lower)?.reason == null
}
