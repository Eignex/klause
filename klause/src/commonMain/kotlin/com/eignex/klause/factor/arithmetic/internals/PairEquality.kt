package com.eignex.klause.factor.arithmetic.internals

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.LAZY_PAYLOAD
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.inDomainAt
import com.eignex.klause.propagation.lazyReasonSlots
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal const val PAIR_DISJOINT_PAYLOAD_SIZE: Int = 1
internal const val PAIR_HOLE_PAYLOAD_SIZE: Int = 4

internal fun explainPairHole(state: PropagationState, payload: IntArray): IntArray {
    val src = payload[0]
    val cause = payload[1]
    val srcVal = (payload[2].toLong() shl 32) or (payload[3].toLong() and 0xFFFFFFFFL)
    return if (srcVal in state.rootDomains[src]) {
        intArrayOf(cause, Lit.make(state.atomVarEq(src, srcVal), true))
    } else {
        intArrayOf(cause)
    }
}

private fun pairHoleLazyReason(
    state: PropagationState,
    factorId: Int,
    src: Int,
    cause: Int,
    srcVal: Long,
): IntArray {
    val out = state.lazyReasonSlots(PAIR_HOLE_PAYLOAD_SIZE, factorId)
    out[LAZY_PAYLOAD] = src
    out[LAZY_PAYLOAD + 1] = cause
    out[LAZY_PAYLOAD + 2] = (srcVal ushr 32).toInt()
    out[LAZY_PAYLOAD + 3] = srcVal.toInt()
    return out
}

// Advisory per-search state stored in `state.refPayloadStore[factorId]` for a 2-variable equality/offset:
// - `hasValue`/`value`: cached x-value witnessing `x ∈ D(x)` and its image `y ∈ D(y)` (re-validated on every wake).
// - `syncedDx`/`syncedDy`: immutable domain pair already synchronized under active `EQ`, skipping redundant self-wakes.
// - `scan*` / `mirror*`: resumable scan cursors retained when `checkFiniteWork` interrupts a long domain scan,
//   guarded by immutable `IntDomain` reference identity so any backtrack or narrowing invalidates them cleanly.
private class PairWitness(
    var hasValue: Boolean = false,
    var value: Long = 0L,
    var syncedDx: IntDomain? = null,
    var syncedDy: IntDomain? = null,
    var scanDx: IntDomain? = null,
    var scanDy: IntDomain? = null,
    var scanNextX: Long = 0L,
    var mirrorDir: Int = 0,
    var mirrorBySrcHoles: Boolean = false,
    var mirrorSrc: IntDomain? = null,
    var mirrorDst: IntDomain? = null,
    var mirrorNext: Long = 0L,
)

// Two-variable linear equality reduced from equal-magnitude coefficients `c·x ± c·y == bound`:
// `x - y == offset` (`sameSign = false`) or `x + y == offset` (`sameSign = true`).
internal class PairEquality(
    val x: Int,
    val y: Int,
    val sameSign: Boolean,
    val offset: Long,
) {
    // Only invoked inside the verified overlap `[loX, hiX]` / `[loY, hiY]`, where arithmetic cannot overflow.
    private fun yOf(xv: Long): Long = if (sameSign) offset - xv else xv - offset

    private fun xOf(yv: Long): Long = if (sameSign) offset - yv else yv + offset

    private inline fun <R> withOverlap(
        dx: IntDomain,
        dy: IntDomain,
        onEmpty: (xBelowY: Boolean) -> R,
        onOverlap: (loX: Long, hiX: Long, yLoReaches: Boolean, yHiReaches: Boolean) -> R,
    ): R {
        val yLo: Long
        val yLoValid: Boolean
        if (sameSign) {
            val v = subExactOrNull(offset, dy.max)
            if (v == null) {
                if (dy.max < 0L) return onEmpty(true)
                yLo = Long.MIN_VALUE
                yLoValid = false
            } else {
                if (v > dx.max) return onEmpty(true)
                yLo = v
                yLoValid = true
            }
        } else {
            val v = addExactOrNull(dy.min, offset)
            if (v == null) {
                if (offset > 0L) return onEmpty(true)
                yLo = Long.MIN_VALUE
                yLoValid = false
            } else {
                if (v > dx.max) return onEmpty(true)
                yLo = v
                yLoValid = true
            }
        }

        val yHi: Long
        val yHiValid: Boolean
        if (sameSign) {
            val v = subExactOrNull(offset, dy.min)
            if (v == null) {
                if (dy.min > 0L) return onEmpty(false)
                yHi = Long.MAX_VALUE
                yHiValid = false
            } else {
                if (v < dx.min) return onEmpty(false)
                yHi = v
                yHiValid = true
            }
        } else {
            val v = addExactOrNull(dy.max, offset)
            if (v == null) {
                if (offset < 0L) return onEmpty(false)
                yHi = Long.MAX_VALUE
                yHiValid = false
            } else {
                if (v < dx.min) return onEmpty(false)
                yHi = v
                yHiValid = true
            }
        }

        val loX = if (yLoValid && yLo > dx.min) yLo else dx.min
        val hiX = if (yHiValid && yHi < dx.max) yHi else dx.max
        return onOverlap(loX, hiX, yLoValid && yLo >= dx.min, yHiValid && yHi <= dx.max)
    }

    private fun witnessOf(state: PropagationState, factorId: Int): PairWitness? {
        if (factorId < 0 || factorId >= state.baseFactorCount) return null
        val store = state.refPayloadStore
        return if (factorId < store.size) store[factorId] as? PairWitness else null
    }

    private fun getOrCreateWitness(state: PropagationState, factorId: Int, existing: PairWitness?): PairWitness? {
        if (existing != null) return existing
        if (factorId < 0 || factorId >= state.baseFactorCount) return null
        val store = state.refPayloadStore
        if (factorId >= store.size) return null
        return PairWitness().also { store[factorId] = it }
    }

    private fun boundsMatch(dx: IntDomain, dy: IntDomain): Boolean = withOverlap(
        dx,
        dy,
        onEmpty = { false },
        onOverlap = { loX, hiX, _, _ ->
            loX == dx.min && hiX == dx.max &&
                if (sameSign) offset - hiX == dy.min && offset - loX == dy.max
                else loX - offset == dy.min && hiX - offset == dy.max
        },
    )

    // O(1) allocation-free check for unassigned guards: true when both domains are contiguous with overlapping
    // bounds or the cached witness still holds. False falls back to the full check.
    fun hasWitnessFast(state: PropagationState, factorId: Int, dx: IntDomain, dy: IntDomain): Boolean = withOverlap(
        dx,
        dy,
        onEmpty = { false },
        onOverlap = { loX, hiX, _, _ ->
            if (dx.holeCount == 0L && dy.holeCount == 0L) return@withOverlap true
            val cached = witnessOf(state, factorId)
            cached != null && cached.hasValue && cached.value in loX..hiX &&
                cached.value in dx && yOf(cached.value) in dy
        },
    )

    // O(1) check for active EQ: true when bounds and holes are already synchronized between `x` and `y`.
    fun isSynced(state: PropagationState, factorId: Int): Boolean {
        val dx = state.intDomains[x]
        val dy = state.intDomains[y]
        if (dx.holeCount == 0L && dy.holeCount == 0L) return boundsMatch(dx, dy)
        val cached = witnessOf(state, factorId)
        return cached != null && cached.syncedDx === dx && cached.syncedDy === dy
    }

    // Returns false iff `D(x)` and `D(y)` are proven disjoint under the relation. Non-pruning wakes are O(1) when
    // both domains are contiguous or the cached witness in `state.refPayloadStore[factorId]` survives; longer scans
    // are funded from the solve's work budget and resume from their saved cursor if paused.
    fun hasWitness(state: PropagationState, factorId: Int): Boolean {
        val dx = state.intDomains[x]
        val dy = state.intDomains[y]
        return withOverlap(
            dx,
            dy,
            onEmpty = { false },
            onOverlap = { loX, hiX, _, _ ->
                if (dx.holeCount == 0L && dy.holeCount == 0L) return@withOverlap true
                val cached = witnessOf(state, factorId)
                if (cached != null && cached.hasValue) {
                    val w = cached.value
                    if (w in loX..hiX && w in dx && yOf(w) in dy) return@withOverlap true
                }
                val loY = if (sameSign) offset - hiX else loX - offset
                val hiY = if (sameSign) offset - loX else hiX - offset
                if (dx.holeCount == 0L) {
                    val wy = dy.ceilingOrNull(loY)
                    if (wy != null && wy <= hiY) {
                        saveWitness(state, factorId, cached, xOf(wy))
                        return@withOverlap true
                    }
                    return@withOverlap false
                }
                if (dy.holeCount == 0L) {
                    val wx = dx.ceilingOrNull(loX)
                    if (wx != null && wx <= hiX) {
                        saveWitness(state, factorId, cached, wx)
                        return@withOverlap true
                    }
                    return@withOverlap false
                }
                findWitnessLeapfrog(state, factorId, cached, dx, dy, loX, hiX, loY, hiY)
            },
        )
    }

    private fun saveWitness(state: PropagationState, factorId: Int, cached: PairWitness?, value: Long) {
        val slot = getOrCreateWitness(state, factorId, cached) ?: return
        slot.hasValue = true
        slot.value = value
        slot.scanDx = null
        slot.scanDy = null
    }

    private fun clearScanCursor(cached: PairWitness?) {
        if (cached != null) {
            cached.scanDx = null
            cached.scanDy = null
        }
    }

    @Suppress("LongParameterList")
    private fun findWitnessLeapfrog(
        state: PropagationState,
        factorId: Int,
        cached: PairWitness?,
        dx: IntDomain,
        dy: IntDomain,
        loX: Long,
        hiX: Long,
        loY: Long,
        hiY: Long,
    ): Boolean {
        var cx = if (cached != null && cached.scanDx === dx && cached.scanDy === dy && cached.scanNextX > loX) {
            cached.scanNextX
        } else {
            loX
        }
        try {
            while (cx <= hiX) {
                state.checkFiniteWork()
                val xNext = dx.ceilingOrNull(cx) ?: break
                if (xNext > hiX) break
                val yTarget = yOf(xNext)
                if (yTarget in dy) {
                    saveWitness(state, factorId, cached, xNext)
                    return true
                }
                cx = if (sameSign) {
                    val yPrev = dy.floorOrNull(yTarget) ?: break
                    if (yPrev < loY) break
                    xOf(yPrev)
                } else {
                    val yNext = dy.ceilingOrNull(yTarget) ?: break
                    if (yNext > hiY) break
                    xOf(yNext)
                }
            }
        } catch (stop: FinitePropagationInterrupted) {
            getOrCreateWitness(state, factorId, cached)?.let {
                it.scanDx = dx
                it.scanDy = dy
                it.scanNextX = cx
            }
            throw stop
        }
        clearScanCursor(cached)
        return false
    }

    // Mirrors interior holes bidirectionally under an active equality (`cause` false), recording lazy 2-literal
    // `[cause, src == v]` explanations so equality atoms materialize only when conflict analysis reads them.
    fun mirrorHoles(state: PropagationState, factorId: Int, cause: Int): Boolean {
        val dx = state.intDomains[x]
        val dy = state.intDomains[y]
        if (dx.holeCount == 0L && dy.holeCount == 0L) return true
        val cached = witnessOf(state, factorId)
        val resumeDir2 = cached != null && cached.mirrorDir == 2 && cached.mirrorSrc === dy && cached.mirrorDst === dx
        val yHadHoles = dy.holeCount > 0L
        val rootFact = state.currentLevel == 0
        if (!resumeDir2 && dx.holeCount > 0L &&
            !mirrorOneWay(state, factorId, x, y, xToY = true, cause, rootFact)
        ) {
            return false
        }
        if ((resumeDir2 || yHadHoles) && state.intDomains[y].holeCount > 0L &&
            !mirrorOneWay(state, factorId, y, x, xToY = false, cause, rootFact)
        ) {
            return false
        }
        val finalDx = state.intDomains[x]
        val finalDy = state.intDomains[y]
        if (boundsMatch(finalDx, finalDy)) {
            getOrCreateWitness(state, factorId, witnessOf(state, factorId))?.let {
                it.syncedDx = finalDx
                it.syncedDy = finalDy
            }
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun saveMirrorCursor(
        state: PropagationState,
        factorId: Int,
        dir: Int,
        bySrcHoles: Boolean,
        srcDom: IntDomain,
        dstDom: IntDomain,
        next: Long,
    ) {
        getOrCreateWitness(state, factorId, witnessOf(state, factorId))?.let {
            it.mirrorDir = dir
            it.mirrorBySrcHoles = bySrcHoles
            it.mirrorSrc = srcDom
            it.mirrorDst = dstDom
            it.mirrorNext = next
        }
    }

    private fun clearMirrorCursor(state: PropagationState, factorId: Int) {
        witnessOf(state, factorId)?.let {
            it.mirrorDir = 0
            it.mirrorSrc = null
            it.mirrorDst = null
        }
    }

    @Suppress("LongParameterList")
    private fun mirrorOneWay(
        state: PropagationState,
        factorId: Int,
        src: Int,
        dst: Int,
        xToY: Boolean,
        cause: Int,
        rootFact: Boolean,
    ): Boolean {
        val dx = state.intDomains[x]
        val dy = state.intDomains[y]
        return withOverlap(
            dx,
            dy,
            onEmpty = { false },
            onOverlap = { loX, hiX, _, _ ->
                val loY = if (sameSign) offset - hiX else loX - offset
                val hiY = if (sameSign) offset - loX else hiX - offset
                val dSrc = if (xToY) dx else dy
                val dDst = if (xToY) dy else dx
                val loSrc = if (xToY) loX else loY
                val hiSrc = if (xToY) hiX else hiY
                val loDst = if (xToY) loY else loX
                val hiDst = if (xToY) hiY else hiX
                val dir = if (xToY) 1 else 2
                val cached = witnessOf(state, factorId)
                val resuming = cached != null && cached.mirrorDir == dir &&
                    cached.mirrorSrc === dSrc && cached.mirrorDst === dDst
                val srcRoot = state.rootDomains[src]
                val lazy = state.undoLogging && factorId >= 0
                fun excludeMapped(srcVal: Long, dstVal: Long): Boolean {
                    val reason = when {
                        rootFact -> null
                        srcVal !in srcRoot -> intArrayOf(cause)
                        lazy -> pairHoleLazyReason(state, factorId, src, cause, srcVal)
                        else -> intArrayOf(cause, Lit.make(state.atomVarEq(src, srcVal), true))
                    }
                    return state.excludeIntValue(dst, dstVal, reason)
                }
                val bySrcHoles = if (resuming) cached.mirrorBySrcHoles else dSrc.holeCount <= dDst.valueCount
                if (bySrcHoles) {
                    val startSrc = if (resuming && cached.mirrorNext > loSrc) cached.mirrorNext else loSrc
                    if (startSrc <= hiSrc) {
                        var nextSrc = startSrc
                        var ok = true
                        try {
                            dSrc.forEachHoleInRange(startSrc, hiSrc) { srcVal ->
                                if (!ok) return@forEachHoleInRange
                                nextSrc = srcVal
                                state.checkFiniteWork()
                                val dstVal = if (xToY) yOf(srcVal) else xOf(srcVal)
                                if (dstVal in state.intDomains[dst] && !excludeMapped(srcVal, dstVal)) ok = false
                            }
                        } catch (stop: FinitePropagationInterrupted) {
                            saveMirrorCursor(state, factorId, dir, true, dSrc, state.intDomains[dst], nextSrc)
                            throw stop
                        }
                        clearMirrorCursor(state, factorId)
                        ok
                    } else {
                        clearMirrorCursor(state, factorId)
                        true
                    }
                } else {
                    var cy = if (resuming && cached.mirrorNext > loDst) cached.mirrorNext else loDst
                    try {
                        while (cy <= hiDst) {
                            state.checkFiniteWork()
                            val dstVal = dDst.ceilingOrNull(cy) ?: break
                            if (dstVal > hiDst) break
                            val srcVal = if (xToY) xOf(dstVal) else yOf(dstVal)
                            if (srcVal !in dSrc && dstVal in state.intDomains[dst] && !excludeMapped(srcVal, dstVal)) {
                                clearMirrorCursor(state, factorId)
                                return@withOverlap false
                            }
                            if (dstVal == Long.MAX_VALUE) break
                            cy = dstVal + 1L
                        }
                    } catch (stop: FinitePropagationInterrupted) {
                        saveMirrorCursor(state, factorId, dir, false, dSrc, state.intDomains[dst], cy)
                        throw stop
                    }
                    clearMirrorCursor(state, factorId)
                    true
                }
            },
        )
    }

    // Minimal clause proving `D(x)` and `D(y)` share no compatible pair: `extraLit` (when present), the two bounds
    // framing the overlap `[loX, hiX]`, and one hole atom per root-compatible value inside `[loX, hiX]`.
    fun disjointReason(state: PropagationState, extraLit: Int?): IntArray? =
        disjointReasonAt(state, atTrail = -1, extraLit = extraLit)

    fun disjointReasonAt(state: PropagationState, atTrail: Int, extraLit: Int? = null): IntArray? {
        val historical = atTrail >= 0 && state.undoLogging
        val dx = if (historical) state.domainAt(x, atTrail) else state.intDomains[x]
        val dy = if (historical) state.domainAt(y, atTrail) else state.intDomains[y]
        val rootX = state.rootDomains[x]
        val rootY = state.rootDomains[y]
        val out = IntArrayList()
        val seen = IntHashSet()
        fun addLit(lit: Int) {
            if (lit != Lit.NONE && seen.add(lit)) out.add(lit)
        }
        if (extraLit != null) addLit(extraLit)
        fun citeXMin() {
            if (dx.min > rootX.min) addLit(Lit.make(state.atomVarGe(x, dx.min), false))
        }
        fun citeXMax() {
            if (dx.max < rootX.max) addLit(Lit.make(state.atomVarLe(x, dx.max), false))
        }
        fun citeYLoInX() {
            if (sameSign) {
                if (dy.max < rootY.max) addLit(Lit.make(state.atomVarLe(y, dy.max), false))
            } else {
                if (dy.min > rootY.min) addLit(Lit.make(state.atomVarGe(y, dy.min), false))
            }
        }
        fun citeYHiInX() {
            if (sameSign) {
                if (dy.min > rootY.min) addLit(Lit.make(state.atomVarGe(y, dy.min), false))
            } else {
                if (dy.max < rootY.max) addLit(Lit.make(state.atomVarLe(y, dy.max), false))
            }
        }
        val yLoAtRoot = if (sameSign) dy.max >= rootY.max else dy.min <= rootY.min
        val yHiAtRoot = if (sameSign) dy.min <= rootY.min else dy.max >= rootY.max

        withOverlap(
            dx,
            dy,
            onEmpty = { xBelowY ->
                if (xBelowY) {
                    citeXMax()
                    citeYLoInX()
                } else {
                    citeXMin()
                    citeYHiInX()
                }
            },
            onOverlap = { loX, hiX, yLoReaches, yHiReaches ->
                if (loX == dx.min) {
                    if (dx.min > rootX.min && (!yLoReaches || !yLoAtRoot)) citeXMin()
                } else {
                    citeYLoInX()
                }
                if (hiX == dx.max) {
                    if (dx.max < rootX.max && (!yHiReaches || !yHiAtRoot)) citeXMax()
                } else {
                    citeYHiInX()
                }
                val loY = if (sameSign) offset - hiX else loX - offset
                val hiY = if (sameSign) offset - loX else hiX - offset
                citeOverlapHoles(
                    state, historical, atTrail, dx, dy, rootX, rootY, loX, hiX, loY, hiY, ::addLit,
                )
            },
        )
        return if (out.isEmpty()) null else out.toIntArray()
    }

    @Suppress("LongParameterList")
    private fun citeOverlapHoles(
        state: PropagationState,
        historical: Boolean,
        atTrail: Int,
        dx: IntDomain,
        dy: IntDomain,
        rootX: IntDomain,
        rootY: IntDomain,
        loX: Long,
        hiX: Long,
        loY: Long,
        hiY: Long,
        addLit: (Int) -> Unit,
    ) {
        fun inX(v: Long): Boolean = if (historical) state.inDomainAt(x, v, atTrail, dx) else v in dx
        fun inY(v: Long): Boolean = if (historical) state.inDomainAt(y, v, atTrail, dy) else v in dy
        if (dx !== rootX && dx.holeCount > 0L) {
            val xMembers = rootX.spanOrNull(dx.holeCount)
            if (xMembers != null) {
                xMembers.forEachValue { vx ->
                    state.checkFiniteWork()
                    if (vx in loX..hiX && !inX(vx) && yOf(vx) in rootY) {
                        addLit(Lit.make(state.atomVarEq(x, vx), true))
                    }
                }
            } else {
                dx.forEachHoleInRange(loX, hiX) { vx ->
                    state.checkFiniteWork()
                    if (!inX(vx) && vx in rootX && yOf(vx) in rootY) {
                        addLit(Lit.make(state.atomVarEq(x, vx), true))
                    }
                }
            }
        }
        if (dy !== rootY && dy.holeCount > 0L) {
            val yMembers = rootY.spanOrNull(dy.holeCount)
            if (yMembers != null) {
                yMembers.forEachValue { vy ->
                    state.checkFiniteWork()
                    if (vy in loY..hiY && !inY(vy)) {
                        val vx = xOf(vy)
                        if (inX(vx) && vx in rootX) {
                            addLit(Lit.make(state.atomVarEq(y, vy), true))
                        }
                    }
                }
            } else {
                dy.forEachHoleInRange(loY, hiY) { vy ->
                    state.checkFiniteWork()
                    if (!inY(vy) && vy in rootY) {
                        val vx = xOf(vy)
                        if (inX(vx) && vx in rootX) {
                            addLit(Lit.make(state.atomVarEq(y, vy), true))
                        }
                    }
                }
            }
        }
    }

    companion object {
        // Classifies a 2-variable equality/reified-disequality row: returns a [PairEquality] when it reduces to
        // `x ± y == offset` with a Long offset, `IMPOSSIBLE` when equal-magnitude coefficients cannot divide the
        // bound, or `null` otherwise.
        @Suppress("LongParameterList")
        fun classify(
            vars: IntArray,
            op: LinearOp,
            equivalent: Boolean,
            compactCoeffs: LongArray?,
            compactBound: Long,
            wideCoeffs: Array<BigInt>?,
            wideBound: BigInt?,
        ): Any? {
            if (vars.size != 2 || (op != LinearOp.EQ && !(equivalent && op == LinearOp.NE))) return null
            if (compactCoeffs != null) {
                val c0 = compactCoeffs[0]
                val c1 = compactCoeffs[1]
                if (c0 == 0L) return null
                val sameSign = c0 == c1
                val oppositeSign = c0 != Long.MIN_VALUE && c0 == -c1
                if (!sameSign && !oppositeSign) return null
                if (c0 != -1L && compactBound % c0 != 0L) return IMPOSSIBLE
                if (c0 == -1L && compactBound == Long.MIN_VALUE) return null
                return PairEquality(vars[0], vars[1], sameSign, compactBound / c0)
            }
            val wide = checkNotNull(wideCoeffs)
            val c0 = wide[0]
            val c1 = wide[1]
            if (c0 == BIG_ZERO) return null
            val sameSign = c0 == c1
            val oppositeSign = c0 == -c1
            if (!sameSign && !oppositeSign) return null
            val bound = checkNotNull(wideBound)
            val quotient = bound / c0
            if (quotient * c0 != bound) return IMPOSSIBLE
            if (!quotient.fitsLong()) return null
            return PairEquality(vars[0], vars[1], sameSign, quotient.toLongExact())
        }

        val IMPOSSIBLE: Any = Any()
    }
}
