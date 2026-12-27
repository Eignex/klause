package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.ExactBooleanSum
import com.eignex.klause.factor.bool.internals.pbFalseFormAntecedents
import com.eignex.klause.factor.bool.internals.pbPinAntecedents
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.NO_BLOCKER
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.boolPinnedAt
import com.eignex.klause.propagation.installLitWatch
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.moveBoolWatcher
import com.eignex.klause.propagation.removeBoolWatch
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus

internal class ExactPseudoBooleanPropagator(
    val constants: IntegralConstants,
    val literals: IntArray,
    val op: PbOp,
    val auxBoolVar: Int = -1,
) : Propagator {
    private val body = ExactBooleanSum(constants, literals)

    // Canonical positive-weight `Σ weights(k)·lits(k) ≥ degree` half-space(s) for non-reified rows, sorted by
    // descending weight so dynamic PB watches wake only when watched weight drops below `degree + wMax`.
    private val geHalf: CanonicalHalf? = if (auxBoolVar < 0 && op != PbOp.LE) buildHalf(negate = false) else null
    private val leHalf: CanonicalHalf? = if (auxBoolVar < 0 && op != PbOp.GE) buildHalf(negate = true) else null

    override val initialBoolWatchers: IntArray? = if (auxBoolVar >= 0) {
        null
    } else {
        val geW = geHalf?.initialWatches ?: emptyIntArray()
        val leW = leHalf?.initialWatches ?: emptyIntArray()
        when {
            geW.isEmpty() -> leW
            leW.isEmpty() -> geW
            else -> IntArray(geW.size + leW.size) { i -> if (i < geW.size) geW[i] else leW[i - geW.size] }
        }
    }

    private class CanonicalHalf(
        val lits: IntArray,
        val weights: Array<BigInt>,
        val degree: BigInt,
        val watchTarget: BigInt,
        val initWatchCount: Int,
        val tautological: Boolean,
        val rootInfeasible: Boolean,
    ) {
        val initialWatches: IntArray =
            if (tautological || rootInfeasible || initWatchCount == 0) {
                emptyIntArray()
            } else {
                IntArray(initWatchCount) { lits[it] }
            }
    }

    private fun buildHalf(negate: Boolean): CanonicalHalf {
        val rawVars = IntArrayList()
        val rawSigns = IntArrayList()
        val rawWeights = ArrayList<BigInt>()
        var degree = if (negate) -body.bound else body.bound
        var total = BIG_ZERO
        for (k in body.vars.indices) {
            val signed = if (negate) -body.coeffs[k] else body.coeffs[k]
            if (signed == BIG_ZERO) continue
            rawVars.add(body.vars[k])
            if (signed > BIG_ZERO) {
                rawSigns.add(1)
                rawWeights.add(signed)
                total += signed
            } else {
                val absW = -signed
                rawSigns.add(0)
                rawWeights.add(absW)
                degree += absW
                total += absW
            }
        }
        val m = rawVars.size
        if (degree <= BIG_ZERO) {
            return CanonicalHalf(emptyIntArray(), emptyArray(), degree, BIG_ZERO, 0, true, false)
        }
        if (total < degree || m == 0) {
            return CanonicalHalf(emptyIntArray(), emptyArray(), degree, BIG_ZERO, 0, false, true)
        }
        val order = argsortBy(m) { a, b -> rawWeights[b].compareTo(rawWeights[a]) }
        val sortedLits = IntArray(m) {
            val idx = order[it]
            Lit.make(rawVars[idx], rawSigns[idx] != 0)
        }
        val sortedWeights = Array(m) { rawWeights[order[it]] }
        val watchTarget = degree + sortedWeights[0]
        var initWatchCount = 0
        var sum = BIG_ZERO
        while (initWatchCount < m && sum < watchTarget) {
            sum += sortedWeights[initWatchCount]
            initWatchCount++
        }
        return CanonicalHalf(sortedLits, sortedWeights, degree, watchTarget, initWatchCount, false, false)
    }

    private class HalfWatchState(m: Int, var watchCount: Int) {
        val perm = IntArray(m) { it }
    }

    private class WatchedScratch(val ge: HalfWatchState?, val le: HalfWatchState?) {
        val sum = ExactIntSum()
        val candidates = IntArrayList()
    }

    private class ReifiedScratch {
        val lo = ExactIntSum()
        val hi = ExactIntSum()
        val withoutLo = ExactIntSum()
        val withoutHi = ExactIntSum()
        val trueLo = ExactIntSum()
        val trueHi = ExactIntSum()
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (auxBoolVar >= 0) return propagateReified(state, factorId)
        val scratch = (state.refPayload[factorId] as? WatchedScratch) ?: WatchedScratch(
            ge = geHalf?.takeIf { !it.tautological && !it.rootInfeasible }
                ?.let { HalfWatchState(it.lits.size, it.initWatchCount) },
            le = leHalf?.takeIf { !it.tautological && !it.rootInfeasible }
                ?.let { HalfWatchState(it.lits.size, it.initWatchCount) },
        ).also { state.refPayload[factorId] = it }
        val ge = geHalf
        if (ge != null && !propagateHalf(state, factorId, ge, scratch.ge, SIDE_GE, scratch)) return false
        val le = leHalf
        if (le != null && !propagateHalf(state, factorId, le, scratch.le, SIDE_LE, scratch)) return false
        return true
    }

    // Maintains the backtrack-invariant PB watch set: `perm[0 until watchCount]` matches the literals watched in
    // `state` and their weights always sum to at least `watchTarget` (or all terms when `total < watchTarget`).
    @Suppress("LongParameterList", "ReturnCount")
    private fun propagateHalf(
        state: PropagationState,
        factorId: Int,
        half: CanonicalHalf,
        ws: HalfWatchState?,
        side: Int,
        scratch: WatchedScratch,
    ): Boolean {
        if (half.tautological) return true
        if (half.rootInfeasible) return false
        val watchState = checkNotNull(ws)
        val perm = watchState.perm
        val lits = half.lits
        val weights = half.weights
        val m = lits.size
        val watchCount = watchState.watchCount
        val sum = scratch.sum.also { it.clear() }
        // Partition current watches into non-false `[0, liveCount)` and false `[liveCount, watchCount)`.
        var liveCount = 0
        for (i in 0 until watchCount) {
            val term = perm[i]
            if (!state.litFalse(lits[term])) {
                sum.add(weights[term])
                if (i != liveCount) {
                    perm[i] = perm[liveCount]
                    perm[liveCount] = term
                }
                liveCount++
            }
        }
        if (sum.compareTo(half.watchTarget) >= 0) {
            if (liveCount < watchCount) {
                removeTailWatches(state, factorId, lits, perm, liveCount, watchCount)
                watchState.watchCount = liveCount
            }
            return true
        }
        val candidates = scratch.candidates.also { it.clear() }
        for (pos in watchCount until m) {
            val term = perm[pos]
            if (!state.litFalse(lits[term])) {
                sum.add(weights[term])
                candidates.add(pos)
                if (sum.compareTo(half.watchTarget) >= 0) {
                    commitReplacementWatches(state, factorId, lits, watchState, liveCount, candidates)
                    return true
                }
            }
        }
        // Available weight across the entire half-space is now in `sum`, strictly below `watchTarget`.
        // Keep the existing watches so the watched-weight invariant holds across backtracks, and also subscribe
        // to every surviving outside candidate so a later falsification of any of them still wakes this row.
        if (candidates.size > 0) {
            var wc = watchCount
            for (r in 0 until candidates.size) {
                val candPos = candidates[r]
                val newTerm = perm[candPos]
                state.installLitWatch(lits[newTerm], factorId, NO_BLOCKER)
                perm[candPos] = perm[wc]
                perm[wc] = newTerm
                wc++
            }
            watchState.watchCount = wc
        }
        if (sum.compareTo(half.degree) < 0) return false
        sum.subtract(half.degree)
        for (k in 0 until m) {
            if (sum.compareTo(weights[k]) >= 0) break
            val lit = lits[k]
            val v = Lit.variable(lit)
            if (!state.boolAssignedAt(v)) {
                val reason = reasonForPin(state, half, side, k)
                if (!state.pinBool(v, Lit.isPositive(lit), reason)) return false
            }
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun commitReplacementWatches(
        state: PropagationState,
        factorId: Int,
        lits: IntArray,
        ws: HalfWatchState,
        liveCount: Int,
        candidates: IntArrayList,
    ) {
        val perm = ws.perm
        val oldWatchCount = ws.watchCount
        val numCand = candidates.size
        val numFalse = oldWatchCount - liveCount
        val reuse = minOf(numCand, numFalse)
        for (r in 0 until reuse) {
            val falseSlot = liveCount + r
            val candPos = candidates[r]
            val oldTerm = perm[falseSlot]
            val newTerm = perm[candPos]
            state.moveBoolWatcher(factorId, lits[oldTerm], lits[newTerm])
            perm[falseSlot] = newTerm
            perm[candPos] = oldTerm
        }
        if (numCand > numFalse) {
            var wc = oldWatchCount
            for (r in numFalse until numCand) {
                val candPos = candidates[r]
                val newTerm = perm[candPos]
                state.installLitWatch(lits[newTerm], factorId, NO_BLOCKER)
                perm[candPos] = perm[wc]
                perm[wc] = newTerm
                wc++
            }
            ws.watchCount = wc
        } else if (numFalse > numCand) {
            removeTailWatches(state, factorId, lits, perm, liveCount + numCand, oldWatchCount)
            ws.watchCount = liveCount + numCand
        }
    }

    @Suppress("LongParameterList")
    private fun removeTailWatches(
        state: PropagationState,
        factorId: Int,
        lits: IntArray,
        perm: IntArray,
        from: Int,
        to: Int,
    ) {
        val numBools = state.problem.numBoolVars
        for (j in from until to) {
            val lit = lits[perm[j]]
            if (Lit.variable(lit) < numBools) state.removeBoolWatch(factorId, lit)
        }
    }

    private fun reasonForPin(state: PropagationState, half: CanonicalHalf, side: Int, excludeIdx: Int): IntArray? =
        when {
            state.currentLevel == 0 -> null
            state.undoLogging -> state.lazyReason(intArrayOf(side, excludeIdx))
            else -> falsePremises(state, half, excludeIdx, atTrail = -1)
        }

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        val half = checkNotNull(if (payload[0] == SIDE_GE) geHalf else leHalf)
        return falsePremises(state, half, excludeIdx = payload[1], atTrail = atTrail)
    }

    private fun falsePremises(state: PropagationState, half: CanonicalHalf, excludeIdx: Int, atTrail: Int): IntArray {
        val reasons = state.booleanReasons
        val lits = half.lits
        val out = IntArrayList()
        for (i in lits.indices) {
            if (i == excludeIdx) continue
            val lit = lits[i]
            if (!state.litFalse(lit)) continue
            val v = Lit.variable(lit)
            if (reasons.levelAt(v) <= state.bindingTop || (atTrail >= 0 && !state.boolPinnedAt(v, atTrail))) continue
            out.add(lit)
        }
        return out.toIntArray()
    }

    private fun computeReifiedBounds(state: PropagationState, scratch: ReifiedScratch) {
        val lo = scratch.lo.also { it.clear() }
        val hi = scratch.hi.also { it.clear() }
        val lc = body.longCoeffs
        if (lc != null) {
            for (k in body.vars.indices) {
                val coefficient = lc[k]
                val v = body.vars[k]
                if (state.boolAssignedAt(v)) {
                    if (state.boolValueAt(v)) {
                        lo.add(coefficient)
                        hi.add(coefficient)
                    }
                } else if (coefficient < 0L) {
                    lo.add(coefficient)
                } else {
                    hi.add(coefficient)
                }
            }
        } else {
            for (k in body.vars.indices) {
                val coefficient = body.coeffs[k]
                val v = body.vars[k]
                if (state.boolAssignedAt(v)) {
                    if (state.boolValueAt(v)) {
                        lo.add(coefficient)
                        hi.add(coefficient)
                    }
                } else if (coefficient < BIG_ZERO) {
                    lo.add(coefficient)
                } else {
                    hi.add(coefficient)
                }
            }
        }
    }

    @Suppress("ReturnCount")
    private fun propagateReified(state: PropagationState, factorId: Int): Boolean {
        val scratch = (state.refPayload[factorId] as? ReifiedScratch)
            ?: ReifiedScratch().also { state.refPayload[factorId] = it }
        computeReifiedBounds(state, scratch)
        val lo = scratch.lo
        val hi = scratch.hi
        val lc = body.longCoeffs
        if (!state.boolAssignedAt(auxBoolVar)) {
            val positive = possible(lo, hi, true)
            val negative = possible(lo, hi, false)
            if (!positive || !negative) {
                val reason = pbPinAntecedents(state, literals, auxBoolVar, Lit.NONE)
                return state.pinBool(auxBoolVar, positive, reason)
            }
            return true
        }
        val wanted = state.boolValueAt(auxBoolVar)
        if (!possible(lo, hi, wanted)) return false
        val auxReason = Lit.make(auxBoolVar, !wanted)
        val withoutLo = scratch.withoutLo
        val withoutHi = scratch.withoutHi
        val trueLo = scratch.trueLo
        val trueHi = scratch.trueHi
        for (k in body.vars.indices) {
            val variable = body.vars[k]
            if (state.boolAssignedAt(variable)) continue
            withoutLo.copyFrom(lo)
            withoutHi.copyFrom(hi)
            if (lc != null) {
                val coefficient = lc[k]
                if (coefficient < 0L) withoutLo.subtract(coefficient) else withoutHi.subtract(coefficient)
                trueLo.copyFrom(withoutLo)
                trueHi.copyFrom(withoutHi)
                trueLo.add(coefficient)
                trueHi.add(coefficient)
            } else {
                val coefficient = body.coeffs[k]
                if (coefficient < BIG_ZERO) withoutLo.subtract(coefficient) else withoutHi.subtract(coefficient)
                trueLo.copyFrom(withoutLo)
                trueHi.copyFrom(withoutHi)
                trueLo.add(coefficient)
                trueHi.add(coefficient)
            }
            val falseOk = possible(withoutLo, withoutHi, wanted)
            val trueOk = possible(trueLo, trueHi, wanted)
            if (!falseOk && !trueOk) return false
            if (falseOk == trueOk) continue
            val reason = pbPinAntecedents(state, literals, variable, auxReason)
            if (!state.pinBool(variable, trueOk, reason)) return false
        }
        return true
    }

    private fun possible(lo: ExactIntSum, hi: ExactIntSum, truth: Boolean): Boolean {
        val loCmp = if (body.longCoeffs != null) lo.compareTo(body.longBound) else lo.compareTo(body.bound)
        val hiCmp = if (body.longCoeffs != null) hi.compareTo(body.longBound) else hi.compareTo(body.bound)
        return if (truth) {
            when (op) {
                PbOp.LE -> loCmp <= 0
                PbOp.GE -> hiCmp >= 0
                PbOp.EQ -> loCmp <= 0 && hiCmp >= 0
            }
        } else {
            when (op) {
                PbOp.LE -> hiCmp > 0
                PbOp.GE -> loCmp < 0
                PbOp.EQ -> loCmp != 0 || hiCmp != 0
            }
        }
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        if (auxBoolVar < 0) {
            val sum = ExactIntSum()
            geHalf?.takeIf { !it.tautological && halfViolated(state, it, sum) }?.let {
                return falsePremises(state, it, excludeIdx = -1, atTrail = -1)
            }
            leHalf?.takeIf { !it.tautological && halfViolated(state, it, sum) }?.let {
                return falsePremises(state, it, excludeIdx = -1, atTrail = -1)
            }
        }
        val auxReason = if (auxBoolVar < 0 || !state.boolAssignedAt(auxBoolVar)) {
            Lit.NONE
        } else {
            Lit.make(auxBoolVar, !state.boolValueAt(auxBoolVar))
        }
        return pbFalseFormAntecedents(state, literals, -1, auxReason)
    }

    private fun halfViolated(state: PropagationState, half: CanonicalHalf, sum: ExactIntSum): Boolean {
        if (half.rootInfeasible) return true
        sum.clear()
        for (i in half.lits.indices) {
            if (!state.litFalse(half.lits[i])) sum.add(half.weights[i])
        }
        return sum.compareTo(half.degree) < 0
    }

    private companion object {
        const val SIDE_GE = 0
        const val SIDE_LE = 1
    }
}
