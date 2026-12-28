package com.eignex.klause.theory.smt

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

/**
 * Incremental linearization component for exact binary products `p = x * y` over integer and real
 * coordinates in [SmtTermSession] (Cimatti et al., 2018).
 *
 * Every registered product stays relaxed to its linear abstraction until a leaf candidate model
 * satisfies EUF, linear arithmetic, arrays, datatypes, and bitvectors. At the leaf, exact `BigInt`
 * / `BigFraction` checks accept the model immediately when every active product holds, or emit
 * globally valid linear lemmas (zero/sign/unit/monotonicity, product congruence, fixed-factor
 * linearization, square secants/tangents, and four-quadrant bilinear tangent planes) that cut off
 * the spurious point.
 */
internal class IncrementalNonlinearComponent(
    private val lira: IncrementalLiraComponent,
    private val onBoolAllocated: (Int) -> Unit,
) : SearchComponent,
    SearchBrancher,
    SearchBranchProposal {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    private val products = ArrayList<ProductEntry>()
    private val productByKey = HashMap<ProductKey, ProductEntry>()
    private val boundLits = HashMap<BoundLitKey, Int>()
    private val planeLits = HashMap<PlaneLitKey, Int>()
    private val relationLits = HashMap<RelationLitKey, Int>()
    private val pendingClauses = ArrayDeque<IntArray>()
    private var pendingSplit: List<SearchDecision.Bool>? = null
    private var context: SearchContext? = null
    private var queryRefinements = 0
    private var refinementLimit = Int.MAX_VALUE

    var stalled: Boolean = false
        private set

    val hasProducts: Boolean get() = products.isNotEmpty()

    fun hasPendingClauses(): Boolean = pendingClauses.isNotEmpty()

    fun beginQuery(maxRefinements: Int = Int.MAX_VALUE) {
        queryRefinements = 0
        refinementLimit = maxRefinements
        stalled = false
    }

    fun endQuery() {
        refinementLimit = Int.MAX_VALUE
    }

    fun registerProduct(varA: Int, varB: Int, isReal: Boolean): Int {
        val a = minOf(varA, varB)
        val b = maxOf(varA, varB)
        val key = ProductKey(a, b, isReal)
        productByKey[key]?.let { return it.resultVar }
        val resultVar = if (isReal) lira.addRealVariable() else lira.addIntVariable()
        if (a == b) {
            lira.addRow(listOf(termOf(resultVar, isReal, BigFraction.ONE)), LinearOp.GE, BigFraction.ZERO)
            if (!isReal) {
                lira.addRow(
                    listOf(
                        termOf(resultVar, false, BigFraction.ONE),
                        termOf(a, false, BigFraction.MINUS_ONE),
                    ),
                    LinearOp.GE,
                    BigFraction.ZERO,
                )
                lira.addRow(
                    listOf(
                        termOf(resultVar, false, BigFraction.ONE),
                        termOf(a, false, BigFraction.ONE),
                    ),
                    LinearOp.GE,
                    BigFraction.ZERO,
                )
            }
        }
        val entry = ProductEntry(
            index = products.size,
            resultVar = resultVar,
            varA = a,
            varB = b,
            isReal = isReal,
        )
        products.add(entry)
        productByKey[key] = entry
        context?.requestPropagation()
        return resultVar
    }

    fun flushPendingClauses(ctx: SearchContext): ComponentResult {
        while (pendingClauses.isNotEmpty()) {
            val clause = pendingClauses.first()
            when (val res = ctx.addLemma(SearchExplanation(clause))) {
                ComponentResult.Consistent -> pendingClauses.removeFirst()
                is ComponentResult.Conflict -> {
                    pendingClauses.removeFirst()
                    return res
                }
                ComponentResult.Indeterminate -> return ComponentResult.Indeterminate
            }
        }
        return ComponentResult.Consistent
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        return flushPendingClauses(context)
    }

    override fun retract(decisionLevel: Int) {
        pendingSplit = null
    }

    override fun onRestart(context: SearchContext) {
        pendingSplit = null
        for (i in products.indices) {
            products[i].lastViolationX = null
            products[i].lastViolationY = null
        }
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (pendingClauses.isEmpty()) return ComponentResult.Consistent
        if (context.cancelled()) return ComponentResult.Indeterminate
        return flushPendingClauses(context)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        val split = pendingSplit ?: return null
        pendingSplit = null
        return split.takeIf { context.boolValue(it[0].literal ushr 1) == null }
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (products.isEmpty() && pendingClauses.isEmpty()) return ComponentCheck.Feasible
        if (context.cancelled()) return ComponentCheck.Indeterminate
        when (val flushed = flushPendingClauses(context)) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> return ComponentCheck.Infeasible(flushed.explanation)
            ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
        }
        if (products.isEmpty()) return ComponentCheck.Feasible

        val active = ArrayList<EvaluatedProduct>(products.size)
        val violated = ArrayList<EvaluatedProduct>()
        for (i in products.indices) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val entry = products[i]
            val evaluated = evaluateProduct(entry) ?: return ComponentCheck.Indeterminate
            active.add(evaluated)
            if (evaluated.vp != evaluated.expected) violated.add(evaluated)
        }
        if (violated.isEmpty()) return ComponentCheck.Feasible
        if (queryRefinements >= refinementLimit) {
            stalled = true
            return ComponentCheck.Indeterminate
        }
        if (!context.consumeCheck()) return ComponentCheck.Indeterminate
        queryRefinements++

        val phaseA = emitBasicLemmas(context, active, violated)
        if (phaseA != null) return phaseA

        val target = selectViolation(violated)
        return emitRefinementLemma(context, target)
    }

    private fun evaluateProduct(entry: ProductEntry): EvaluatedProduct? {
        val vx: BigFraction
        val vy: BigFraction
        val vp: BigFraction
        if (entry.isReal) {
            vx = lira.currentRealValue(entry.varA) ?: return null
            vy = if (entry.isSquare) vx else lira.currentRealValue(entry.varB) ?: return null
            vp = lira.currentRealValue(entry.resultVar) ?: return null
        } else {
            val ix = lira.currentIntValue(entry.varA) ?: return null
            val iy = if (entry.isSquare) ix else lira.currentIntValue(entry.varB) ?: return null
            val ip = lira.currentIntValue(entry.resultVar) ?: return null
            vx = BigFraction.of(ix, BIG_ONE)
            vy = BigFraction.of(iy, BIG_ONE)
            vp = BigFraction.of(ip, BIG_ONE)
        }
        return EvaluatedProduct(entry, vx, vy, vp, vx * vy)
    }

    private fun emitBasicLemmas(
        context: SearchContext,
        active: List<EvaluatedProduct>,
        violated: List<EvaluatedProduct>,
    ): ComponentCheck? {
        var refined = false
        for (i in violated.indices) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val item = violated[i]
            val entry = item.entry
            if (entry.isSquare && item.vp < item.expected) {
                if (!emitSquareLowerTangent(context, item)) return ComponentCheck.Indeterminate
                refined = true
                continue
            }
            when (emitZeroAndSignLemmas(context, item)) {
                EmitStatus.EMITTED -> refined = true
                EmitStatus.NONE -> Unit
                EmitStatus.STOPPED -> return ComponentCheck.Indeterminate
            }
            when (emitUnitAndMagnitudeLemmas(context, item)) {
                EmitStatus.EMITTED -> refined = true
                EmitStatus.NONE -> Unit
                EmitStatus.STOPPED -> return ComponentCheck.Indeterminate
            }
        }
        if (!refined && active.size >= 2) {
            when (emitCongruenceLemmas(context, active)) {
                EmitStatus.EMITTED -> refined = true
                EmitStatus.NONE -> Unit
                EmitStatus.STOPPED -> return ComponentCheck.Indeterminate
            }
        }
        if (!refined) return null
        return finishRefinement(context)
    }

    private fun emitSquareLowerTangent(context: SearchContext, item: EvaluatedProduct): Boolean {
        val entry = item.entry
        val vx = item.vx
        val slope = (vx + vx).negated()
        val rhs = (vx * vx).negated()
        val terms = ArrayList<SourceBoundTerm>(2)
        terms.add(termOf(entry.resultVar, entry.isReal, BigFraction.ONE))
        if (slope != BigFraction.ZERO) {
            terms.add(termOf(entry.varA, entry.isReal, slope))
        }
        if (!lira.addRow(terms, LinearOp.GE, rhs, strict = false)) return false
        if (entry.isReal &&
            maxOf(vx.num.magnitudeBitLength(), vx.den.magnitudeBitLength()) >
            SmtTuning.MAX_UNCONDITIONAL_REAL_SQUARE_BIT_LENGTH
        ) {
            val splitLit = leLit(context, entry.varA, true, vx) ?: return false
            proposeSplitIfUnassigned(context, splitLit)
        }
        return true
    }

    private fun emitZeroAndSignLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val zeroStatus = emitZeroLemmas(context, item)
        if (zeroStatus != EmitStatus.NONE) return zeroStatus
        return emitSignLemmas(context, item)
    }

    private fun emitZeroLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val entry = item.entry
        val zero = BigFraction.ZERO
        var emitted = false
        if (item.vx == zero && item.vp != zero && !entry.zeroLemmaAEmitted) {
            val xEq0 = varEqConstLit(context, entry.varA, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val pEq0 = varEqConstLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xEq0 xor 1, pEq0))
            entry.zeroLemmaAEmitted = true
            emitted = true
        }
        if (!entry.isSquare && item.vy == zero && item.vp != zero && !entry.zeroLemmaBEmitted) {
            val yEq0 = varEqConstLit(context, entry.varB, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val pEq0 = varEqConstLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(yEq0 xor 1, pEq0))
            entry.zeroLemmaBEmitted = true
            emitted = true
        }
        if (item.vp == zero && item.vx != zero && item.vy != zero && !entry.zeroProductLemmaEmitted) {
            val pEq0 = varEqConstLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val xEq0 = varEqConstLit(context, entry.varA, entry.isReal, zero) ?: return EmitStatus.STOPPED
            if (entry.isSquare) {
                enqueueClause(intArrayOf(pEq0 xor 1, xEq0))
            } else {
                val yEq0 = varEqConstLit(context, entry.varB, entry.isReal, zero) ?: return EmitStatus.STOPPED
                enqueueClause(intArrayOf(pEq0 xor 1, xEq0, yEq0))
            }
            entry.zeroProductLemmaEmitted = true
            emitted = true
        }
        return if (emitted) EmitStatus.EMITTED else EmitStatus.NONE
    }

    private fun emitSignLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val entry = item.entry
        val zero = BigFraction.ZERO
        if (item.vx > zero && item.vy > zero && item.vp <= zero && !entry.signPP) {
            val xLe0 = leLit(context, entry.varA, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val pGt0 = gtLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            if (entry.isSquare) {
                enqueueClause(intArrayOf(xLe0, pGt0))
            } else {
                val yLe0 = leLit(context, entry.varB, entry.isReal, zero) ?: return EmitStatus.STOPPED
                enqueueClause(intArrayOf(xLe0, yLe0, pGt0))
            }
            entry.signPP = true
            return EmitStatus.EMITTED
        }
        if (item.vx < zero && item.vy < zero && item.vp <= zero && !entry.signNN) {
            val xGe0 = geLit(context, entry.varA, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val pGt0 = gtLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            if (entry.isSquare) {
                enqueueClause(intArrayOf(xGe0, pGt0))
            } else {
                val yGe0 = geLit(context, entry.varB, entry.isReal, zero) ?: return EmitStatus.STOPPED
                enqueueClause(intArrayOf(xGe0, yGe0, pGt0))
            }
            entry.signNN = true
            return EmitStatus.EMITTED
        }
        if (!entry.isSquare && item.vx > zero && item.vy < zero && item.vp >= zero && !entry.signPN) {
            val xLe0 = leLit(context, entry.varA, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val yGe0 = geLit(context, entry.varB, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val pLt0 = ltLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xLe0, yGe0, pLt0))
            entry.signPN = true
            return EmitStatus.EMITTED
        }
        if (!entry.isSquare && item.vx < zero && item.vy > zero && item.vp >= zero && !entry.signNP) {
            val xGe0 = geLit(context, entry.varA, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val yLe0 = leLit(context, entry.varB, entry.isReal, zero) ?: return EmitStatus.STOPPED
            val pLt0 = ltLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xGe0, yLe0, pLt0))
            entry.signNP = true
            return EmitStatus.EMITTED
        }
        return EmitStatus.NONE
    }

    private fun emitUnitAndMagnitudeLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val unitStatus = emitUnitLemmas(context, item)
        if (unitStatus != EmitStatus.NONE) return unitStatus
        return emitIntMagnitudeLemmas(context, item)
    }

    private fun emitUnitLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val entry = item.entry
        val one = BigFraction.ONE
        val minusOne = BigFraction.MINUS_ONE
        var emitted = false
        if (item.vx == one && item.vp != item.vy && !entry.unitPosA) {
            val xEq1 = varEqConstLit(context, entry.varA, entry.isReal, one) ?: return EmitStatus.STOPPED
            val pEqY = varEqScaledVarLit(context, entry.resultVar, entry.varB, entry.isReal, one)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xEq1 xor 1, pEqY))
            entry.unitPosA = true
            emitted = true
        }
        if (item.vx == minusOne && item.vp != item.vy.negated() && !entry.unitNegA) {
            val xEqM1 = varEqConstLit(context, entry.varA, entry.isReal, minusOne) ?: return EmitStatus.STOPPED
            val pEqNegY = varEqScaledVarLit(context, entry.resultVar, entry.varB, entry.isReal, minusOne)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xEqM1 xor 1, pEqNegY))
            entry.unitNegA = true
            emitted = true
        }
        if (!entry.isSquare && item.vy == one && item.vp != item.vx && !entry.unitPosB) {
            val yEq1 = varEqConstLit(context, entry.varB, entry.isReal, one) ?: return EmitStatus.STOPPED
            val pEqX = varEqScaledVarLit(context, entry.resultVar, entry.varA, entry.isReal, one)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(yEq1 xor 1, pEqX))
            entry.unitPosB = true
            emitted = true
        }
        if (!entry.isSquare && item.vy == minusOne && item.vp != item.vx.negated() && !entry.unitNegB) {
            val yEqM1 = varEqConstLit(context, entry.varB, entry.isReal, minusOne) ?: return EmitStatus.STOPPED
            val pEqNegX = varEqScaledVarLit(context, entry.resultVar, entry.varA, entry.isReal, minusOne)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(yEqM1 xor 1, pEqNegX))
            entry.unitNegB = true
            emitted = true
        }
        return if (emitted) EmitStatus.EMITTED else EmitStatus.NONE
    }

    private fun emitIntMagnitudeLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val entry = item.entry
        if (entry.isReal || entry.isSquare) return EmitStatus.NONE
        val zero = BigFraction.ZERO
        val one = BigFraction.ONE
        val minusOne = BigFraction.MINUS_ONE
        if (item.vx >= one && item.vy >= one && (item.vp < item.vx || item.vp < item.vy) && !entry.intMagPP) {
            val xLe0 = leLit(context, entry.varA, false, zero) ?: return EmitStatus.STOPPED
            val yLe0 = leLit(context, entry.varB, false, zero) ?: return EmitStatus.STOPPED
            val pGeX = varRelLit(context, entry.resultVar, entry.varA, minusOne, false, upper = false)
                ?: return EmitStatus.STOPPED
            val pGeY = varRelLit(context, entry.resultVar, entry.varB, minusOne, false, upper = false)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xLe0, yLe0, pGeX))
            enqueueClause(intArrayOf(xLe0, yLe0, pGeY))
            entry.intMagPP = true
            return EmitStatus.EMITTED
        }
        if (item.vx >= one && item.vy <= minusOne && (item.vp > item.vy || item.vp > item.vx.negated()) &&
            !entry.intMagPN
        ) {
            val xLe0 = leLit(context, entry.varA, false, zero) ?: return EmitStatus.STOPPED
            val yGe0 = geLit(context, entry.varB, false, zero) ?: return EmitStatus.STOPPED
            val pLeY = varRelLit(context, entry.resultVar, entry.varB, minusOne, false, upper = true)
                ?: return EmitStatus.STOPPED
            val pLeNegX = varRelLit(context, entry.resultVar, entry.varA, one, false, upper = true)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xLe0, yGe0, pLeY))
            enqueueClause(intArrayOf(xLe0, yGe0, pLeNegX))
            entry.intMagPN = true
            return EmitStatus.EMITTED
        }
        if (item.vx <= minusOne && item.vy >= one && (item.vp > item.vy.negated() || item.vp > item.vx) &&
            !entry.intMagNP
        ) {
            val xGe0 = geLit(context, entry.varA, false, zero) ?: return EmitStatus.STOPPED
            val yLe0 = leLit(context, entry.varB, false, zero) ?: return EmitStatus.STOPPED
            val pLeNegY = varRelLit(context, entry.resultVar, entry.varB, one, false, upper = true)
                ?: return EmitStatus.STOPPED
            val pLeX = varRelLit(context, entry.resultVar, entry.varA, minusOne, false, upper = true)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xGe0, yLe0, pLeNegY))
            enqueueClause(intArrayOf(xGe0, yLe0, pLeX))
            entry.intMagNP = true
            return EmitStatus.EMITTED
        }
        if (item.vx <= minusOne && item.vy <= minusOne &&
            (item.vp < item.vx.negated() || item.vp < item.vy.negated()) && !entry.intMagNN
        ) {
            val xGe0 = geLit(context, entry.varA, false, zero) ?: return EmitStatus.STOPPED
            val yGe0 = geLit(context, entry.varB, false, zero) ?: return EmitStatus.STOPPED
            val pGeNegX = varRelLit(context, entry.resultVar, entry.varA, one, false, upper = false)
                ?: return EmitStatus.STOPPED
            val pGeNegY = varRelLit(context, entry.resultVar, entry.varB, one, false, upper = false)
                ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(xGe0, yGe0, pGeNegX))
            enqueueClause(intArrayOf(xGe0, yGe0, pGeNegY))
            entry.intMagNN = true
            return EmitStatus.EMITTED
        }
        return EmitStatus.NONE
    }

    private fun emitCongruenceLemmas(context: SearchContext, active: List<EvaluatedProduct>): EmitStatus {
        val byPair = HashMap<CongruenceKey, EvaluatedProduct>(active.size * 2)
        var emitted = false
        for (i in active.indices) {
            val cur = active[i]
            val lo = if (cur.vx <= cur.vy) cur.vx else cur.vy
            val hi = if (cur.vx <= cur.vy) cur.vy else cur.vx
            val key = CongruenceKey(cur.entry.isReal, lo, hi)
            val prev = byPair[key]
            if (prev == null) {
                byPair[key] = cur
            } else if (prev.vp != cur.vp) {
                val aligned = prev.vx == cur.vx && prev.vy == cur.vy
                val a1 = prev.entry.varA
                val b1 = prev.entry.varB
                val a2 = if (aligned) cur.entry.varA else cur.entry.varB
                val b2 = if (aligned) cur.entry.varB else cur.entry.varA
                val pEq = varEqScaledVarLit(
                    context,
                    prev.entry.resultVar,
                    cur.entry.resultVar,
                    cur.entry.isReal,
                    BigFraction.ONE,
                ) ?: return EmitStatus.STOPPED
                val clause = ArrayList<Int>(3)
                if (a1 != a2) {
                    val eqA = varEqScaledVarLit(context, a1, a2, cur.entry.isReal, BigFraction.ONE)
                        ?: return EmitStatus.STOPPED
                    clause.add(eqA xor 1)
                }
                if (b1 != b2) {
                    val eqB = varEqScaledVarLit(context, b1, b2, cur.entry.isReal, BigFraction.ONE)
                        ?: return EmitStatus.STOPPED
                    clause.add(eqB xor 1)
                }
                clause.add(pEq)
                enqueueClause(IntArray(clause.size) { clause[it] })
                emitted = true
            }
        }
        return if (emitted) EmitStatus.EMITTED else EmitStatus.NONE
    }

    private fun selectViolation(violated: List<EvaluatedProduct>): EvaluatedProduct {
        var best = violated[0]
        var bestFixed = isFixedFactorViolation(best)
        var bestBits = coordinateBitCost(best)
        for (i in 1 until violated.size) {
            val candidate = violated[i]
            val fixed = isFixedFactorViolation(candidate)
            val bits = coordinateBitCost(candidate)
            if ((fixed && !bestFixed) || (fixed == bestFixed && bits < bestBits)) {
                best = candidate
                bestFixed = fixed
                bestBits = bits
            }
        }
        return best
    }

    private fun isFixedFactorViolation(item: EvaluatedProduct): Boolean {
        val entry = item.entry
        return !entry.isSquare && (entry.lastViolationX == item.vx || entry.lastViolationY == item.vy)
    }

    private fun coordinateBitCost(item: EvaluatedProduct): Int =
        item.vx.num.magnitudeBitLength() + item.vx.den.magnitudeBitLength() +
            item.vy.num.magnitudeBitLength() + item.vy.den.magnitudeBitLength()

    private fun emitRefinementLemma(context: SearchContext, item: EvaluatedProduct): ComponentCheck {
        val entry = item.entry
        if (entry.isSquare) {
            return emitSquareUpperSecant(context, item)
        }
        if (entry.lastViolationX == item.vx) {
            val xEq = varEqConstLit(context, entry.varA, entry.isReal, item.vx) ?: return ComponentCheck.Indeterminate
            val pEq = varEqScaledVarLit(context, entry.resultVar, entry.varB, entry.isReal, item.vx)
                ?: return ComponentCheck.Indeterminate
            enqueueClause(intArrayOf(xEq xor 1, pEq))
            proposeSplitIfUnassigned(context, pEq)
            entry.lastViolationX = item.vx
            entry.lastViolationY = item.vy
            return finishRefinement(context)
        }
        if (entry.lastViolationY == item.vy) {
            val yEq = varEqConstLit(context, entry.varB, entry.isReal, item.vy) ?: return ComponentCheck.Indeterminate
            val pEq = varEqScaledVarLit(context, entry.resultVar, entry.varA, entry.isReal, item.vy)
                ?: return ComponentCheck.Indeterminate
            enqueueClause(intArrayOf(yEq xor 1, pEq))
            proposeSplitIfUnassigned(context, pEq)
            entry.lastViolationX = item.vx
            entry.lastViolationY = item.vy
            return finishRefinement(context)
        }

        val upper = item.vp > item.expected
        val planeLit = planeLit(
            context = context,
            entry = entry,
            coeffX = item.vy,
            coeffY = item.vx,
            rhs = item.expected.negated(),
            upper = upper,
        ) ?: return ComponentCheck.Indeterminate

        val xLt = ltLit(context, entry.varA, entry.isReal, item.vx) ?: return ComponentCheck.Indeterminate
        val xGt = gtLit(context, entry.varA, entry.isReal, item.vx) ?: return ComponentCheck.Indeterminate
        val yLt = ltLit(context, entry.varB, entry.isReal, item.vy) ?: return ComponentCheck.Indeterminate
        val yGt = gtLit(context, entry.varB, entry.isReal, item.vy) ?: return ComponentCheck.Indeterminate
        if (upper) {
            // (x >= x0 /\ y <= y0) => p <= T  and  (x <= x0 /\ y >= y0) => p <= T
            enqueueClause(intArrayOf(xLt, yGt, planeLit))
            enqueueClause(intArrayOf(xGt, yLt, planeLit))
        } else {
            // (x >= x0 /\ y >= y0) => p >= T  and  (x <= x0 /\ y <= y0) => p >= T
            enqueueClause(intArrayOf(xLt, yLt, planeLit))
            enqueueClause(intArrayOf(xGt, yGt, planeLit))
        }
        proposeSplitIfUnassigned(context, planeLit)
        entry.lastViolationX = item.vx
        entry.lastViolationY = item.vy
        return finishRefinement(context)
    }

    private fun emitSquareUpperSecant(context: SearchContext, item: EvaluatedProduct): ComponentCheck {
        val entry = item.entry
        if (!entry.isReal) {
            val k = item.vx.num
            val kPlus1 = k + BIG_ONE
            val kMinus1 = k - BIG_ONE
            val slopeHi = BigFraction.of(k + kPlus1, BIG_ONE)
            val rhsHi = BigFraction.of(-(k * kPlus1), BIG_ONE)
            val secantHi = planeLit(context, entry, slopeHi, BigFraction.ZERO, rhsHi, upper = true)
                ?: return ComponentCheck.Indeterminate
            val xLtK = ltLit(context, entry.varA, false, BigFraction.of(k, BIG_ONE))
                ?: return ComponentCheck.Indeterminate
            val xGtK1 = gtLit(context, entry.varA, false, BigFraction.of(kPlus1, BIG_ONE))
                ?: return ComponentCheck.Indeterminate
            enqueueClause(intArrayOf(xLtK, xGtK1, secantHi))

            val slopeLo = BigFraction.of(kMinus1 + k, BIG_ONE)
            val rhsLo = BigFraction.of(-(kMinus1 * k), BIG_ONE)
            val secantLo = planeLit(context, entry, slopeLo, BigFraction.ZERO, rhsLo, upper = true)
                ?: return ComponentCheck.Indeterminate
            val xLtKm1 = ltLit(context, entry.varA, false, BigFraction.of(kMinus1, BIG_ONE))
                ?: return ComponentCheck.Indeterminate
            val xGtK = gtLit(context, entry.varA, false, BigFraction.of(k, BIG_ONE))
                ?: return ComponentCheck.Indeterminate
            enqueueClause(intArrayOf(xLtKm1, xGtK, secantLo))

            proposeSplitIfUnassigned(context, secantHi)
        } else {
            val vx = item.vx
            val gap = item.vp - item.expected
            val delta = if (gap > BigFraction.ONE) BigFraction.ONE else gap * HALF
            val rhs = (delta * delta) - item.expected
            val secant = planeLit(context, entry, vx + vx, BigFraction.ZERO, rhs, upper = true)
                ?: return ComponentCheck.Indeterminate
            val xLtLo = ltLit(context, entry.varA, true, vx - delta) ?: return ComponentCheck.Indeterminate
            val xGtHi = gtLit(context, entry.varA, true, vx + delta) ?: return ComponentCheck.Indeterminate
            enqueueClause(intArrayOf(xLtLo, xGtHi, secant))
            proposeSplitIfUnassigned(context, secant)
        }
        entry.lastViolationX = item.vx
        entry.lastViolationY = item.vy
        return finishRefinement(context)
    }

    private fun finishRefinement(context: SearchContext): ComponentCheck {
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        context.requestPropagation()
        return ComponentCheck.Feasible
    }

    private fun proposeSplitIfUnassigned(context: SearchContext, preferredLit: Int) {
        if (pendingSplit == null && context.boolValue(preferredLit ushr 1) == null) {
            pendingSplit = listOf(SearchDecision.Bool(preferredLit), SearchDecision.Bool(preferredLit xor 1))
        }
    }

    private fun enqueueClause(clause: IntArray) {
        pendingClauses.addLast(clause)
    }

    private fun leLit(context: SearchContext, varId: Int, isReal: Boolean, threshold: BigFraction): Int? =
        boundLit(context, varId, isReal, threshold, strict = false)

    private fun gtLit(context: SearchContext, varId: Int, isReal: Boolean, threshold: BigFraction): Int? =
        boundLit(context, varId, isReal, threshold, strict = false)?.xor(1)

    private fun ltLit(context: SearchContext, varId: Int, isReal: Boolean, threshold: BigFraction): Int? =
        if (!isReal) {
            boundLit(context, varId, false, threshold - BigFraction.ONE, strict = false)
        } else {
            boundLit(context, varId, true, threshold, strict = true)
        }

    private fun geLit(context: SearchContext, varId: Int, isReal: Boolean, threshold: BigFraction): Int? =
        if (!isReal) {
            boundLit(context, varId, false, threshold - BigFraction.ONE, strict = false)?.xor(1)
        } else {
            boundLit(context, varId, true, threshold, strict = true)?.xor(1)
        }

    private fun boundLit(
        context: SearchContext,
        varId: Int,
        isReal: Boolean,
        threshold: BigFraction,
        strict: Boolean,
    ): Int? {
        val key = BoundLitKey(varId, isReal, threshold, strict)
        boundLits[key]?.let { return it }
        val variable = context.allocateBoolean() ?: return null
        val literal = variable shl 1
        onBoolAllocated(literal)
        val ok = lira.addGuardedRow(
            literal = literal,
            terms = listOf(termOf(varId, isReal, BigFraction.ONE)),
            op = LinearOp.LE,
            rhs = threshold,
            strict = strict,
            reified = true,
        )
        if (!ok) return null
        boundLits[key] = literal
        return literal
    }

    private fun varEqConstLit(context: SearchContext, varId: Int, isReal: Boolean, value: BigFraction): Int? {
        val lit = lira.equalityLiteral(context, listOf(termOf(varId, isReal, BigFraction.ONE)), value) ?: return null
        onBoolAllocated(lit)
        return lit
    }

    private fun varEqScaledVarLit(
        context: SearchContext,
        lhsVar: Int,
        rhsVar: Int,
        isReal: Boolean,
        scale: BigFraction,
    ): Int? {
        val terms = if (lhsVar == rhsVar) {
            val coeff = BigFraction.ONE - scale
            if (coeff == BigFraction.ZERO) return null
            listOf(termOf(lhsVar, isReal, coeff))
        } else if (scale == BigFraction.ZERO) {
            listOf(termOf(lhsVar, isReal, BigFraction.ONE))
        } else {
            listOf(
                termOf(lhsVar, isReal, BigFraction.ONE),
                termOf(rhsVar, isReal, scale.negated()),
            )
        }
        val lit = lira.equalityLiteral(context, terms, BigFraction.ZERO) ?: return null
        onBoolAllocated(lit)
        return lit
    }

    // Literal for `lhsVar + rhsCoeff * rhsVar <= 0` (upper = true) or `>= 0` (upper = false).
    private fun varRelLit(
        context: SearchContext,
        lhsVar: Int,
        rhsVar: Int,
        rhsCoeff: BigFraction,
        isReal: Boolean,
        upper: Boolean,
    ): Int? {
        val key = RelationLitKey(lhsVar, rhsVar, rhsCoeff, isReal, upper)
        relationLits[key]?.let { return it }
        val variable = context.allocateBoolean() ?: return null
        val literal = variable shl 1
        onBoolAllocated(literal)
        val terms = listOf(
            termOf(lhsVar, isReal, BigFraction.ONE),
            termOf(rhsVar, isReal, rhsCoeff),
        )
        val ok = lira.addGuardedRow(
            literal = literal,
            terms = terms,
            op = if (upper) LinearOp.LE else LinearOp.GE,
            rhs = BigFraction.ZERO,
            strict = false,
            reified = true,
        )
        if (!ok) return null
        relationLits[key] = literal
        return literal
    }

    // Literal for `p - coeffX * x - coeffY * y <= rhs` (upper = true) or `>= rhs` (upper = false).
    private fun planeLit(
        context: SearchContext,
        entry: ProductEntry,
        coeffX: BigFraction,
        coeffY: BigFraction,
        rhs: BigFraction,
        upper: Boolean,
    ): Int? {
        val key = PlaneLitKey(entry.index, coeffX, coeffY, rhs, upper)
        planeLits[key]?.let { return it }
        val variable = context.allocateBoolean() ?: return null
        val literal = variable shl 1
        onBoolAllocated(literal)
        val terms = ArrayList<SourceBoundTerm>(3)
        terms.add(termOf(entry.resultVar, entry.isReal, BigFraction.ONE))
        if (entry.isSquare) {
            val combined = (coeffX + coeffY).negated()
            if (combined != BigFraction.ZERO) {
                terms.add(termOf(entry.varA, entry.isReal, combined))
            }
        } else {
            if (coeffX != BigFraction.ZERO) {
                terms.add(termOf(entry.varA, entry.isReal, coeffX.negated()))
            }
            if (coeffY != BigFraction.ZERO) {
                terms.add(termOf(entry.varB, entry.isReal, coeffY.negated()))
            }
        }
        val ok = lira.addGuardedRow(
            literal = literal,
            terms = terms,
            op = if (upper) LinearOp.LE else LinearOp.GE,
            rhs = rhs,
            strict = false,
            reified = true,
        )
        if (!ok) return null
        planeLits[key] = literal
        return literal
    }

    private fun termOf(varId: Int, isReal: Boolean, coeff: BigFraction): SourceBoundTerm =
        SourceBoundTerm(if (isReal) SearchRealValue(varId) else SearchIntValue(varId), coeff)

    private enum class EmitStatus { EMITTED, NONE, STOPPED }

    private data class ProductKey(val varA: Int, val varB: Int, val isReal: Boolean)
    private data class BoundLitKey(val varId: Int, val isReal: Boolean, val threshold: BigFraction, val strict: Boolean)
    private data class RelationLitKey(
        val lhsVar: Int,
        val rhsVar: Int,
        val rhsCoeff: BigFraction,
        val isReal: Boolean,
        val upper: Boolean,
    )
    private data class PlaneLitKey(
        val productIndex: Int,
        val coeffX: BigFraction,
        val coeffY: BigFraction,
        val rhs: BigFraction,
        val upper: Boolean,
    )
    private data class CongruenceKey(val isReal: Boolean, val lo: BigFraction, val hi: BigFraction)

    private class ProductEntry(
        val index: Int,
        val resultVar: Int,
        val varA: Int,
        val varB: Int,
        val isReal: Boolean,
    ) {
        val isSquare: Boolean get() = varA == varB
        var lastViolationX: BigFraction? = null
        var lastViolationY: BigFraction? = null
        var zeroLemmaAEmitted: Boolean = false
        var zeroLemmaBEmitted: Boolean = false
        var zeroProductLemmaEmitted: Boolean = false
        var signPP: Boolean = false
        var signNN: Boolean = false
        var signPN: Boolean = false
        var signNP: Boolean = false
        var unitPosA: Boolean = false
        var unitNegA: Boolean = false
        var unitPosB: Boolean = false
        var unitNegB: Boolean = false
        var intMagPP: Boolean = false
        var intMagPN: Boolean = false
        var intMagNP: Boolean = false
        var intMagNN: Boolean = false
    }

    private class EvaluatedProduct(
        val entry: ProductEntry,
        val vx: BigFraction,
        val vy: BigFraction,
        val vp: BigFraction,
        val expected: BigFraction,
    )

    private companion object {
        val HALF: BigFraction = BigFraction.of(BIG_ONE, bigIntOf(2L))
    }
}
