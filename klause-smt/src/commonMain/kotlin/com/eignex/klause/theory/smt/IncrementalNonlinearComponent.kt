package com.eignex.klause.theory.smt

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.LiteralSplitComponent
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.euf.EqualitySharingComponent
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.klause.theory.qflra.LiraModelCell
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.magnitudeBitLength

/**
 * Incremental linearization component for exact binary products `p = x * y` over integer and real
 * coordinates in [SmtTermSession] (Cimatti et al., 2018).
 *
 * Every registered product stays relaxed to its linear abstraction until a leaf candidate model
 * satisfies EUF, linear arithmetic, arrays, datatypes, and bitvectors. At the leaf, exact `BigInt`
 * / `BigFraction` checks accept the model immediately when every active product holds, move real
 * coordinates to another point of the leaf where they all hold, or emit globally valid linear lemmas
 * (zero/sign/unit/monotonicity, product congruence, fixed-factor linearization, square
 * secants/tangents, and four-quadrant bilinear tangent planes) that cut off the spurious point.
 */
internal class IncrementalNonlinearComponent(
    private val lira: IncrementalLiraComponent,
    private val sharer: EqualitySharingComponent,
    private val onBoolAllocated: (Int) -> Unit,
) : LiteralSplitComponent(SearchBranchKind.Arithmetic) {
    private val products = ArrayList<ProductEntry>()
    private val productByKey = HashMap<ProductKey, ProductEntry>()
    private val boundLits = HashMap<BoundLitKey, Int>()
    private val planeLits = HashMap<PlaneLitKey, Int>()
    private val relationLits = HashMap<RelationLitKey, Int>()
    private val pendingClauses = PendingLemmaQueue()
    var queryRefinements = 0
        private set
    private var refinementLimit = Int.MAX_VALUE
    private var pauseBeforeRefinement: () -> Boolean = { false }

    var stalled: Boolean = false
        private set

    val hasProducts: Boolean get() = products.isNotEmpty()

    fun hasPendingClauses(): Boolean = pendingClauses.isNotEmpty()

    // A refinement can follow another without a decision between them, so the check pauses before one as well.
    fun beginQuery(maxRefinements: Int, pauseBeforeRefinement: () -> Boolean) {
        queryRefinements = 0
        refinementLimit = maxRefinements
        this.pauseBeforeRefinement = pauseBeforeRefinement
        stalled = false
    }

    fun endQuery() {
        refinementLimit = Int.MAX_VALUE
        pauseBeforeRefinement = { false }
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
                for (coefficient in listOf(BigFraction.MINUS_ONE, BigFraction.ONE)) {
                    lira.addRow(
                        listOf(termOf(resultVar, false, BigFraction.ONE), termOf(a, false, coefficient)),
                        LinearOp.GE,
                        BigFraction.ZERO,
                    )
                }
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

    fun flushPendingClauses(ctx: SearchContext): ComponentResult = pendingClauses.flush(ctx)

    // Fixes one factor of every product, which leaves the product linear in the other factor. A factor among the [free]
    // columns stays free where it can. Answers the fixed columns.
    fun linearize(cell: LiraModelCell, free: Set<Int>): Set<Int> {
        val fixed = HashSet<Int>()
        for (entry in products) {
            val a = cell.column(entry.varA, entry.isReal)
            val b = cell.column(entry.varB, entry.isReal)
            val result = cell.column(entry.resultVar, entry.isReal)
            val factor = if (a !in fixed && (b in fixed || (a in free && b !in free))) b else a
            if (fixed.add(factor)) cell.fix(factor)
            cell.scale(result, cell.at(factor), if (factor == a) b else a)
        }
        return fixed
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        return flushPendingClauses(context)
    }

    override fun onRestart(context: SearchContext) {
        clearSplit()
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

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (products.isEmpty() && pendingClauses.isEmpty()) return ComponentCheck.Feasible
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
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
        if (violated.all { it.entry.isReal } && repairsNow() && repair(context)) return ComponentCheck.Feasible
        if (queryRefinements >= refinementLimit) {
            stalled = true
            return ComponentCheck.Indeterminate
        }
        if (pauseBeforeRefinement()) return ComponentCheck.Paused
        if (!context.consumeCheck()) return ComponentCheck.Indeterminate
        queryRefinements++

        val phaseA = emitBasicLemmas(context, active, violated)
        if (phaseA != null) return phaseA

        val target = selectViolation(violated)
        return emitRefinementLemma(context, target)
    }

    // The candidate changes little from one refinement to the next, so the repairs of a query thin out as it goes on.
    private fun repairsNow(): Boolean =
        (queryRefinements and (queryRefinements - 1)) == 0 || queryRefinements >= refinementLimit

    // Looks for a point of the leaf at which every product holds, with one factor of each at its candidate value. The
    // second attempt fixes the other factors.
    private fun repair(context: SearchContext): Boolean {
        var fixed = emptySet<Int>()
        repeat(2) {
            val moved = lira.moveCandidate(context) { cell ->
                sharer.arrange(cell)
                fixed = linearize(cell, free = fixed)
            }
            if (moved) return true
            if (context.cancelled()) return false
        }
        return false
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
            vx = BigFraction.ofInteger(ix)
            vy = BigFraction.ofInteger(iy)
            vp = BigFraction.ofInteger(ip)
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
            val zeroOrSign = emitZeroAndSignLemmas(context, item)
            if (zeroOrSign == EmitStatus.STOPPED) return ComponentCheck.Indeterminate
            val unitOrMagnitude = emitUnitAndMagnitudeLemmas(context, item)
            if (unitOrMagnitude == EmitStatus.STOPPED) return ComponentCheck.Indeterminate
            if (zeroOrSign == EmitStatus.EMITTED || unitOrMagnitude == EmitStatus.EMITTED) refined = true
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
        val fixed = emitFixedFactorLemmas(context, item, unit = false)
        if (fixed != EmitStatus.NONE) return fixed
        val entry = item.entry
        val zero = BigFraction.ZERO
        if (item.vp != zero || entry.zeroProductLemmaEmitted) return EmitStatus.NONE
        val pEq0 = varEqConstLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
        val xEq0 = varEqConstLit(context, entry.varA, entry.isReal, zero) ?: return EmitStatus.STOPPED
        if (entry.isSquare) {
            enqueueClause(intArrayOf(pEq0 xor 1, xEq0))
        } else {
            val yEq0 = varEqConstLit(context, entry.varB, entry.isReal, zero) ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(pEq0 xor 1, xEq0, yEq0))
        }
        entry.zeroProductLemmaEmitted = true
        return EmitStatus.EMITTED
    }

    // One lemma for each factor that is zero, or one or minus one when `unit`.
    private fun emitFixedFactorLemmas(context: SearchContext, item: EvaluatedProduct, unit: Boolean): EmitStatus {
        val entry = item.entry
        var status = EmitStatus.NONE
        for (factor in 0 until if (entry.isSquare) 1 else 2) {
            val value = if (factor == 0) item.vx else item.vy
            val known = FIXED_FACTORS.indexOf(value)
            if (known < 0 || (known > 0) != unit || entry.fixedFactorEmitted[2 * known + factor]) continue
            enqueueFixedFactor(context, entry, factor, value) ?: return EmitStatus.STOPPED
            entry.fixedFactorEmitted[2 * known + factor] = true
            status = EmitStatus.EMITTED
        }
        return status
    }

    // `factor = value` makes the product `value` times the other factor. Answers the literal of the product.
    private fun enqueueFixedFactor(context: SearchContext, entry: ProductEntry, factor: Int, value: BigFraction): Int? {
        val fixed = if (factor == 0) entry.varA else entry.varB
        val other = if (factor == 0) entry.varB else entry.varA
        val fixedEq = varEqConstLit(context, fixed, entry.isReal, value) ?: return null
        val productEq = varEqScaledVarLit(context, entry.resultVar, other, entry.isReal, value) ?: return null
        enqueueClause(intArrayOf(fixedEq xor 1, productEq))
        return productEq
    }

    private fun emitSignLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val entry = item.entry
        val zero = BigFraction.ZERO
        if (item.vx == zero || item.vy == zero) return EmitStatus.NONE
        val quadrant = item.quadrant
        val positive = quadrant.positive
        val holds = if (positive) item.vp > zero else item.vp < zero
        if (holds || entry.signEmitted[quadrant.ordinal]) return EmitStatus.NONE
        val x = outsideLit(context, entry.varA, entry.isReal, quadrant.xPositive) ?: return EmitStatus.STOPPED
        if (positive) {
            val product = gtLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            if (entry.isSquare) {
                enqueueClause(intArrayOf(x, product))
            } else {
                val y = outsideLit(context, entry.varB, entry.isReal, quadrant.yPositive) ?: return EmitStatus.STOPPED
                enqueueClause(intArrayOf(x, y, product))
            }
        } else {
            val y = outsideLit(context, entry.varB, entry.isReal, quadrant.yPositive) ?: return EmitStatus.STOPPED
            val product = ltLit(context, entry.resultVar, entry.isReal, zero) ?: return EmitStatus.STOPPED
            enqueueClause(intArrayOf(x, y, product))
        }
        entry.signEmitted[quadrant.ordinal] = true
        return EmitStatus.EMITTED
    }

    // Literal for a factor that does not have the sign.
    private fun outsideLit(context: SearchContext, varId: Int, isReal: Boolean, positive: Boolean): Int? =
        if (positive) {
            leLit(context, varId, isReal, BigFraction.ZERO)
        } else {
            geLit(context, varId, isReal, BigFraction.ZERO)
        }

    private fun emitUnitAndMagnitudeLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val unitStatus = emitFixedFactorLemmas(context, item, unit = true)
        if (unitStatus != EmitStatus.NONE) return unitStatus
        return emitIntMagnitudeLemmas(context, item)
    }

    // A product of nonzero integers is at least as large in magnitude as each factor.
    private fun emitIntMagnitudeLemmas(context: SearchContext, item: EvaluatedProduct): EmitStatus {
        val entry = item.entry
        val zero = BigFraction.ZERO
        if (entry.isReal || entry.isSquare || item.vx == zero || item.vy == zero) return EmitStatus.NONE
        val quadrant = item.quadrant
        val positive = quadrant.positive
        val x = if (quadrant.xPositive) item.vx else item.vx.negated()
        val y = if (quadrant.yPositive) item.vy else item.vy.negated()
        val product = if (positive) item.vp else item.vp.negated()
        if ((product >= x && product >= y) || entry.magnitudeEmitted[quadrant.ordinal]) return EmitStatus.NONE

        fun atLeast(factor: Int, factorPositive: Boolean): Int? = varRelLit(
            context,
            entry.resultVar,
            factor,
            if (factorPositive == positive) BigFraction.MINUS_ONE else BigFraction.ONE,
            false,
            upper = !positive,
        )
        val xOutside = outsideLit(context, entry.varA, false, quadrant.xPositive) ?: return EmitStatus.STOPPED
        val yOutside = outsideLit(context, entry.varB, false, quadrant.yPositive) ?: return EmitStatus.STOPPED
        val overX = { atLeast(entry.varA, quadrant.xPositive) }
        val overY = { atLeast(entry.varB, quadrant.yPositive) }
        val first = (if (positive) overX() else overY()) ?: return EmitStatus.STOPPED
        val second = (if (positive) overY() else overX()) ?: return EmitStatus.STOPPED
        enqueueClause(intArrayOf(xOutside, yOutside, first))
        enqueueClause(intArrayOf(xOutside, yOutside, second))
        entry.magnitudeEmitted[quadrant.ordinal] = true
        return EmitStatus.EMITTED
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
        val repeatedX = entry.lastViolationX == item.vx
        if (repeatedX || entry.lastViolationY == item.vy) {
            val factor = if (repeatedX) 0 else 1
            val product = enqueueFixedFactor(context, entry, factor, if (repeatedX) item.vx else item.vy)
                ?: return ComponentCheck.Indeterminate
            return finishRefinement(context, item, product)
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
        return finishRefinement(context, item, planeLit)
    }

    private fun emitSquareUpperSecant(context: SearchContext, item: EvaluatedProduct): ComponentCheck {
        val entry = item.entry
        val vx = item.vx
        val secant = if (!entry.isReal) {
            val above = enqueueSecant(context, entry, vx, vx + BigFraction.ONE) ?: return ComponentCheck.Indeterminate
            enqueueSecant(context, entry, vx - BigFraction.ONE, vx) ?: return ComponentCheck.Indeterminate
            above
        } else {
            val gap = item.vp - item.expected
            val delta = if (gap > BigFraction.ONE) BigFraction.ONE else gap * HALF
            enqueueSecant(context, entry, vx - delta, vx + delta) ?: return ComponentCheck.Indeterminate
        }
        return finishRefinement(context, item, secant)
    }

    // Between `lower` and `upper` a square lies under the chord through both. Answers the literal of the chord.
    private fun enqueueSecant(
        context: SearchContext,
        entry: ProductEntry,
        lower: BigFraction,
        upper: BigFraction,
    ): Int? {
        val secant = planeLit(context, entry, lower + upper, BigFraction.ZERO, (lower * upper).negated(), upper = true)
            ?: return null
        val below = ltLit(context, entry.varA, entry.isReal, lower) ?: return null
        val above = gtLit(context, entry.varA, entry.isReal, upper) ?: return null
        enqueueClause(intArrayOf(below, above, secant))
        return secant
    }

    private fun finishRefinement(context: SearchContext, item: EvaluatedProduct, preferredLit: Int): ComponentCheck {
        proposeSplitIfUnassigned(context, preferredLit)
        item.entry.lastViolationX = item.vx
        item.entry.lastViolationY = item.vy
        return finishRefinement(context)
    }

    private fun finishRefinement(context: SearchContext): ComponentCheck {
        val flushed = flushPendingClauses(context)
        if (flushed !is ComponentResult.Consistent) return flushed.toCheck()
        context.requestPropagation()
        return ComponentCheck.Feasible
    }

    private fun proposeSplitIfUnassigned(context: SearchContext, preferredLit: Int) {
        if (!splitPending && context.boolValue(preferredLit ushr 1) == null) {
            splitOn(preferredLit)
        }
    }

    private fun enqueueClause(clause: IntArray) {
        pendingClauses.add(clause)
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
    ): Int? = boundLits.literalOf(BoundLitKey(varId, isReal, threshold, strict)) {
        reifiedLit(context, listOf(termOf(varId, isReal, BigFraction.ONE)), LinearOp.LE, threshold, strict)
    }

    private inline fun <K> MutableMap<K, Int>.literalOf(key: K, create: () -> Int?): Int? =
        this[key] ?: create()?.also { this[key] = it }

    private fun reifiedLit(
        context: SearchContext,
        terms: List<SourceBoundTerm>,
        op: LinearOp,
        rhs: BigFraction,
        strict: Boolean = false,
    ): Int? {
        val variable = context.allocateBoolean() ?: return null
        val literal = variable shl 1
        onBoolAllocated(literal)
        return literal.takeIf { lira.addGuardedRow(it, terms, op, rhs, strict = strict, reified = true) }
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
    ): Int? = relationLits.literalOf(RelationLitKey(lhsVar, rhsVar, rhsCoeff, isReal, upper)) {
        val terms = listOf(termOf(lhsVar, isReal, BigFraction.ONE), termOf(rhsVar, isReal, rhsCoeff))
        reifiedLit(context, terms, if (upper) LinearOp.LE else LinearOp.GE, BigFraction.ZERO)
    }

    // Literal for `p - coeffX * x - coeffY * y <= rhs` (upper = true) or `>= rhs` (upper = false).
    private fun planeLit(
        context: SearchContext,
        entry: ProductEntry,
        coeffX: BigFraction,
        coeffY: BigFraction,
        rhs: BigFraction,
        upper: Boolean,
    ): Int? = planeLits.literalOf(PlaneLitKey(entry.index, coeffX, coeffY, rhs, upper)) {
        val terms = ArrayList<SourceBoundTerm>(3)
        terms.add(termOf(entry.resultVar, entry.isReal, BigFraction.ONE))
        fun subtract(factor: Int, coefficient: BigFraction) {
            if (!coefficient.isZero) terms.add(termOf(factor, entry.isReal, coefficient.negated()))
        }
        if (entry.isSquare) {
            subtract(entry.varA, coeffX + coeffY)
        } else {
            subtract(entry.varA, coeffX)
            subtract(entry.varB, coeffY)
        }
        reifiedLit(context, terms, if (upper) LinearOp.LE else LinearOp.GE, rhs)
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
        var zeroProductLemmaEmitted: Boolean = false

        // By twice the index in FIXED_FACTORS plus the factor.
        val fixedFactorEmitted = BooleanArray(2 * FIXED_FACTORS.size)

        // By quadrant.
        val signEmitted = BooleanArray(Quadrant.entries.size)
        val magnitudeEmitted = BooleanArray(Quadrant.entries.size)
    }

    private enum class Quadrant(val xPositive: Boolean, val yPositive: Boolean) {
        POSITIVE_POSITIVE(true, true),
        NEGATIVE_NEGATIVE(false, false),
        POSITIVE_NEGATIVE(true, false),
        NEGATIVE_POSITIVE(false, true),
        ;

        val positive: Boolean get() = xPositive == yPositive
    }

    private class EvaluatedProduct(
        val entry: ProductEntry,
        val vx: BigFraction,
        val vy: BigFraction,
        val vp: BigFraction,
        val expected: BigFraction,
    ) {
        // Where both factors are nonzero.
        val quadrant: Quadrant
            get() = Quadrant.entries.first {
                it.xPositive == vx > BigFraction.ZERO && it.yPositive == vy > BigFraction.ZERO
            }
    }

    private companion object {
        val FIXED_FACTORS = listOf(BigFraction.ZERO, BigFraction.ONE, BigFraction.MINUS_ONE)
        val HALF: BigFraction = BigFraction.of(BIG_ONE, bigIntOf(2L))
    }
}
