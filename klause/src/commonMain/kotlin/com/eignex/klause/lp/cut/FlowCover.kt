package com.eignex.klause.lp.cut

import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.nextDown
import kotlin.math.nextUp

// The number type of a flow-cover row. The binary64 form rounds each step in the named direction; the exact forms
// ignore the direction.
internal interface FlowCoverArithmetic<N> {
    val zero: N

    // The cover's excess over the row's capacity, and a lifted indicator coefficient, must exceed these.
    val minExcess: N
    val minLift: N

    fun addDown(a: N, b: N): N
    fun addUp(a: N, b: N): N
    fun multiplyUp(a: N, b: N): N
    fun negate(a: N): N
    fun exceeds(a: N, b: N): Boolean
    fun compareCapacity(a: N, b: N): Int
    fun toDouble(a: N): Double
    fun fits(a: N): Boolean
}

// Overflow throws `CheckedLongOverflowException`.
internal object LongFlowArithmetic : FlowCoverArithmetic<Long> {
    override val zero: Long = 0L
    override val minExcess: Long = 0L
    override val minLift: Long = 0L
    override fun addDown(a: Long, b: Long): Long = addExact(a, b)
    override fun addUp(a: Long, b: Long): Long = addExact(a, b)
    override fun multiplyUp(a: Long, b: Long): Long = mulExact(a, b)
    override fun negate(a: Long): Long = subExact(0L, a)
    override fun exceeds(a: Long, b: Long): Boolean = a > b
    override fun compareCapacity(a: Long, b: Long): Int = a.compareTo(b)
    override fun toDouble(a: Long): Double = a.toDouble()
    override fun fits(a: Long): Boolean = true
}

internal object NumericalFlowArithmetic : FlowCoverArithmetic<Double> {
    override val zero: Double = 0.0
    override val minExcess: Double = MODEL_CUT_MIN_DIVISOR
    override val minLift: Double = MODEL_CUT_MIN_COEFF
    override fun addDown(a: Double, b: Double): Double = (a + b).nextDown()
    override fun addUp(a: Double, b: Double): Double = (a + b).nextUp()
    override fun multiplyUp(a: Double, b: Double): Double = (a * b).nextUp()
    override fun negate(a: Double): Double = -a
    override fun exceeds(a: Double, b: Double): Boolean = a > b
    override fun compareCapacity(a: Double, b: Double): Int = a.compareTo(b)
    override fun toDouble(a: Double): Double = a
    override fun fits(a: Double): Boolean = a.isFinite()
}

internal class ExactFlowArithmetic(private val maxBits: Int) : FlowCoverArithmetic<BigFraction> {
    override val zero: BigFraction = BigFraction.ZERO
    override val minExcess: BigFraction = BigFraction.ZERO
    override val minLift: BigFraction = BigFraction.ZERO
    override fun addDown(a: BigFraction, b: BigFraction): BigFraction = a + b
    override fun addUp(a: BigFraction, b: BigFraction): BigFraction = a + b
    override fun multiplyUp(a: BigFraction, b: BigFraction): BigFraction = a * b
    override fun negate(a: BigFraction): BigFraction = a.negated()
    override fun exceeds(a: BigFraction, b: BigFraction): Boolean = a > b

    // Only ranks capacities, so binary64 is precise enough.
    override fun compareCapacity(a: BigFraction, b: BigFraction): Int = a.toDouble().compareTo(b.toDouble())
    override fun toDouble(a: BigFraction): Double = a.toDouble()
    override fun fits(a: BigFraction): Boolean = a.maxBitLength() <= maxBits
}

// `y <= cap·x` for the 0/1 indicator `x`, or `y <= cap·(1 − x)` when `complemented`.
internal class VariableUpperBound<N>(
    val indicatorCol: Int,
    val cap: N,
    val complemented: Boolean,
    val global: Boolean = true,
)

internal fun <N> MutableIntObjectMap<VariableUpperBound<N>>.keepTightest(
    flowCol: Int,
    bound: VariableUpperBound<N>,
    arithmetic: FlowCoverArithmetic<N>,
) {
    val existing = this[flowCol]
    if (existing == null || arithmetic.compareCapacity(bound.cap, existing.cap) < 0) put(flowCol, bound)
}

internal class FlowCoverRow<N>(val rhs: N, val global: Boolean)

// Single-node flow-cover cuts (Padberg, Van Roy and Wolsey, "Valid linear inequalities for fixed charge
// problems", Oper. Res. 1985, https://doi.org/10.1287/opre.33.4.842) over integer or continuous fixed-charge
// capacity rows `Σ_{j∈N⁺} aⱼyⱼ − Σ_{j∈N⁻} aⱼyⱼ ≤ b` with variable upper bounds `yⱼ ≤ uⱼ·xⱼ` (or implicit 0/1
// knapsack flows `yⱼ = wⱼ·xⱼ`). For a minimal cover `C⁺ ⊆ N⁺` with excess `λ = Σ_{C⁺} capⱼ − b > 0` and
// selected outflows `L⁻ ⊆ N⁻`, `Σ_{C⁺} aⱼyⱼ + Σ_{C⁺} (capⱼ − λ)⁺(1 − xⱼ) ≤ b + Σ_{L⁻} min(capⱼ, λ)xⱼ +
// Σ_{R⁻} aⱼyⱼ` holds at every feasible point.
internal class FlowCover<N>(
    private val arithmetic: FlowCoverArithmetic<N>,
    private val primalOf: (Int) -> Double,
) {
    // An outflow without an indicator has `indicatorCol` -1 and never uses its `cap`.
    private class Arc<N>(
        val flowCol: Int,
        val flowCoeff: N,
        val cap: N,
        val indicatorCol: Int,
        val complemented: Boolean = false,
        val global: Boolean = true,
    )

    private val inflows = ArrayList<Arc<N>>()
    private val outflows = ArrayList<Arc<N>>()
    var usesVariableBound: Boolean = false
        private set

    // Adds a nonzero term over a nonnegative column. False when the row admits no cover: an inflow without a
    // capacity, or a capacity out of range.
    fun add(column: Int, coefficient: N, binary: Boolean, bound: VariableUpperBound<N>?): Boolean {
        val inflow = arithmetic.exceeds(coefficient, arithmetic.zero)
        val flowCoeff = if (inflow) coefficient else arithmetic.negate(coefficient)
        val arc = when {
            bound != null -> {
                usesVariableBound = true
                val cap = arithmetic.multiplyUp(flowCoeff, bound.cap)
                if (!arithmetic.fits(cap)) return false
                Arc(column, flowCoeff, cap, bound.indicatorCol, bound.complemented, bound.global)
            }
            binary -> Arc(column, flowCoeff, flowCoeff, indicatorCol = column)
            inflow -> return false
            else -> Arc(column, flowCoeff, flowCoeff, indicatorCol = -1)
        }
        val side = if (inflow) inflows else outflows
        side.add(arc)
        return true
    }

    // Sends the terms of the cut to `addTerm`, which sums those of one column, and returns its right side. Null
    // when no cover exceeds the capacity, enclosed by `rhsDown` and `rhsUp`.
    fun separate(rhsDown: N, rhsUp: N, addTerm: (Int, N) -> Unit): FlowCoverRow<N>? = with(arithmetic) {
        if (inflows.isEmpty() || (inflows.size < 2 && outflows.isEmpty())) return null
        val cover = minimalCover(rhsUp) ?: return null
        var capacity = zero
        for (arc in cover) capacity = addUp(capacity, arc.cap)
        val excess = addUp(capacity, negate(rhsDown))
        if (!exceeds(excess, minExcess) || !fits(excess)) return null

        var rhs = rhsUp
        var global = true
        for (arc in cover) {
            if (!arc.global) global = false
            addTerm(arc.flowCol, arc.flowCoeff)
            val lift = addDown(arc.cap, negate(excess))
            if (!exceeds(lift, minLift)) continue
            if (arc.complemented) {
                addTerm(arc.indicatorCol, lift)
            } else {
                // lift·(1 − x) = lift − lift·x
                addTerm(arc.indicatorCol, negate(lift))
                rhs = addUp(rhs, negate(lift))
            }
        }
        for (arc in outflows) {
            // The tighter at the LP point of `−min(cap, λ)·x` and `−flowCoeff·y`.
            val capped = if (exceeds(arc.cap, excess)) excess else arc.cap
            val lift = if (arc.indicatorCol >= 0) addUp(capped, zero) else zero
            val useBound = fits(lift) && exceeds(lift, zero) &&
                toDouble(lift) * indicatorValue(arc) < toDouble(arc.flowCoeff) * primalOf(arc.flowCol)
            if (!useBound) {
                addTerm(arc.flowCol, negate(arc.flowCoeff))
                continue
            }
            if (!arc.global) global = false
            if (arc.complemented) {
                // −lift·(1 − x) = −lift + lift·x
                addTerm(arc.indicatorCol, lift)
                rhs = addUp(rhs, lift)
            } else {
                addTerm(arc.indicatorCol, negate(lift))
            }
        }
        if (fits(rhs)) FlowCoverRow(rhs, global) else null
    }

    // Opens the inflows the LP favours until their capacity exceeds `rhs`, then drops the lightest ones it can
    // spare, so that every member's capacity is at least the excess.
    private fun minimalCover(rhs: N): List<Arc<N>>? = with(arithmetic) {
        val opened = ArrayList<Arc<N>>()
        var sumDown = zero
        var sumUp = zero
        for (arc in inflows.sortedByDescending { indicatorValue(it) }) {
            opened.add(arc)
            sumDown = addDown(sumDown, arc.cap)
            sumUp = addUp(sumUp, arc.cap)
            if (!fits(sumUp)) return null
            if (exceeds(sumDown, rhs)) break
        }
        if (!exceeds(sumDown, rhs)) return null
        val kept = ArrayList<Arc<N>>(opened.size)
        for (arc in opened.sortedWith { a, b -> compareCapacity(a.cap, b.cap) }) {
            val reduced = addDown(sumDown, negate(arc.cap))
            if (exceeds(reduced, rhs)) sumDown = reduced else kept.add(arc)
        }
        kept
    }

    private fun indicatorValue(arc: Arc<N>): Double {
        val value = primalOf(arc.indicatorCol)
        return if (arc.complemented) 1.0 - value else value
    }
}
