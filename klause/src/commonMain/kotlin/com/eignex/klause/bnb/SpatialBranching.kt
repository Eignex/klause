package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.toLongOrNull
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor

// Half the Long range, which keeps both sides of a split representable.
private const val MAX_INTEGER_PIVOT = 4611686018427387904.0
private val EXACT_HALF = BigFraction.ofLong(2L).reciprocal()

// The largest value of the lower child, or null when no Long split leaves both children smaller than [box].
internal fun integerSplit(box: RealBox, pivot: Double): Long? {
    if (!pivot.isFinite() || abs(pivot) >= MAX_INTEGER_PIVOT) return null
    val below = floor(pivot).toLong()
    return below.takeIf { it.toDouble() < box.upper && (it + 1L).toDouble() > box.lower }
}

internal class SpatialBranching(
    private val graph: SpatialExpressionGraph,
    private val config: SpatialBnbConfig,
    private val driver: BnbNodeLpDriver,
    private val nodeBoxes: Array<RealBox>,
    private val nodeExactBoxes: Array<ExactBox>,
    private val probeColumnObbt: (Int, ExecutionControl) -> List<BnbBoundChange>?,
) {
    private val numericalMode = config.numericalMode
    var pseudocosts: PseudocostStore? = null
    var spatialSplits: Long = 0L
        private set

    fun fallbackBranch(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbBranch? {
        // First check unfixed discrete columns.
        for (col in 0 until graph.numColumns) {
            val kind = graph.columns[col].kind
            if (kind == BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            val p = result.primal.getOrElse(col) { 0.0 }
            if (!box.isBounded) {
                val fl = openIntegerSplit(col, box, p) ?: continue
                return integerSplitBranch(node, col, fl + 0.5, fl, BnbBranchSource.FALLBACK)
            }
            if (box.upper - box.lower >= 1.0 - config.integralityTolerance) {
                val mid = boundedIntegerSplit(col, box, box.midpoint()) ?: continue
                return integerSplitBranch(node, col, mid + 0.5, mid, BnbBranchSource.FALLBACK)
            }
        }
        // Otherwise split any splittable nonlinear real argument (never purely linear real columns).
        return findAnySplittableNonlinearBranch(node, result.primal)
    }

    private fun splitInteger(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        downEstimate: Double,
        upEstimate: Double,
        preferUpper: Boolean,
    ): List<BnbBranchChild> = integerBranchChildren(
        column = column,
        floorValue = floorValue,
        fraction = (value - floorValue.toDouble()).coerceIn(0.0, 1.0),
        preferUpper = preferUpper,
        downState = node.adapterState,
        upState = node.adapterState,
        downEstimate = downEstimate,
        upEstimate = upEstimate,
        dualBoundCap = node.dualBoundCap,
    )

    fun integerSplitBranch(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        source: BnbBranchSource,
    ) = BnbBranch(
        children = splitInteger(node, column, value, floorValue, node.dualBound, node.dualBound, preferUpper = false),
        source = source,
        column = column,
    )

    data class OpViolation(
        val opIndex: Int,
        val violation: Double,
        val scale: Double,
        val normalizedViolation: Double,
    )

    fun violationTolerance(scale: Double): Double =
        if (numericalMode) spatialViolationTolerance(config.feasibilityTolerance) * maxOf(1.0, scale) else 0.0

    fun findWorstNonlinearViolation(primal: DoubleArray, stop: ExecutionControl): OpViolation? {
        if (primal.size < graph.numColumns) return null
        var best: OpViolation? = null
        for ((idx, op) in graph.ops.withIndex()) {
            val argBoxes = List(op.arguments.size) { k ->
                val v = primal[op.arguments[k]]
                if (v.isFinite()) RealBox.point(v) else nodeBoxes[op.arguments[k]]
            }
            val img = NonlinearFunctionTable.forwardNumerical(op.operator, argBoxes) { stop.charge(1L) }
            val y = primal[op.result]
            val viol = when {
                !y.isFinite() -> Double.POSITIVE_INFINITY
                img.isEmpty -> Double.POSITIVE_INFINITY
                y < img.lower -> img.lower - y
                y > img.upper -> y - img.upper
                else -> 0.0
            }
            if (viol <= 0.0) continue
            val quotientScale = if (op.quotientDivisorArg >= 0) {
                val divMag = abs(primal[op.quotientDivisorColumn])
                if (divMag > 0.0 && divMag < 1.0) divMag else 1.0
            } else {
                1.0
            }
            val effViol = viol / quotientScale
            val imgMag = if (img.lower.isFinite()) abs(img.lower) else 0.0
            val scale = maxOf(1.0, abs(y) / quotientScale, imgMag / quotientScale)
            val norm = effViol / scale
            if (best == null || norm > best.normalizedViolation) {
                best = OpViolation(idx, effViol, scale, norm)
            }
        }
        return best
    }

    fun isColumnBounded(col: Int): Boolean =
        if (numericalMode) nodeBoxes[col].isBounded else nodeExactBoxes[col].isBounded

    private fun exactBoundedWidth(col: Int): BigFraction? {
        val exBox = nodeExactBoxes[col]
        val lo = exBox.lower
        val hi = exBox.upper
        return if (lo != null && hi != null && lo < hi) hi - lo else null
    }

    // The bounded real column worth splitting most among `column(0 until count)`, or -1. `onOpen` takes each real
    // column whose box is unbounded.
    private inline fun widestRealColumn(
        count: Int,
        column: (Int) -> Int,
        primal: DoubleArray,
        onOpen: (Int) -> Unit,
    ): Int {
        var bestCol = -1
        var bestScore = -1.0
        var bestWidth: BigFraction? = null
        for (index in 0 until count) {
            val col = column(index)
            if (!graph.isNonlinearArgument[col] || graph.columns[col].kind != BnbColumnKind.REAL) continue
            if (!isColumnBounded(col)) {
                onOpen(col)
            } else if (numericalMode) {
                val score = boundedSplitScore(col, primal)
                if (score > bestScore) {
                    bestScore = score
                    bestCol = col
                }
            } else {
                val width = exactBoundedWidth(col) ?: continue
                if (bestWidth == null || width > bestWidth) {
                    bestWidth = width
                    bestCol = col
                }
            }
        }
        return bestCol
    }

    // NaN, which beats no score, when the box is too narrow to split.
    private fun boundedSplitScore(column: Int, primal: DoubleArray): Double {
        val box = nodeBoxes[column]
        val w = box.width
        if (w.isFinite() && w <= config.minBoxWidth(box.lower, box.upper)) return Double.NaN
        val pivot = chooseBoundedSplitPoint(box, primal.getOrElse(column) { box.midpoint() }) ?: return Double.NaN
        val ps = pseudocosts ?: return w
        val frac = boxFraction(box, pivot)
        return ps.score(ps.estimatedDownGain(column, frac), ps.estimatedUpGain(column, frac)) * w
    }

    private fun selectRealColumn(arguments: IntArray, primal: DoubleArray): Int {
        return widestRealColumn(arguments.size, { arguments[it] }, primal) { open -> return open }
    }

    fun buildSpatialBranchForViolation(
        node: BnbNode,
        violation: OpViolation,
        primal: DoubleArray,
        stop: ExecutionControl,
    ): BnbBranch? {
        val op = graph.ops[violation.opIndex]
        val bestCol = selectRealColumn(op.arguments, primal)
        return when {
            bestCol < 0 -> buildIntegerOperandSplitBranch(node, op, primal)
            isColumnBounded(bestCol) -> splitBoundedRealColumn(node, bestCol, primal)
            else -> {
                val obbt = probeColumnObbt(bestCol, stop)
                when {
                    obbt == null -> buildInfeasibleObbtBranch(bestCol)
                    obbt.isNotEmpty() -> tightenedBranch(node, obbt, bestCol)
                    else -> splitOpenRealColumn(node, bestCol, primal)
                }
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun buildIntegerOperandSplitBranch(node: BnbNode, op: SpatialOpNode, primal: DoubleArray): BnbBranch? {
        var bestCol = -1
        var bestSplit = 0L
        var bestWidth = -1.0
        for (arg in op.arguments) {
            if (graph.columns[arg].kind != BnbColumnKind.INTEGER) continue
            val b = nodeBoxes[arg]
            val p = primal.getOrElse(arg) { 0.0 }
            if (!b.isBounded) {
                val fl = openIntegerSplit(arg, b, p) ?: continue
                return integerSplitBranch(node, arg, fl + 0.5, fl, BnbBranchSource.ADAPTER)
            }
            val fl = boundedIntegerSplit(arg, b, p) ?: continue
            val w = b.width
            if (w >= 1.0 - config.integralityTolerance && w > bestWidth) {
                bestWidth = w
                bestCol = arg
                bestSplit = fl
            }
        }
        if (bestCol < 0) return null
        return integerSplitBranch(node, bestCol, bestSplit + 0.5, bestSplit, BnbBranchSource.ADAPTER)
    }

    private fun toIntegerBound(value: BigFraction, upper: Boolean, strict: Boolean): BigFraction {
        if (strict && value.isInteger) {
            return if (upper) value - BigFraction.ONE else value + BigFraction.ONE
        }
        val snapped = if (!value.isInteger && numericalMode) {
            val d = value.toDouble()
            if (d.isFinite() && abs(d) < MAX_EXACT_INTEGER_DOUBLE) {
                val rounded = if (upper) {
                    floor(d + config.integralityTolerance)
                } else {
                    ceil(d - config.integralityTolerance)
                }
                BigFraction.ofDouble(rounded)
            } else {
                null
            }
        } else {
            null
        }
        return snapped ?: if (upper) value.floor() else value.ceil()
    }

    @Suppress("CyclomaticComplexMethod")
    private fun exactIntegerBounds(col: Int): Pair<BigFraction?, BigFraction?> {
        val lpBounds = driver.solver.state.model.column(col).bounds
        val exBox = nodeExactBoxes[col]
        var lo: BigFraction? = null
        var hi: BigFraction? = null
        fun tightenLower(value: BigFraction, strict: Boolean = false) {
            val bound = toIntegerBound(value, upper = false, strict = strict)
            val prev = lo
            if (prev == null || bound > prev) lo = bound
        }
        fun tightenUpper(value: BigFraction, strict: Boolean = false) {
            val bound = toIntegerBound(value, upper = true, strict = strict)
            val prev = hi
            if (prev == null || bound < prev) hi = bound
        }
        exBox.lower?.let { tightenLower(it) }
        exBox.upper?.let { tightenUpper(it) }
        lpBounds.lower?.let { tightenLower(it.number.value, it.strict) }
        lpBounds.upper?.let { tightenUpper(it.number.value, it.strict) }
        if (numericalMode) {
            val box = nodeBoxes[col]
            if (box.lower.isFinite()) {
                BigFraction.ofDouble(ceil(box.lower - config.integralityTolerance))?.let { tightenLower(it) }
            }
            if (box.upper.isFinite()) {
                BigFraction.ofDouble(floor(box.upper + config.integralityTolerance))?.let { tightenUpper(it) }
            }
        }
        if (graph.columns[col].kind == BnbColumnKind.BOOLEAN) {
            val prevLo = lo
            if (prevLo == null || prevLo < BigFraction.ZERO) lo = BigFraction.ZERO
            val prevHi = hi
            if (prevHi == null || prevHi > BigFraction.ONE) hi = BigFraction.ONE
        }
        return lo to hi
    }

    private fun boundedIntegerSplit(col: Int, box: RealBox, primalValue: Double): Long? {
        val (loExact, hiExact) = exactIntegerBounds(col)
        return boundedIntegerSplit(loExact, hiExact, box, primalValue)
    }

    @Suppress("ReturnCount")
    private fun boundedIntegerSplit(
        loExact: BigFraction?,
        hiExact: BigFraction?,
        box: RealBox,
        primalValue: Double,
    ): Long? {
        if (loExact != null && hiExact != null && loExact >= hiExact) return null
        val lo = loExact?.ceilLongOrNull()
        val hi = hiExact?.floorLongOrNull()
        if (lo != null && hi != null) {
            if (lo >= hi) return null
            val mid = (lo shr 1) + (hi shr 1) + (lo and hi and 1L)
            return floor(primalValue).toLongOrNull()?.takeIf { it in lo until hi } ?: mid
        }
        return integerSplit(box, primalValue)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
            ?: integerSplit(box, box.midpoint())?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
            ?: integerSplit(box, 0.0)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
    }

    @Suppress("ReturnCount")
    fun openIntegerSplit(col: Int, box: RealBox, primalValue: Double): Long? {
        val (loExact, hiExact) = exactIntegerBounds(col)
        if (loExact != null && hiExact != null) {
            return boundedIntegerSplit(loExact, hiExact, box, primalValue)
        }
        val pivot = chooseOpenSplitPoint(box, primalValue)
        if (pivot != null) {
            integerSplit(box, pivot)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }?.let { return it }
        }
        if (fitsExactIntegerSplit(0L, loExact, hiExact)) return 0L
        if (loExact != null && hiExact == null) {
            val loLong = loExact.ceilLongOrNull() ?: return null
            if (loLong < Long.MAX_VALUE) return loLong
        }
        if (hiExact != null && loExact == null) {
            val hiLong = hiExact.floorLongOrNull() ?: return null
            if (hiLong > Long.MIN_VALUE) return hiLong - 1L
        }
        return null
    }

    private fun fitsExactIntegerSplit(candidate: Long, loExact: BigFraction?, hiExact: BigFraction?): Boolean {
        if (candidate == Long.MAX_VALUE) return false
        val big = BigFraction.ofLong(candidate)
        return (loExact == null || big >= loExact) && (hiExact == null || big < hiExact)
    }

    fun findAnySplittableNonlinearBranch(node: BnbNode, primal: DoubleArray): BnbBranch? {
        val bestCol = widestRealColumn(graph.numColumns, { it }, primal) { open ->
            splitOpenRealColumn(node, open, primal)?.let { return it }
        }
        return if (bestCol >= 0) splitBoundedRealColumn(node, bestCol, primal) else null
    }

    private fun splitBoundedRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? =
        if (numericalMode) {
            val box = nodeBoxes[col]
            chooseBoundedSplitPoint(box, primal.getOrElse(col) { box.midpoint() })
                ?.let { pivot -> buildRealSplitBranch(node, col, pivot, primal.getOrElse(col) { pivot }) }
        } else {
            splitBoundedExactRealColumn(node, col, primal)
        }

    private fun splitBoundedExactRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
        val exBox = nodeExactBoxes[col]
        val lo = exBox.lower
        val hi = exBox.upper
        if (lo == null || hi == null || lo >= hi) return null
        val mid = (lo + hi) * EXACT_HALF
        val midDouble = mid.toDouble()
        return buildExactRealSplitBranch(
            node, col, mid, preferLeft = primal.getOrElse(col) { midDouble } <= midDouble,
        )
    }

    fun splitOpenRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
        val lpValue = primal.getOrElse(col) { 0.0 }
        if (numericalMode) {
            return chooseOpenSplitPoint(nodeBoxes[col], lpValue)?.let { buildRealSplitBranch(node, col, it, lpValue) }
        }
        val exBox = nodeExactBoxes[col]
        val candidate = chooseOpenSplitPoint(nodeBoxes[col], lpValue)
            ?.let { BigFraction.ofDouble(it) }
            ?.takeIf { (exBox.lower == null || it > exBox.lower) && (exBox.upper == null || it < exBox.upper) }
            ?: chooseExactOpenSplitPoint(exBox)
        return candidate?.let { buildExactRealSplitBranch(node, col, it, preferLeft = lpValue <= it.toDouble()) }
    }

    private fun chooseExactOpenSplitPoint(box: ExactBox): BigFraction? {
        val lo = box.lower
        val hi = box.upper
        return when {
            lo == null && hi == null -> BigFraction.ZERO
            lo == null && hi != null -> if (hi.signum() > 0) {
                BigFraction.ZERO
            } else {
                val neg = hi.negated()
                hi - if (neg > BigFraction.ONE) neg else BigFraction.ONE
            }
            lo != null && hi == null -> if (lo.signum() < 0) {
                BigFraction.ZERO
            } else {
                lo + if (lo > BigFraction.ONE) lo else BigFraction.ONE
            }
            else -> null
        }
    }

    private fun boxFraction(box: RealBox, pivot: Double): Double {
        if (!box.isBounded || !pivot.isFinite()) return 0.5
        val w = box.width
        val raw = if (w.isFinite()) {
            if (w > 0.0) (pivot - box.lower) / w else Double.NaN
        } else {
            val halfW = box.upper * 0.5 - box.lower * 0.5
            if (halfW.isFinite() && halfW > 0.0) (pivot * 0.5 - box.lower * 0.5) / halfW else Double.NaN
        }
        return if (raw.isFinite()) raw.coerceIn(0.1, 0.9) else 0.5
    }

    @Suppress("ReturnCount")
    private fun chooseBoundedSplitPoint(box: RealBox, lpPoint: Double): Double? {
        if (!box.isBounded) return null
        val lo = box.lower
        val hi = box.upper
        val w = hi - lo
        if (w.isFinite() && w <= config.minBoxWidth(lo, hi)) return null
        val mid = box.midpoint()
        val split = if (lpPoint.isFinite() && lpPoint > lo && lpPoint < hi) {
            val margin = if (w.isFinite()) 0.15 * w else 0.30 * (hi * 0.5 - lo * 0.5)
            val clamped = lpPoint.coerceIn(lo + margin, hi - margin)
            0.5 * mid + 0.5 * clamped
        } else {
            mid
        }
        val safe = if (split.isFinite() && split > lo && split < hi) split else mid
        return if (safe.isFinite() && safe > lo && safe < hi) safe else null
    }

    private fun chooseOpenSplitPoint(box: RealBox, lpPoint: Double): Double? {
        val lo = box.lower
        val hi = box.upper
        val loMargin = if (lo.isFinite()) {
            maxOf(SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN, SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN * abs(lo))
        } else {
            0.0
        }
        val hiMargin = if (hi.isFinite()) {
            maxOf(SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN, SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN * abs(hi))
        } else {
            0.0
        }
        val lpInterior = lpPoint.isFinite() &&
            (!lo.isFinite() || lpPoint >= lo + loMargin) &&
            (!hi.isFinite() || lpPoint <= hi - hiMargin)
        val near = lpPoint.coerceIn(-SPATIAL_OPEN_SPLIT_MAX_PIVOT, SPATIAL_OPEN_SPLIT_MAX_PIVOT)
        val candidate = when {
            lpInterior && near > lo && near < hi -> near
            !lo.isFinite() && !hi.isFinite() -> 0.0
            !lo.isFinite() -> if (hi > 0.0) 0.0 else hi - maxOf(1.0, abs(hi))
            !hi.isFinite() -> if (lo < 0.0) 0.0 else lo + maxOf(1.0, abs(lo))
            else -> box.midpoint()
        }
        return candidate.takeIf { it.isFinite() && it > lo && it < hi }
    }

    private fun buildRealSplitBranch(node: BnbNode, column: Int, pivot: Double, lpValue: Double): BnbBranch? {
        val exactPivot = BigFraction.ofDouble(pivot) ?: return null
        return buildExactRealSplitBranch(node, column, exactPivot, preferLeft = lpValue <= pivot)
    }

    private fun buildExactRealSplitBranch(
        node: BnbNode,
        column: Int,
        exactPivot: BigFraction,
        preferLeft: Boolean,
    ): BnbBranch {
        val box = nodeBoxes[column]
        val pivotDouble = exactPivot.toDouble()
        val fraction = boxFraction(box, pivotDouble)
        val ps = pseudocosts
        val baseBound = node.dualBound
        val downEst = if (ps != null && baseBound.isFinite()) {
            baseBound + ps.estimatedDownGain(column, fraction)
        } else {
            Double.NaN
        }
        val upEst = if (ps != null && baseBound.isFinite()) {
            baseBound + ps.estimatedUpGain(column, fraction)
        } else {
            Double.NaN
        }
        fun child(upper: Boolean) = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper, exactPivot)),
            adapterState = node.adapterState,
            preferred = upper == preferLeft,
            branchColumn = column,
            branchUpper = upper,
            branchFraction = fraction,
            estimatedBound = if (upper) downEst else upEst,
            dualBoundCap = node.dualBoundCap,
        )
        spatialSplits++
        return BnbBranch(
            children = listOf(child(upper = true), child(upper = false)),
            source = BnbBranchSource.ADAPTER,
            column = column,
        )
    }

    fun tightenedBranch(node: BnbNode, changes: List<BnbBoundChange>, column: Int = -1) = BnbBranch(
        children = listOf(
            BnbBranchChild(
                boundChanges = changes,
                adapterState = node.adapterState,
                preferred = true,
                dualBoundCap = node.dualBoundCap,
            ),
        ),
        source = BnbBranchSource.ADAPTER,
        column = column,
    )

    fun buildInfeasibleObbtBranch(col: Int): BnbBranch {
        val contradictory = listOf(
            BnbBoundChange(col, upper = false, 1L),
            BnbBoundChange(col, upper = true, 0L),
        )
        return BnbBranch(
            children = listOf(BnbBranchChild(boundChanges = contradictory, preferred = true)),
            source = BnbBranchSource.ADAPTER,
            column = col,
        )
    }

    fun findUnfixedGuardedActivatorBranch(node: BnbNode, primal: DoubleArray): BnbBranch? {
        if (graph.guardedRows.isEmpty()) return null
        for (g in graph.guardedRows) {
            val col = g.activatorColumn
            val box = nodeBoxes[col]
            if (box.lower < 0.5 && box.upper > 0.5) {
                val preferTrue = primal.getOrElse(col) { 0.5 } >= 0.5
                val children = splitInteger(node, col, value = 0.5, floorValue = 0L,
                    downEstimate = Double.NaN, upEstimate = Double.NaN, preferUpper = preferTrue)
                return BnbBranch(children, BnbBranchSource.ADAPTER, col)
            }
        }
        return null
    }
}
