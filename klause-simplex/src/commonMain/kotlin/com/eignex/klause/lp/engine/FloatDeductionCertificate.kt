package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.numeric.floorDouble
import com.eignex.klause.util.numeric.toLongOrNull
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.negate
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLong
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.pow
import kotlin.math.round
import kotlin.math.sign

private const val QUOTIENT_BITS: Int = 60
private const val POW2_STEP: Int = 1000

// Past 2⁵³ widening rounds to nearest; a lower bound that grew in the conversion would be unsound.
@InternalKlauseApi
fun lowerBoundAsDouble(v: Long): Double = v.floorDouble()

// Positive integers only; null past the double range.
@InternalKlauseApi
fun quotientAbove(numerator: BigInt, denominator: BigInt): Double? {
    if (numerator.isZero()) return 0.0
    val shift = numerator.magnitudeBitLength() - denominator.magnitudeBitLength() - QUOTIENT_BITS
    val quotient = if (shift >= 0) numerator / (denominator shl shift) else (numerator shl -shift) / denominator
    // The floored quotient plus one bounds the true one; its double and every power-of-two step round up.
    var bound = (quotient + BIG_ONE).toDouble().nextUp()
    var exponent = shift
    while (exponent > 0) {
        val step = minOf(exponent, POW2_STEP)
        bound *= 2.0.pow(step)
        exponent -= step
    }
    while (exponent < 0) {
        val step = minOf(-exponent, POW2_STEP)
        bound = (bound / 2.0.pow(step)).nextUp()
        exponent += step
    }
    return bound.takeIf { it.isFinite() }
}

// A double at or above the magnitude, not always the closest one. Null past the double range.
@InternalKlauseApi
fun magnitudeAbove(value: BigFraction): Double? =
    quotientAbove(if (value.signum() < 0) value.num.negate() else value.num, value.den)

private const val NONE_CITED: Int = -1

// For `LpSolveContext.numericalDeductions`. L(y) = y·rhs + Σⱼ min_{[lⱼ,uⱼ]} dⱼ·zⱼ bounds the objective for any
// multipliers; summed in binary64, it is lowered by its rounding and a slack so float noise above an integer never
// rounds an integral bound up. A reduced cost beyond rounding prices and cites its minimizing side, storing a
// conservative lower bound on `|d_j| / scale` for reduced-cost fixing; one within rounding prices both and cites the
// finite ones. An open side is priced at the tightest single-row implied bound, citing that row and the sides it
// reads; a side no row bounds is accepted only when the reduced cost is zero without binary64 rounding. Reduced costs
// are in source units.
@InternalKlauseApi
class FloatDeductionCertificate private constructor(
    private val model: LpModel,
    private val duals: DoubleArray,
    private val dualScale: Double,
    private val reduced: DoubleArray,
    private val sides: ByteArray?,
    private val rows: BooleanArray?,
    val lowerBound: Double,
    val continuousLowerBound: Double,
    private val integralRows: Lazy<IntArray?>,
) : LpDeductionCertificate {
    fun multiplier(row: Int): Double {
        val w = duals[row]
        if (dualScale == 1.0 || w == 0.0) return w
        val mag = (abs(w) / dualScale).nextUp()
        return if (w < 0.0) -mag else mag
    }
    fun reducedCost(col: Int): Double = reduced[col]
    fun isIntegralObjective(): Boolean = integralRows.value != null
    val roundedLowerBound: Double
        get() = if (isIntegralObjective()) ceil(lowerBound).let { if (it == 0.0) 0.0 else it } else lowerBound

    override fun extraCitedSides(col: Int): Int =
        checkNotNull(sides) { "certificate citations were not retained" }[col].toInt()
    private val bound by lazy { checkNotNull(BigFraction.ofDouble(lowerBound)) }

    override fun belongsTo(model: LpModel, observer: LpSolveObserver?): Boolean = model === this.model
    override fun exactMultipliers(): List<BigFraction> = duals.indices.map(::exactMultiplier)
    override fun exactMultiplier(row: Int): BigFraction = if (dualScale == 1.0) {
        checkNotNull(BigFraction.ofDouble(duals[row]))
    } else {
        checkNotNull(BigFraction.ofDouble(duals[row])) * checkNotNull(BigFraction.ofDouble(dualScale)).reciprocal()
    }
    override fun exactReducedCost(col: Int): BigFraction = checkNotNull(BigFraction.ofDouble(reduced[col]))
    override fun exactObjectiveBound(): BigFraction = bound
    override fun integralObjectiveRows(): IntArray? = integralRows.value?.copyOf()
    override fun dualNonzeroRow(row: Int): Boolean =
        duals[row] != 0.0 || checkNotNull(rows) { "certificate citations were not retained" }[row]
    override fun reducedCostSign(col: Int): Int = sign(reduced[col]).toInt()
    override fun objectiveBoundCeil(extraConstant: Long): Long? {
        return addExactOrNull(ceil(lowerBound).toLongOrNull() ?: return null, extraConstant)
    }
    override fun improvingGapNonNegative(improvingMax: Long, sourceConstant: Long): Boolean =
        gap(improvingMax.toDouble(), sourceConstant) >= 0.0
    override fun rationalFixingWork(col: Int, cutoff: BigFraction): Long = 0L
    override fun permitsMovement(col: Int, steps: Long, cutoff: Long, sourceConstant: Long): Boolean =
        permitsMovementWithinGap(col, steps, gap(cutoff.toDouble(), sourceConstant))
    override fun permitsMovementWithin(col: Int, steps: Long, gap: BigFraction): Boolean =
        gap.signum() >= 0 && permitsMovementWithinGap(col, steps, gapUpperDouble(gap))
    override fun fixStepsForGap(col: Int, gap: BigFraction): Long? =
        if (gap.signum() < 0) null else steps(col, gapUpperDouble(gap))
    override fun fixStepsAtCutoff(col: Int, cutoff: BigFraction, sourceConstant: Long): Long? =
        steps(col, gap(cutoff.toDouble(), sourceConstant))
    override fun fixSteps(col: Int, improvingMax: Long, sourceConstant: Long): Long? =
        steps(col, gap(improvingMax.toDouble(), sourceConstant))

    // Widened by the rounding of the conversions and the subtraction, so a fixing never moves past the cutoff.
    private fun gap(cutoff: Double, sourceConstant: Long): Double {
        val constant = sourceConstant.toDouble()
        return cutoff - constant - lowerBound + 4 * UNIT_ROUNDOFF * (abs(cutoff) + abs(constant) + abs(lowerBound))
    }

    private fun gapUpperDouble(gap: BigFraction): Double =
        if (gap.isZero) 0.0 else magnitudeAbove(gap) ?: Double.POSITIVE_INFINITY

    private fun permitsMovementWithinGap(col: Int, steps: Long, gap: Double): Boolean {
        if (!(gap >= 0.0)) return false
        if (steps <= 0L) return true
        val lowerProduct = (abs(reduced[col]) * lowerBoundAsDouble(steps)).nextDown().coerceAtLeast(0.0)
        return lowerProduct <= gap
    }

    private fun steps(col: Int, gap: Double): Long? {
        val cost = abs(reduced[col])
        if (cost == 0.0 || !(gap >= 0.0)) return null
        return floor((gap / cost).nextUp()).toLongOrNull()
    }

    @InternalKlauseApi
    class ChildBounds(
        private val model: LpModel,
        private val meter: LpProjectionMeter,
        private val retainDeductions: Boolean = true,
        private val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    ) {
        private val entries = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n].toLong()

        // A row-implied interval for the parent holds in both restricted children.
        private val parentRows = lazy {
            if (retainDeductions) {
                meter.reserve(8L * entries + 8L * model.numVars + 12L * model.m,
                    24L * entries + 48L * model.numVars + 72L * model.m, matrix = false)
            } else {
                meter.reserve(7L * entries + 8L * model.numVars + 11L * model.m,
                    20L * entries + 48L * model.numVars + 48L * model.m, matrix = false)
            }
            RowView(FloatEvidenceModel(model), keepMembers = retainDeductions)
        }

        fun lowerBound(y: DoubleArray, side: FloatChildSide): Double? {
            if (model.exactState == null || !model.finiteExactInput() ||
                side.column !in 0 until model.n || !side.side.isFinite()
            ) return null
            val view = FloatEvidenceModel(model, side)
            if (view.lower(side.column) > view.upper(side.column)) return null
            if (retainDeductions) {
                meter.reserve(4L * entries + 12L * model.numVars + 8L * model.m,
                    64L * model.numVars + 24L * model.m, matrix = false)
            } else {
                meter.reserve(4L * entries + 10L * model.numVars + 8L * model.m,
                    55L * model.numVars + 15L * model.m, matrix = false)
            }
            val rows = lazy {
                meter.reserve(8L * entries + 4L * model.numVars + 4L * model.m,
                    16L * model.numVars + 24L * model.m, matrix = false)
                parentRows.value
            }
            return build(
                view, rows, y, arrayOf("INPUT"), retainReduced = retainDeductions, retainCitations = retainDeductions,
                feasibilityTolerance = feasibilityTolerance,
                onWork = { work -> meter.reserve(work, 0L, matrix = false) },
            ) { _, _, _, _, _, _, lowerBound, _ -> lowerBound }
        }
    }

    @InternalKlauseApi
    companion object {
        // Null when a reduced cost meets a side no row bounds without an exact binary64 zero residual.
        @Suppress("LongParameterList")
        fun of(
            model: LpModel,
            y: DoubleArray,
            observer: LpSolveObserver? = null,
            node: FloatNodeView? = null,
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
            cancellation: ExecutionControl = node?.cancellation ?: ExecutionControl.Never,
            onWork: ((Long) -> Unit)? = null,
            retainCitations: Boolean = node?.retainCitations ?: true,
            knownIntegralObjective: Boolean? = null,
        ): FloatDeductionCertificate? {
            val viewNode = node ?: FloatNodeView(
                model, cancellation, retainCitations = retainCitations, knownIntegralObjective = knownIntegralObjective,
            )
            val keepCitations = retainCitations && viewNode.retainCitations
            val timer = LpPhaseTimer(observer, LpSolvePhase.NODE_DEDUCTION)
            val declined = arrayOf("INPUT")
            var repairWork = 0L
            val chargeWork: (Long) -> Unit = { work ->
                if (work > 0L) {
                    repairWork += work
                    cancellation.charge(work)
                    onWork?.invoke(work)
                }
            }
            val certificate = if (viewNode.finite) {
                build(
                    viewNode.evidence, viewNode.rows, y, declined, retainReduced = true,
                    retainCitations = keepCitations,
                    feasibilityTolerance = feasibilityTolerance,
                    cancellation = cancellation,
                    onWork = chargeWork,
                ) { checkedModel, duals, dualScale, reduced, sides, citedRows, lowerBound, continuousBound ->
                    FloatDeductionCertificate(
                        checkedModel, duals, dualScale, checkNotNull(reduced), sides,
                        citedRows, lowerBound, continuousBound, viewNode.integralObjectiveRows,
                    )
                }
            } else null
            return certificate.also {
                timer.finish(if (it != null) "FLOAT_COMPLETE" else "FLOAT_${declined[0]}", work = repairWork)
            }
        }

        @Suppress("ReturnCount", "LongParameterList")
        private fun <T> build(
            view: FloatEvidenceModel, rows: Lazy<RowView>, y: DoubleArray, declined: Array<String>,
            retainReduced: Boolean,
            retainCitations: Boolean,
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
            cancellation: ExecutionControl = ExecutionControl.Never,
            onWork: ((Long) -> Unit)? = null,
            finish: (LpModel, DoubleArray, Double, DoubleArray?, ByteArray?, BooleanArray?, Double, Double) -> T,
        ): T? {
            val model = view.model
            if (y.size != model.m) return null
            val scale = view.scale
            if (!(scale > 0.0) || !scale.isFinite()) return null
            val duals = repairedDuals(view, y) ?: return null
            buildWithScale(
                view, rows, duals, 1.0, scale, declined, retainReduced, retainCitations, feasibilityTolerance, finish,
            )?.let { return it }
            if (declined[0] == "OPEN_SIDE_ROUNDING") {
                scaledWholeDuals(duals)?.let { (objectiveScale, wholeDuals) ->
                    repairedDuals(view, wholeDuals, objectiveScale)?.let { repairedWhole ->
                        buildWithScale(
                            view, rows, repairedWhole, objectiveScale, scale, declined, retainReduced, retainCitations,
                            feasibilityTolerance, finish,
                        )?.let { return it }
                    }
                }
            }
            if (declined[0] != "OPEN_SIDE_ROUNDING" && declined[0] != "OPEN_COLUMN") return null
            return buildWithNudgedOpenDuals(
                view, rows, duals, scale, declined, retainReduced, retainCitations, feasibilityTolerance,
                cancellation, onWork, finish,
            )
        }

        // Nudges dual multipliers within slack feasibility so one-sided open columns with near-zero or tiny
        // wrong-sign reduced costs sit strictly on their finite side, then re-certifies from scratch via
        // `buildWithScale` so soundness never depends on the nudge heuristic. A two-stage reverse-BFS (active rows
        // first, then inactive rows) orders one-sided open columns by acyclic escape distance to bounded columns so
        // a single reverse sweep settles arbitrary coupling depth in linear time while funded by the solve's work.
        @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
        private fun <T> buildWithNudgedOpenDuals(
            view: FloatEvidenceModel,
            rows: Lazy<RowView>,
            initialDuals: DoubleArray,
            scale: Double,
            declined: Array<String>,
            retainReduced: Boolean,
            retainCitations: Boolean,
            feasibilityTolerance: Double,
            cancellation: ExecutionControl,
            onWork: ((Long) -> Unit)?,
            finish: (LpModel, DoubleArray, Double, DoubleArray?, ByteArray?, BooleanArray?, Double, Double) -> T,
        ): T? {
            var work = 0L
            fun stopped(): Boolean {
                val spent = work
                work = 0L
                if (spent > 0L) onWork?.invoke(spent)
                if (cancellation()) {
                    declined[0] = "CANCELLED"
                    return true
                }
                return false
            }
            fun batchStopped(): Boolean = work >= FLOAT_DUAL_REPAIR_POLL_BATCH && stopped()
            if (stopped()) return null
            val n = view.n
            val m = view.m
            val colPtr = view.model.doubleView?.colPtr ?: view.model.csc.colPtr
            val openSide = ByteArray(n)
            val blocking = BooleanArray(n)
            val remPos = IntArray(m)
            val remNeg = IntArray(m)
            val rowDeg = IntArray(m)
            var anyFailing = false
            var totalOpenEntries = 0
            for (j in 0 until n) {
                work++
                val openBelow = !view.lower(j).isFinite()
                val openAbove = !view.upper(j).isFinite()
                if (openBelow || openAbove) {
                    if (openBelow && openAbove) {
                        openSide[j] = 2
                        blocking[j] = true
                    } else {
                        openSide[j] = if (openAbove) 1 else -1
                        work += (colPtr[j + 1] - colPtr[j]).toLong()
                        var d = 0.0
                        var error = 0.0
                        computeReducedCost(
                            view, initialDuals, j, trackUnderflow = true, objectiveScale = 1.0,
                        ) { rc, err ->
                            d = rc
                            error = err
                        }
                        if (!d.isFinite() || !error.isFinite()) return null
                        val target = maxOf(OPEN_COLUMN_NUDGE_FACTOR * error, OPEN_DUAL_MIN_TARGET)
                        val cap = openDualNudgeCap(feasibilityTolerance, target)
                        val safeMargin = if (openAbove) d - error else -d - error
                        blocking[j] = safeMargin <= cap
                        if (safeMargin <= 0.0) anyFailing = true
                    }
                    view.forEachInColumn(j) { row, a ->
                        work++
                        if (a == 0.0 || !a.isFinite()) return@forEachInColumn
                        if (openSide[j] == 1.toByte() || openSide[j] == (-1).toByte()) {
                            rowDeg[row]++
                            totalOpenEntries++
                        }
                        if (blocking[j]) {
                            if (openAbove) (if (a > 0.0) remPos else remNeg)[row]++
                            if (openBelow) (if (a < 0.0) remPos else remNeg)[row]++
                        }
                    }
                }
                if (batchStopped()) return null
            }
            if (stopped()) return null
            if (!anyFailing || totalOpenEntries == 0) return null
            val rowPtr = IntArray(m + 1)
            for (r in 0 until m) rowPtr[r + 1] = rowPtr[r] + rowDeg[r]
            val cursor = rowPtr.copyOf()
            val rowCols = IntArray(totalOpenEntries)
            val rowVals = DoubleArray(totalOpenEntries)
            for (j in 0 until n) {
                if (openSide[j] != 1.toByte() && openSide[j] != (-1).toByte()) continue
                view.forEachInColumn(j) { row, a ->
                    work++
                    if (a == 0.0 || !a.isFinite()) return@forEachInColumn
                    val pos = cursor[row]++
                    rowCols[pos] = j
                    rowVals[pos] = a
                }
                if (batchStopped()) return null
            }
            if (stopped()) return null

            fun rowAllowsDir(row: Int, posDir: Boolean): Boolean {
                val slack = n + row
                val slackCost = view.cost(slack)
                val y0 = initialDuals[row]
                return if (posDir) {
                    view.upper(slack) != Double.POSITIVE_INFINITY || y0 < slackCost
                } else {
                    view.lower(slack) != Double.NEGATIVE_INFINITY || y0 > slackCost
                }
            }

            val settled = BooleanArray(n) { !blocking[it] }
            val escapeRow = IntArray(n) { -1 }
            val escapeCoeff = DoubleArray(n)
            val escapeOrder = IntArray(n)
            var orderSize = 0
            val enqueued = BooleanArray(2 * m)
            val queue = IntArray(2 * m)
            var qHead = 0
            var qTail = 0

            fun enqueueIfReady(row: Int, posDir: Boolean, activeOnly: Boolean) {
                val slot = (row shl 1) or if (posDir) 1 else 0
                if (enqueued[slot]) return
                if ((if (posDir) remPos[row] else remNeg[row]) != 0) return
                if (!rowAllowsDir(row, posDir)) return
                if (activeOnly && initialDuals[row] == 0.0 && view.lower(n + row) != view.upper(n + row)) return
                enqueued[slot] = true
                queue[qTail++] = slot
            }

            fun drainQueue(activeOnly: Boolean): Boolean {
                while (qHead < qTail) {
                    val slot = queue[qHead++]
                    val row = slot ushr 1
                    val posDir = (slot and 1) != 0
                    for (p in rowPtr[row] until rowPtr[row + 1]) {
                        work++
                        val j = rowCols[p]
                        if (settled[j]) continue
                        val a = rowVals[p]
                        val openAbove = openSide[j] > 0
                        val helps = if (openAbove) posDir == (a < 0.0) else posDir == (a > 0.0)
                        if (!helps) continue
                        settled[j] = true
                        escapeRow[j] = row
                        escapeCoeff[j] = a
                        escapeOrder[orderSize++] = j
                        view.forEachInColumn(j) { r2, a2 ->
                            work++
                            if (a2 == 0.0 || !a2.isFinite()) return@forEachInColumn
                            val up = openAbove == (a2 > 0.0)
                            val remaining = if (up) remPos else remNeg
                            if (--remaining[r2] == 0) enqueueIfReady(r2, up, activeOnly)
                        }
                    }
                    if (batchStopped()) return false
                }
                return !stopped()
            }

            for (activeOnly in booleanArrayOf(true, false)) {
                for (row in 0 until m) {
                    work++
                    enqueueIfReady(row, false, activeOnly)
                    enqueueIfReady(row, true, activeOnly)
                    if (batchStopped()) return null
                }
                if (stopped()) return null
                if (!drainQueue(activeOnly)) return null
            }

            val nudged = initialDuals.copyOf()
            var changed = false
            for (idx in orderSize - 1 downTo 0) {
                val j = escapeOrder[idx]
                work += (colPtr[j + 1] - colPtr[j]).toLong() + 1L
                val openAbove = openSide[j] > 0
                var d = 0.0
                var error = 0.0
                computeReducedCost(view, nudged, j, trackUnderflow = true, objectiveScale = 1.0) { rc, err ->
                    d = rc
                    error = err
                }
                if (!d.isFinite() || !error.isFinite()) return null
                if ((openAbove && d > error) || (!openAbove && d < -error) ||
                    rows.value.impliedBy(j, lowSide = !openAbove) != null
                ) {
                    if (batchStopped()) return null
                    continue
                }
                val target = maxOf(OPEN_COLUMN_NUDGE_FACTOR * error, OPEN_DUAL_MIN_TARGET)
                val need = if (openAbove) target - d else target + d
                val maxNeed = openDualNudgeCap(feasibilityTolerance, target)
                if (!(need > 0.0) || !need.isFinite() || need > maxNeed) return null
                val wantYDotA = if (openAbove) -need else need
                val row = escapeRow[j]
                val a = escapeCoeff[j]
                val delta = wantYDotA / a
                val nextY = nudged[row] + delta
                if (!delta.isFinite() || !nextY.isFinite()) return null
                val slack = n + row
                val slackCost = view.cost(slack)
                val slackErr = 6.0 * UNIT_ROUNDOFF * (abs(slackCost) + abs(nextY)) + 6.0 * Double.MIN_VALUE
                val feasible = (
                    view.lower(slack) != Double.NEGATIVE_INFINITY ||
                        nextY == slackCost ||
                        nextY - slackCost > slackErr
                    ) && (
                    view.upper(slack) != Double.POSITIVE_INFINITY ||
                        nextY == slackCost ||
                        slackCost - nextY > slackErr
                    )
                if (!feasible) return null
                nudged[row] = nextY
                changed = true
                if (batchStopped()) return null
            }
            if (stopped()) return null
            if (!changed) return null
            return buildWithScale(
                view, rows, nudged, 1.0, scale, declined, retainReduced, retainCitations, feasibilityTolerance, finish,
            )
        }

        @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "LongParameterList")
        private fun <T> buildWithScale(
            view: FloatEvidenceModel, rows: Lazy<RowView>, duals: DoubleArray, objectiveScale: Double,
            scale: Double, declined: Array<String>, retainReduced: Boolean, retainCitations: Boolean,
            feasibilityTolerance: Double,
            finish: (LpModel, DoubleArray, Double, DoubleArray?, ByteArray?, BooleanArray?, Double, Double) -> T,
        ): T? {
            val model = view.model
            var value = objectiveScale * view.constant
            var magnitude = abs(value)
            for (i in 0 until view.m) {
                value += duals[i] * view.rhs(i)
                magnitude += abs(duals[i] * view.rhs(i))
            }
            var margin = 0.0
            val reduced = if (retainReduced) DoubleArray(view.numVars) else null
            val sides = if (retainCitations) ByteArray(view.numVars) else null
            val citedRows = if (retainCitations) BooleanArray(view.m) else null
            val cache = if (retainCitations) IntArray(2 * view.m) { NONE_CITED } else null
            var openSideArithmetic: ExactDoubleArithmetic? = null

            // An open side is priced at the tightest bound one row implies; that row and each side the implied bound
            // reads are cited.
            fun implied(j: Int, lowSide: Boolean): Double? {
                val implied = rows.value.impliedBy(j, lowSide) ?: return null
                if (citedRows != null && sides != null && cache != null) {
                    citedRows[implied.row] = true
                    rows.value.citeReads(implied, j, lowSide, cache) { column, side ->
                        sides[column] = (sides[column].toInt() or side).toByte()
                    }
                }
                return implied.value
            }
            for (j in 0 until view.numVars) {
                var d = 0.0
                var error = 0.0
                computeReducedCost(
                    view, duals, j, trackUnderflow = true, objectiveScale = objectiveScale,
                ) { rc, err ->
                    d = rc
                    error = err
                }
                if (!d.isFinite() || !error.isFinite()) {
                    declined[0] = "NONFINITE"
                    return null
                }
                val lower = view.lower(j)
                val upper = view.upper(j)
                if (abs(d) > error) {
                    val boxed = if (d > 0.0) lower else upper
                    declined[0] = if (j >= view.n) "OPEN_SLACK" else "OPEN_COLUMN"
                    val side = if (boxed.isFinite()) boxed else implied(j, d > 0.0) ?: return null
                    value += d * side
                    magnitude += abs(d * side)
                    margin += error * abs(side)
                    if (boxed.isFinite()) {
                        // Conservative lower bound on `|d_true| / (scale * objectiveScale)` for reduced-cost fixing.
                        val diff = (abs(d) - error).nextDown()
                        val safeMag = if (diff > 0.0) {
                            if (scale == 1.0 && objectiveScale == 1.0) {
                                diff
                            } else {
                                val denom = (scale.nextUp() * objectiveScale).nextUp()
                                if (denom.isFinite()) (diff / denom).nextDown().coerceAtLeast(0.0) else 0.0
                            }
                        } else {
                            0.0
                        }
                        if (safeMag > 0.0) {
                            reduced?.set(j, if (d > 0.0) safeMag else -safeMag)
                        } else if (sides != null) {
                            sides[j] = (sides[j].toInt() or if (d > 0.0) 1 else 2).toByte()
                        }
                    }
                    continue
                }
                // A sign within rounding prices both sides, and the finite box sides are cited. An unsupported open
                // side can only pass when the reduced cost is zero without binary64 rounding.
                val low = if (lower.isFinite()) lower else implied(j, true) ?: Double.NaN
                val high = if (upper.isFinite()) upper else implied(j, false) ?: Double.NaN
                if (low.isNaN() || high.isNaN()) {
                    val arith = openSideArithmetic ?: ExactDoubleArithmetic().also { openSideArithmetic = it }
                    if (view.residualIsZeroWithoutRounding(j, duals, arith, objectiveScale)) continue
                    declined[0] = "OPEN_SIDE_ROUNDING"
                    return null
                }
                margin += (abs(d) + error) * max(abs(low), abs(high))
                if (sides != null) sides[j] = (sides[j].toInt() or finiteSides(view, j)).toByte()
            }
            margin += (view.numVars + view.m + 4) * UNIT_ROUNDOFF * magnitude
            val scaledBound = value - margin
            val unscaled = if (objectiveScale == 1.0) scaledBound else (scaledBound / objectiveScale).nextDown()
            val source = model.objectiveD(unscaled)
            val continuousBound = source - 2 * UNIT_ROUNDOFF * abs(source)
            val lowerBound = continuousBound - integralObjectiveSlack(feasibilityTolerance) -
                integralObjectiveRelativeSlack(feasibilityTolerance) * abs(source)
            declined[0] = "NONFINITE"
            if (!lowerBound.isFinite()) return null
            return finish(model, duals, objectiveScale, reduced, sides, citedRows, lowerBound, continuousBound)
        }
    }
}

// The finite box sides of column `j`: bit 0 the lower, bit 1 the upper.
private fun finiteSides(view: FloatEvidenceModel, j: Int): Int =
    (if (view.lower(j).isFinite()) 1 else 0) or (if (view.upper(j).isFinite()) 2 else 0)

// Duals at noise level are dropped, and a one-sided slack's dual moves to its cost so the slack prices nothing:
// any multipliers bound the objective, and these keep the bound finite and the cited rows few.
private fun repairedDuals(view: FloatEvidenceModel, y: DoubleArray, objectiveScale: Double = 1.0): DoubleArray? {
    var largest = 0.0
    for (value in y) {
        if (!value.isFinite()) return null
        largest = max(largest, abs(value))
    }
    return DoubleArray(view.m) { i ->
        val slack = view.n + i
        val cost = objectiveScale * view.cost(slack)
        val dual = if (abs(y[i]) <= NEGLIGIBLE_DUAL * largest) 0.0 else y[i]
        val open = (view.lower(slack) == Double.NEGATIVE_INFINITY && dual < cost) ||
            (view.upper(slack) == Double.POSITIVE_INFINITY && dual > cost)
        if (open) cost else dual
    }
}

// Scales `duals` by `round(1 / smallest)` when that reciprocal is nearly whole, turning non-dyadic rational duals
// (such as `1/20`) into exact binary64 values that can cancel an open column's reduced cost without rounding.
@Suppress("ReturnCount")
private fun scaledWholeDuals(duals: DoubleArray): Pair<Double, DoubleArray>? {
    var smallest = Double.POSITIVE_INFINITY
    var largest = 0.0
    for (value in duals) {
        val mag = abs(value)
        if (!mag.isFinite()) return null
        if (mag > 0.0) {
            smallest = minOf(smallest, mag)
            largest = max(largest, mag)
        }
    }
    if (!smallest.isFinite() || largest == 0.0) return null
    val inverse = 1.0 / smallest
    val scale = round(inverse)
    if (!scale.isFinite() || !(scale > 1.0) || scale >= INTEGRAL_DOUBLE_LIMIT) return null
    if (abs(inverse - scale) > WHOLE_MULTIPLE_TOLERANCE * scale) return null
    if (!(largest * scale).isFinite()) return null
    val scaled = DoubleArray(duals.size) { i ->
        val product = duals[i] * scale
        val whole = round(product)
        when {
            duals[i] == 0.0 -> 0.0
            abs(product - whole) <= WHOLE_MULTIPLE_TOLERANCE * abs(product) -> if (whole == 0.0) 0.0 else whole
            else -> product
        }
    }
    return scale to scaled
}

// Column j's reduced cost under `y`, with the rounding its summation can carry.
private inline fun computeReducedCost(
    view: FloatEvidenceModel,
    y: DoubleArray,
    j: Int,
    trackUnderflow: Boolean = false,
    objectiveScale: Double = 1.0,
    accept: (Double, Double) -> Unit,
) {
    var d = objectiveScale * view.cost(j)
    var magnitude = abs(d)
    var terms = 1
    if (j >= view.n) {
        d -= y[j - view.n]
        magnitude += abs(y[j - view.n])
        terms++
    } else {
        view.forEachInColumn(j) { row, a ->
            val dual = y[row]
            if (dual == 0.0) return@forEachInColumn
            val prod = dual * a
            d -= prod
            magnitude += abs(prod)
            terms++
        }
    }
    val operations = terms + 4.0
    val underflow = if (trackUnderflow) operations * Double.MIN_VALUE else 0.0
    accept(d, operations * UNIT_ROUNDOFF * magnitude + underflow)
}
