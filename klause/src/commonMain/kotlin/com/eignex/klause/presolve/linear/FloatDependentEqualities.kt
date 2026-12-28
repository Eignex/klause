package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.ir.linearRows
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.fitsPresolveWork
import com.eignex.klause.util.CountBuckets
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.klause.util.NO_SCALING_MIN_MAGNITUDE
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.isExactDouble
import com.eignex.klause.util.isPowerOfTwo
import com.eignex.klause.util.powerOfTwo
import com.eignex.klause.util.productTail
import com.eignex.klause.util.roundedBinaryLog
import com.eignex.klause.util.sumTail
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.toDouble
import kotlin.math.abs

internal class FloatDependentResult(
    val droppedSlots: IntArrayList = IntArrayList(),
    val infeasible: Boolean = false,
    val interrupted: Boolean = false,
)

// Pure binary64 sparse Markowitz elimination with threshold pivoting for unconditional equalities in numerical mode.
// Tracks per-row power-of-two rescaling, rounding error, cancelled-term activity, and combined source slack so rows
// whose residual stays within their own slack are dropped, rows violating the combined slack refute the model, and
// ambiguous or ill-conditioned rows stay in the matrix for the LP solver.
internal object FloatDependentEqualities {
    private const val PIVOT_THRESHOLD = 0.1
    private const val MARKOWITZ_SEARCH_LIMIT = 8
    private const val CONVERSION_EPS = 4.0 * UNIT_ROUNDOFF
    private const val STEP_EPS = 8.0 * UNIT_ROUNDOFF
    private const val CANCEL_EPS = 16.0 * UNIT_ROUNDOFF
    private const val MAX_COEFF_ERR = 1e-10
    private const val MAX_DROPPED_COEFF = 1e-12
    private const val MAX_MULTIPLIER_NORM = 1e4
    private const val MIN_NORMAL_SCALE = 1e-250
    private const val MAX_NORMAL_SCALE = 1e250
    private const val FLOAT_ROW_READ_WEIGHT = 4L
    private const val FLOAT_ELIM_WORK_WEIGHT = 4L
    private const val MIN_NORMAL_EXP = -1022
    private const val MAX_NORMAL_EXP = 1023

    fun isUnconditionalNumericalEquality(row: MatrixRow): Boolean {
        if (!row.isUnconditional || row.excluded || row.lowerStrict || row.upperStrict) return false
        return row.lowerDivisor == row.upperDivisor && row.isPoint
    }

    fun findDependentAndRefute(
        matrix: PresolveMatrix,
        skipSlots: Bits?,
        scan: PresolveScan,
    ): FloatDependentResult {
        val columns = matrix.columns
        val colMap = MutableIntIntMap()
        val colRefs = IntArrayList()
        val rows = ArrayList<FloatEquality>()
        val constantDrops = IntArrayList()
        var hasFloatTarget = false

        fun colIndex(ref: Int): Int {
            val existing = colMap.getOrDefault(ref, -1)
            if (existing >= 0) return existing
            val next = colRefs.size
            colRefs.add(ref)
            colMap.put(ref, next)
            return next
        }

        fun addNormalizedRow(
            raw: ExtractedFloatRow,
            droppableSlot: Int,
            rowRelaxed: Boolean,
        ): Boolean {
            if (!scan.fitsPresolveWork(saturatedMul(FLOAT_ROW_READ_WEIGHT, raw.refs.size.toLong()))) return false
            var origMaxAbs = 0.0
            for (k in raw.vals.indices) {
                val a = abs(raw.vals[k])
                if (!a.isFinite() || a == 0.0) return true
                if (a > origMaxAbs) origMaxAbs = a
            }
            if (!origMaxAbs.isFinite() || origMaxAbs < MIN_NORMAL_SCALE || origMaxAbs > MAX_NORMAL_SCALE) return true
            if (!raw.bound.isFinite()) return true

            val binLog = roundedBinaryLog(origMaxAbs)
            val exp = -binLog
            if (exp !in MIN_NORMAL_EXP..MAX_NORMAL_EXP) return true
            val initScale = powerOfTwo(exp)
            val normBound = raw.bound * initScale
            if (!normBound.isFinite()) return true

            val n = raw.refs.size
            val cols = IntArray(n)
            val normVals = DoubleArray(n)
            for (k in 0 until n) {
                val nv = raw.vals[k] * initScale
                if (!nv.isFinite() || nv == 0.0) return true
                cols[k] = colIndex(raw.refs[k])
                normVals[k] = nv
            }
            // Sort by dense column index for O(nnz) merge and binary search.
            sortRowInPlace(cols, normVals)

            val normMaxAbs = origMaxAbs * initScale
            val inNoScaleWindow = origMaxAbs in NO_SCALING_MIN_MAGNITUDE..NO_SCALING_MAX_MAGNITUDE
            val dropMinScale = if (inNoScaleWindow) minOf(1.0, initScale) else 1.0
            val refuteMaxScale = if (inNoScaleWindow) maxOf(1.0, initScale) else 1.0
            val absTol = columns.absTolerance
            val relTol = columns.relTolerance

            val dropSlack = if (!rowRelaxed) {
                0.0
            } else {
                0.5 * maxOf(absTol * dropMinScale, relTol * abs(normBound))
            }
            val refuteSlack = if (!rowRelaxed) {
                0.0
            } else if (relTol == 0.0) {
                absTol * refuteMaxScale
            } else {
                var maxAct = 0.0
                for (k in 0 until n) {
                    val vBound = columns.maxMagnitude(colRefs[cols[k]])
                    if (!vBound.isFinite()) {
                        maxAct = Double.POSITIVE_INFINITY
                        break
                    }
                    maxAct += abs(normVals[k]) * vBound
                    if (!maxAct.isFinite()) {
                        maxAct = Double.POSITIVE_INFINITY
                        break
                    }
                }
                if (maxAct.isFinite()) {
                    maxOf(absTol * refuteMaxScale, relTol * maxOf(abs(normBound), maxAct))
                } else {
                    Double.POSITIVE_INFINITY
                }
            }

            var coeffErr = if (raw.roundedCoeffs) CONVERSION_EPS * normMaxAbs else 0.0
            val rhsErr = (if (raw.roundedBound) CONVERSION_EPS * abs(normBound) else 0.0) + raw.extraRhsErr * initScale
            var droppedCoeff = raw.droppedCoeffNorm * initScale
            var droppedAct = raw.droppedActivity * initScale
            if (raw.roundedCoeffs) {
                for (k in 0 until n) {
                    val termErr = CONVERSION_EPS * abs(normVals[k])
                    droppedCoeff += termErr
                    droppedAct = plusDropped(droppedAct, termErr, columns.maxMagnitude(colRefs[cols[k]]))
                }
                if (!coeffErr.isFinite()) coeffErr = Double.POSITIVE_INFINITY
            }
            if (!droppedAct.isFinite() || !droppedCoeff.isFinite() || droppedCoeff > MAX_DROPPED_COEFF ||
                !rhsErr.isFinite()
            ) {
                return true
            }

            rows.add(
                FloatEquality(
                    cols, normVals, normBound, normMaxAbs, origMaxAbs, dropSlack, refuteSlack,
                    coeffErr, rhsErr, droppedCoeff, droppedAct, droppableSlot,
                ),
            )
            return true
        }

        // A row with no terms left refutes the model beyond its slack, and well inside it the row is dropped.
        fun refutesConstantRow(raw: ExtractedFloatRow, droppableSlot: Int): Boolean {
            val slack = columns.rowSlack(raw.bound, 0.0)
            val mag = abs(raw.bound)
            val bErr = raw.extraRhsErr + if (raw.roundedBound) CONVERSION_EPS * mag else 0.0
            val measured = raw.droppedCoeffNorm <= MAX_DROPPED_COEFF &&
                raw.droppedActivity.isFinite() && bErr.isFinite()
            if (!measured) return false
            if (mag + bErr + raw.droppedActivity <= 0.5 * slack) {
                if (droppableSlot >= 0) constantDrops.add(droppableSlot)
                return false
            }
            return mag - bErr - raw.droppedActivity > slack
        }

        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (skipSlots != null && skipSlots[slot]) continue
            if (scan.poll()) return FloatDependentResult(interrupted = true)
            val mRow = matrix.rowOrNull(slot)
            if (mRow != null) {
                if (!isUnconditionalNumericalEquality(mRow)) continue
                scan.charge(FLOAT_ROW_READ_WEIGHT)
                if (scan.poll()) return FloatDependentResult(interrupted = true)
                val rowRelaxed = columns.semantics.relaxesRows(mRow.realCount)
                val isFloatTarget = rowRelaxed || mRow is MatrixRow.DoubleRow || mRow.lowerDivisor != BIG_ONE
                if (isFloatTarget) hasFloatTarget = true
                val raw = extractMatrixRow(mRow, matrix.originOrNull(slot), columns, scan)
                if (scan.stopped || scan.poll()) return FloatDependentResult(interrupted = true)
                if (raw == null) continue
                if (raw.refs.isEmpty()) {
                    if (!isFloatTarget) continue
                    if (refutesConstantRow(raw, slot)) return FloatDependentResult(infeasible = true)
                    continue
                }
                val isPartition = raw.bound != 0.0 &&
                    raw.refs.indices.all { raw.vals[it] == raw.bound && columns.isIntWithinUnit(raw.refs[it]) }
                if (!addNormalizedRow(raw, if (isFloatTarget && !isPartition) slot else -1, rowRelaxed)) {
                    return FloatDependentResult(interrupted = true)
                }
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                for (declared in factor.impliedLinearRows) {
                    if (scan.poll()) return FloatDependentResult(interrupted = true)
                    if (!declared.isUnconditionalEquality) continue
                    val isFloatTarget = columns.semantics.relaxesRows(0) ||
                        declared.constants !is IntegralConstants ||
                        (0 until declared.size).any { Term.isReal(declared.ref(it)) }
                    if (isFloatTarget) hasFloatTarget = true
                    val raw = extractLinearRow(declared, columns, scan)
                    if (scan.stopped || scan.poll()) return FloatDependentResult(interrupted = true)
                    if (raw == null) continue
                    if (raw.refs.isEmpty()) {
                        if (!isFloatTarget) continue
                        if (refutesConstantRow(raw, droppableSlot = -1)) return FloatDependentResult(infeasible = true)
                        continue
                    }
                    var realCount = 0
                    for (r in raw.refs) if (Term.isReal(r)) realCount++
                    val rowRelaxed = columns.semantics.relaxesRows(realCount)
                    if (!addNormalizedRow(raw, droppableSlot = -1, rowRelaxed)) {
                        return FloatDependentResult(interrupted = true)
                    }
                }
            }
        }

        if (scan.stopped || scan.poll()) return FloatDependentResult(interrupted = true)
        if (!hasFloatTarget || rows.size < 2) return FloatDependentResult(constantDrops)

        val colMaxAbsVar = DoubleArray(colRefs.size) { columns.maxMagnitude(colRefs[it]) }
        val result = SparseFloatEliminator(colMaxAbsVar, rows.toTypedArray(), scan).run()
        if (result.interrupted || result.infeasible) return result
        for (k in 0 until constantDrops.size) result.droppedSlots.add(constantDrops[k])
        return result
    }

    // A row of the elimination with entries scaled by [rescale] beyond its first normalization, and the bounds on its
    // accumulated rounding error, dropped terms and combined source slack.
    private class FloatEquality(
        var cols: IntArray,
        var vals: DoubleArray,
        var rhs: Double,
        var maxAbs: Double,
        val origMaxAbs: Double,
        val dropSlack: Double,
        var combSlack: Double,
        var coeffErr: Double,
        var rhsErr: Double,
        var droppedCoeffNorm: Double,
        var droppedActivity: Double,
        val droppableSlot: Int,
    ) {
        var isActive = true
        var rescale = 1.0
        var combNorm = 1.0
        val isDroppable: Boolean get() = droppableSlot >= 0
    }

    private class ExtractedFloatRow(
        val refs: IntArray,
        val vals: DoubleArray,
        val bound: Double,
        val roundedCoeffs: Boolean,
        val roundedBound: Boolean,
        val droppedCoeffNorm: Double = 0.0,
        val droppedActivity: Double = 0.0,
        val extraRhsErr: Double = 0.0,
    )

    private fun extractMatrixRow(
        row: MatrixRow,
        origin: Factor?,
        columns: MatrixColumns,
        scan: PresolveScan,
    ): ExtractedFloatRow? {
        val n = row.size
        val work = saturatedMul(FLOAT_ROW_READ_WEIGHT, n.toLong())
        if (!scan.spend(work)) return null
        return when (row) {
            is MatrixRow.DoubleRow -> {
                val floatOrigin = (origin as? Linear)?.storage as? LinearStorage.Float64
                if (floatOrigin != null &&
                    (floatOrigin.discreteCoefficients.sourceSize > floatOrigin.discreteCoefficients.size ||
                        floatOrigin.realCoefficients.sourceSize > floatOrigin.realCoefficients.size)
                ) {
                    val single = origin.linearRows.singleOrNull() ?: return null
                    return extractLinearRow(single, columns, scan)
                }
                if (!row.lower.isFinite()) return null
                for (k in 0 until n) if (!row.coeffs[k].isFinite()) return null
                ExtractedFloatRow(
                    refs = row.refs,
                    vals = row.coeffs,
                    bound = row.lower,
                    roundedCoeffs = false,
                    roundedBound = false,
                )
            }
            is MatrixRow.LongRow -> extractIntegralRow(
                row,
                row.lower.toDouble(),
                roundedCoeffs = !row.coeffs.all { it.isExactDouble() },
                roundedBound = !row.lower.isExactDouble(),
            ) { row.coeffs[it].toDouble() }
            is MatrixRow.WideRow -> extractIntegralRow(
                row, (row.lower ?: return null).toDouble(), roundedCoeffs = true, roundedBound = true,
            ) { row.coeffs[it].toDouble() }
        }
    }

    private inline fun extractIntegralRow(
        row: MatrixRow,
        lower: Double,
        roundedCoeffs: Boolean,
        roundedBound: Boolean,
        coefficient: (Int) -> Double,
    ): ExtractedFloatRow? {
        val div = row.lowerDivisor.toDouble()
        if (!div.isFinite() || div <= 0.0) return null
        val unitDiv = row.lowerDivisor == BIG_ONE
        val bound = if (unitDiv) lower else lower / div
        if (!bound.isFinite()) return null
        val vals = DoubleArray(row.size) { k ->
            val v = if (unitDiv) coefficient(k) else coefficient(k) / div
            if (!v.isFinite()) return null
            v
        }
        return ExtractedFloatRow(row.refs, vals, bound, !unitDiv || roundedCoeffs, !unitDiv || roundedBound)
    }

    private fun extractLinearRow(
        row: LinearRow,
        columns: MatrixColumns,
        scan: PresolveScan,
    ): ExtractedFloatRow? {
        val constants = row.constants
        val sourceSize = (constants as? RealConstants)?.sourceSize ?: row.size
        val work = saturatedMul(FLOAT_ROW_READ_WEIGHT, sourceSize.toLong() + 1L)
        if (!scan.spend(work)) return null

        val rawBound = when (constants) {
            is IntegralConstants -> constants.exactBound.toDouble()
            is RealConstants -> constants.bound
        }
        if (!rawBound.isFinite()) return null
        var roundedBound = constants is IntegralConstants
        var roundedCoeffs = constants is IntegralConstants

        val merged = MutableIntDoubleMap()
        val absSums = MutableIntDoubleMap()
        val termErrs = MutableIntDoubleMap()
        val orderedRefs = IntArrayList()
        var shift = 0.0
        var shiftErr = 0.0

        fun addContribution(rawRef: Int, rawCoeff: Double): Boolean {
            if (!rawCoeff.isFinite()) return false
            if (rawCoeff == 0.0) return true
            val ref: Int
            val coeff: Double
            if (Term.isBool(rawRef) && !Lit.isPositive(Term.lit(rawRef))) {
                ref = Term.ofLit(Lit.make(Lit.variable(Term.lit(rawRef)), true))
                coeff = -rawCoeff
                val nextShift = shift + rawCoeff
                shiftErr += abs(sumTail(shift, rawCoeff, nextShift))
                shift = nextShift
                roundedBound = true
            } else {
                ref = rawRef
                coeff = rawCoeff
            }
            if (!merged.containsKey(ref)) {
                orderedRefs.add(ref)
                merged.put(ref, coeff)
                absSums.put(ref, abs(coeff))
                termErrs.put(ref, 0.0)
            } else {
                val old = merged.getOrDefault(ref, 0.0)
                val sum = old + coeff
                merged.put(ref, sum)
                absSums.put(ref, absSums.getOrDefault(ref, 0.0) + abs(coeff))
                termErrs.put(ref, termErrs.getOrDefault(ref, 0.0) + abs(sumTail(old, coeff, sum)))
                roundedCoeffs = true
            }
            return true
        }

        var polls = 0
        for (k in 0 until row.size) {
            val rawRef = row.ref(k)
            when (constants) {
                is IntegralConstants -> {
                    if ((polls++ and 63) == 0 && scan.poll()) return null
                    if (!addContribution(rawRef, constants.exactCoeff(k).toDouble())) return null
                }
                is RealConstants -> {
                    constants.forEachSource(k) { coefficient ->
                        if ((polls++ and 63) == 0 && scan.poll()) return null
                        if (!addContribution(rawRef, coefficient)) return null
                    }
                }
            }
        }
        val bound = rawBound - shift
        val boundBv = bound - rawBound
        val boundErr = shiftErr + abs((rawBound - (bound - boundBv)) + (-shift - boundBv))
        if (!bound.isFinite() || !boundErr.isFinite()) return null

        val outRefs = IntArray(orderedRefs.size)
        val outVals = DoubleArray(orderedRefs.size)
        var outSize = 0
        var droppedCoeff = 0.0
        var droppedAct = 0.0
        for (k in 0 until orderedRefs.size) {
            val ref = orderedRefs[k]
            val sum = merged.getOrDefault(ref, 0.0)
            val sumAbs = absSums.getOrDefault(ref, 0.0)
            val err = termErrs.getOrDefault(ref, 0.0)
            if (!sum.isFinite() || !err.isFinite()) return null
            if (err > 0.0) {
                droppedCoeff += err
                droppedAct = plusDropped(droppedAct, err, columns.maxMagnitude(ref))
            }
            if (sum == 0.0) continue
            if (abs(sum) <= maxOf(err, CANCEL_EPS * sumAbs) && abs(sum) < sumAbs) {
                droppedCoeff += abs(sum)
                droppedAct = plusDropped(droppedAct, abs(sum), columns.maxMagnitude(ref))
                continue
            }
            outRefs[outSize] = ref
            outVals[outSize] = sum
            outSize++
        }
        return ExtractedFloatRow(
            refs = if (outSize == outRefs.size) outRefs else outRefs.copyOf(outSize),
            vals = if (outSize == outVals.size) outVals else outVals.copyOf(outSize),
            bound = bound,
            roundedCoeffs = roundedCoeffs,
            roundedBound = roundedBound,
            droppedCoeffNorm = droppedCoeff,
            droppedActivity = droppedAct,
            extraRhsErr = boundErr,
        )
    }

    private fun sortRowInPlace(cols: IntArray, vals: DoubleArray) {
        var sorted = true
        for (k in 1 until cols.size) {
            if (cols[k - 1] > cols[k]) {
                sorted = false
                break
            }
        }
        if (sorted) return
        val order = argsortBy(cols.size) { a, b -> cols[a].compareTo(cols[b]) }
        val tmpCols = cols.copyOf()
        val tmpVals = vals.copyOf()
        for (k in order.indices) {
            cols[k] = tmpCols[order[k]]
            vals[k] = tmpVals[order[k]]
        }
    }

    private fun plusDropped(activity: Double, factor: Double, bound: Double): Double =
        if (activity.isFinite() && bound.isFinite()) activity + factor * bound else Double.POSITIVE_INFINITY

    private fun sumErrorBound(a: Double, b: Double, sum: Double): Double {
        val error = abs(sumTail(a, b, sum))
        return if (error.isNaN()) Double.POSITIVE_INFINITY else error
    }

    // Exact magnitude of `a * b - fl(a * b)` where the product splits, or a conservative upper bound outside it.
    private fun prodErrorBound(a: Double, b: Double, product: Double): Double {
        if (a == 0.0 || b == 0.0) return 0.0
        if (!product.isFinite()) return Double.POSITIVE_INFINITY
        if (a.isPowerOfTwo() || b.isPowerOfTwo()) {
            return if (abs(product) >= MIN_NORMAL) 0.0 else Double.MIN_VALUE
        }
        val error = abs(productTail(a, b, product))
        return if (error.isNaN()) 2.0 * UNIT_ROUNDOFF * abs(product) + Double.MIN_VALUE else error
    }

    // Upper bound on `|valQC - mult * pivVal|` for the eliminated pivot column.
    private fun divResidualBound(valQC: Double, pivVal: Double, mult: Double): Double {
        val prod = mult * pivVal
        val pErr = prodErrorBound(mult, pivVal, prod)
        val diff = valQC - prod
        val sErr = sumErrorBound(valQC, -prod, diff)
        val total = abs(diff) + pErr + sErr
        return if (total.isFinite()) total else Double.POSITIVE_INFINITY
    }

    private class SparseFloatEliminator(
        private val colMaxAbsVar: DoubleArray,
        private val rows: Array<FloatEquality>,
        private val scan: PresolveScan,
    ) {
        private val numCols = colMaxAbsVar.size
        private val numRows = rows.size
        private val colActive = BooleanArray(numCols) { true }
        private val colCount = IntArray(numCols)
        private val colRows = Array(numCols) { IntArrayList() }

        // Rows of two or more columns by degree. No bucket below minRowDegree or above maxRowDegree holds one.
        private val rowBuckets = CountBuckets(numRows, maxCount = numCols)
        private var minRowDegree = Int.MAX_VALUE
        private var maxRowDegree = 0

        private val singletonCols = IntArrayDeque()
        private val nonDroppableSingletons = IntArrayDeque()
        private val droppableSingletons = IntArrayDeque()

        private val rowVisited = IntArray(numRows)
        private var visitStamp = 0

        // The merged row under construction.
        private var scratchCols = IntArray(maxOf(16, rows.maxOf { it.cols.size } + 1))
        private var scratchVals = DoubleArray(scratchCols.size)
        private var scratchSize = 0
        private var scratchMaxAbs = 0.0
        private val removedCols = IntArrayList()
        private val fillCols = IntArrayList()

        private val droppedSlots = IntArrayList()

        private fun append(col: Int, value: Double) {
            if (scratchSize == scratchCols.size) {
                val next = minOf(numCols + 1, scratchSize * 2)
                scratchCols = scratchCols.copyOf(next)
                scratchVals = scratchVals.copyOf(next)
            }
            scratchCols[scratchSize] = col
            scratchVals[scratchSize] = value
            scratchSize++
            val magnitude = abs(value)
            if (magnitude > scratchMaxAbs) scratchMaxAbs = magnitude
        }

        fun run(): FloatDependentResult {
            val initNonDropSingletons = IntArrayList()
            val initDropSingletons = IntArrayList()
            for (r in 0 until numRows) {
                val row = rows[r]
                for (c in row.cols) {
                    colRows[c].add(r)
                    colCount[c]++
                }
                if (row.cols.size == 1) {
                    if (row.isDroppable) initDropSingletons.add(r) else initNonDropSingletons.add(r)
                }
            }
            for (r in numRows - 1 downTo 0) {
                val deg = rows[r].cols.size
                if (deg >= 2) bucketInsert(r, deg)
            }
            enqueueSortedSingletons(initNonDropSingletons, nonDroppableSingletons)
            enqueueSortedSingletons(initDropSingletons, droppableSingletons)
            for (c in 0 until numCols) {
                if (colCount[c] == 1) singletonCols.addLast(c)
            }

            while (true) {
                if (scan.poll()) return FloatDependentResult(interrupted = true)
                if (peelSingletonColumns()) continue
                val singletonRow = popSingletonRow()
                if (singletonRow >= 0) {
                    val row = rows[singletonRow]
                    eliminatePivot(singletonRow, row.cols[0], row.vals[0])?.let { return it }
                    continue
                }
                val (p, c) = selectMarkowitzPivot() ?: break
                eliminatePivot(p, c, rows[p].vals[rows[p].cols.binarySearchInt(c)])?.let { return it }
            }
            return FloatDependentResult(droppedSlots)
        }

        private fun enqueueSortedSingletons(singletons: IntArrayList, target: IntArrayDeque) {
            val order = argsortBy(singletons.size) { a, b ->
                val ra = singletons[a]
                val rb = singletons[b]
                val cmp = rows[rb].origMaxAbs.compareTo(rows[ra].origMaxAbs)
                if (cmp != 0) cmp else ra.compareTo(rb)
            }
            for (k in order) target.addLast(singletons[k])
        }

        private fun peelSingletonColumns(): Boolean {
            var peeled = false
            while (singletonCols.isNotEmpty()) {
                val c = singletonCols.removeFirst()
                if (!colActive[c] || colCount[c] != 1) continue
                val p = findSoleActiveRow(c)
                if (p < 0) {
                    colActive[c] = false
                    continue
                }
                commitPivot(p, c)
                peeled = true
                if (scan.poll()) return true
            }
            return peeled
        }

        private fun findSoleActiveRow(c: Int): Int {
            val list = colRows[c]
            for (k in 0 until list.size) {
                val r = list[k]
                if (rows[r].isActive && rows[r].cols.binarySearchInt(c) >= 0) return r
            }
            return -1
        }

        private fun popSingletonRow(): Int {
            while (true) {
                val r = when {
                    nonDroppableSingletons.isNotEmpty() -> nonDroppableSingletons.removeFirst()
                    droppableSingletons.isNotEmpty() -> droppableSingletons.removeFirst()
                    else -> return -1
                }
                if (rows[r].isActive && rows[r].cols.size == 1) return r
            }
        }

        private fun selectMarkowitzPivot(): Pair<Int, Int>? {
            while (minRowDegree <= maxRowDegree && rowBuckets.first(minRowDegree) < 0) {
                minRowDegree++
            }
            if (minRowDegree > maxRowDegree) return null

            var bestP = -1
            var bestC = -1
            var bestScore = Long.MAX_VALUE
            var bestDroppable = true
            var bestPow2 = false
            var bestOrigMax = -1.0
            var inspected = 0
            var d = minRowDegree
            while (d <= maxRowDegree && inspected < MARKOWITZ_SEARCH_LIMIT) {
                var r = rowBuckets.first(d)
                while (r >= 0 && inspected < MARKOWITZ_SEARCH_LIMIT) {
                    inspected++
                    val row = rows[r]
                    val cols = row.cols
                    val vals = row.vals
                    val threshold = PIVOT_THRESHOLD * row.maxAbs
                    var candC = -1
                    var candColCount = Int.MAX_VALUE
                    var candPow2 = false
                    var candAbs = -1.0
                    for (k in cols.indices) {
                        val av = abs(vals[k])
                        if (av < threshold) continue
                        val c = cols[k]
                        val cc = colCount[c]
                        val pow2 = av.isPowerOfTwo()
                        if (cc < candColCount ||
                            (cc == candColCount && pow2 && !candPow2) ||
                            (cc == candColCount && pow2 == candPow2 && av > candAbs)
                        ) {
                            candColCount = cc
                            candPow2 = pow2
                            candAbs = av
                            candC = c
                        }
                    }
                    if (candC >= 0) {
                        val score = (cols.size - 1L) * (candColCount - 1L)
                        val droppable = row.isDroppable
                        val origMax = row.origMaxAbs
                        val better = bestP < 0 ||
                            score < bestScore ||
                            (score == bestScore && !droppable && bestDroppable) ||
                            (score == bestScore && droppable == bestDroppable && candPow2 && !bestPow2) ||
                            (score == bestScore && droppable == bestDroppable && candPow2 == bestPow2 &&
                                (origMax > bestOrigMax || (origMax == bestOrigMax && r < bestP)))
                        if (better) {
                            bestP = r
                            bestC = candC
                            bestScore = score
                            bestDroppable = droppable
                            bestPow2 = candPow2
                            bestOrigMax = origMax
                        }
                    }
                    r = rowBuckets.next(r)
                }
                if (bestP >= 0 && bestScore <= (d - 1L) * (d - 1L)) break
                d++
            }
            return if (bestP >= 0) bestP to bestC else null
        }

        private fun commitPivot(p: Int, c: Int) {
            colActive[c] = false
            retireRow(p)
        }

        private fun retireRow(q: Int) {
            val row = rows[q]
            if (!row.isActive) return
            row.isActive = false
            rowBuckets.remove(q)
            for (col in row.cols) releaseColumn(col)
        }

        // A row stops using [col].
        private fun releaseColumn(col: Int) {
            colCount[col]--
            if (colActive[col] && colCount[col] == 1) singletonCols.addLast(col)
        }

        // Null unless the elimination ends here, on a contradiction or on cancellation.
        private fun eliminatePivot(p: Int, c: Int, pivVal: Double): FloatDependentResult? {
            commitPivot(p, c)
            val pivot = rows[p]
            val pCols = pivot.cols
            val pVals = pivot.vals

            val stamp = ++visitStamp
            val list = colRows[c]
            for (idx in 0 until list.size) {
                val q = list[idx]
                val row = rows[q]
                if (!row.isActive || rowVisited[q] == stamp) continue
                rowVisited[q] = stamp
                val qCols = row.cols
                val posC = qCols.binarySearchInt(c)
                if (posC < 0) continue

                val qVals = row.vals
                val mult = qVals[posC] / pivVal
                if (!mult.isFinite()) {
                    retireRow(q)
                    continue
                }
                val elimWork = saturatedMul(FLOAT_ELIM_WORK_WEIGHT, qCols.size.toLong() + pCols.size)
                if (!scan.fitsPresolveWork(elimWork)) return FloatDependentResult(interrupted = true)
                scan.charge(elimWork)
                if (scan.poll()) return FloatDependentResult(interrupted = true)

                val absMult = abs(mult)
                val nextCombNorm = row.combNorm + absMult * pivot.combNorm
                if (!nextCombNorm.isFinite() || nextCombNorm > MAX_MULTIPLIER_NORM * row.rescale) {
                    retireRow(q)
                    continue
                }

                val nextCoeffErr = row.coeffErr + absMult * pivot.coeffErr +
                    STEP_EPS * (row.maxAbs + absMult * pivot.maxAbs)
                val rhsProd = mult * pivot.rhs
                val nextRhs = row.rhs - rhsProd
                if (!nextRhs.isFinite() || !nextCoeffErr.isFinite()) {
                    retireRow(q)
                    continue
                }
                val nextRhsErr = row.rhsErr + absMult * pivot.rhsErr +
                    prodErrorBound(mult, pivot.rhs, rhsProd) + sumErrorBound(row.rhs, -rhsProd, nextRhs)
                if (!nextRhsErr.isFinite()) {
                    retireRow(q)
                    continue
                }
                val nextCombSlack = row.combSlack + absMult * pivot.combSlack
                var nextDroppedCoeff = row.droppedCoeffNorm + absMult * pivot.droppedCoeffNorm
                var nextDroppedAct = plusDropped(row.droppedActivity, absMult, pivot.droppedActivity)

                fun recordCoeffError(col: Int, errMag: Double) {
                    if (errMag == 0.0) return
                    nextDroppedCoeff += errMag
                    nextDroppedAct = plusDropped(nextDroppedAct, errMag, colMaxAbsVar[col])
                }

                removedCols.clear()
                fillCols.clear()
                var iq = 0
                var ip = 0
                scratchSize = 0
                scratchMaxAbs = 0.0
                var abortRow = false

                while (iq < qCols.size || ip < pCols.size) {
                    val colQ = if (iq < qCols.size) qCols[iq] else Int.MAX_VALUE
                    val colP = if (ip < pCols.size) pCols[ip] else Int.MAX_VALUE
                    when {
                        colQ == colP -> {
                            if (colQ == c) {
                                removedCols.add(c)
                                recordCoeffError(c, divResidualBound(qVals[iq], pivVal, mult))
                            } else {
                                val oldQ = qVals[iq]
                                val termP = mult * pVals[ip]
                                val v = oldQ - termP
                                if (!v.isFinite()) {
                                    abortRow = true
                                    break
                                }
                                val roundErr = prodErrorBound(mult, pVals[ip], termP) + sumErrorBound(oldQ, -termP, v)
                                recordCoeffError(colQ, roundErr)
                                val cancelTol = maxOf(nextCoeffErr, CANCEL_EPS * maxOf(abs(oldQ), abs(termP)))
                                if (abs(v) <= cancelTol) {
                                    removedCols.add(colQ)
                                    recordCoeffError(colQ, abs(v))
                                } else {
                                    append(colQ, v)
                                }
                            }
                            iq++
                            ip++
                        }
                        colQ < colP -> {
                            append(colQ, qVals[iq])
                            iq++
                        }
                        else -> {
                            val v = -mult * pVals[ip]
                            if (!v.isFinite()) {
                                abortRow = true
                                break
                            }
                            recordCoeffError(colP, prodErrorBound(-mult, pVals[ip], v))
                            if (v != 0.0) {
                                append(colP, v)
                                fillCols.add(colP)
                            }
                            ip++
                        }
                    }
                }

                if (abortRow) {
                    retireRow(q)
                    continue
                }

                val outSize = scratchSize
                val newMaxAbs = scratchMaxAbs
                if (outSize == 0) {
                    retireRow(q)
                    if (nextCoeffErr > MAX_COEFF_ERR * maxOf(1.0, row.maxAbs)) continue
                    val scale = row.rescale
                    val dropCoeff = nextDroppedCoeff / scale
                    if (!dropCoeff.isFinite() || dropCoeff > MAX_DROPPED_COEFF) continue
                    val residual = abs(nextRhs) / scale
                    val rErr = nextRhsErr / scale
                    val dropAct = nextDroppedAct / scale
                    val refuteSlack = nextCombSlack / scale
                    if (row.isDroppable && dropAct.isFinite() && residual + rErr + dropAct <= row.dropSlack) {
                        droppedSlots.add(row.droppableSlot)
                    } else if (refuteSlack.isFinite() && dropAct.isFinite() &&
                        residual - rErr - dropAct > refuteSlack
                    ) {
                        return FloatDependentResult(infeasible = true)
                    }
                    continue
                }

                if (!scan.fitsPresolveWork(saturatedMul(FLOAT_ELIM_WORK_WEIGHT, outSize.toLong()))) {
                    return FloatDependentResult(interrupted = true)
                }

                var rescaleFactor = 1.0
                if (newMaxAbs < 0.5 || newMaxAbs > 2.0) {
                    if (newMaxAbs < MIN_NORMAL_SCALE || newMaxAbs > MAX_NORMAL_SCALE) {
                        retireRow(q)
                        continue
                    }
                    val shift = -roundedBinaryLog(newMaxAbs)
                    if (shift != 0) {
                        if (shift !in MIN_NORMAL_EXP..MAX_NORMAL_EXP) {
                            retireRow(q)
                            continue
                        }
                        rescaleFactor = powerOfTwo(shift)
                    }
                }

                val scaledRescale = row.rescale * rescaleFactor
                val scaledCoeffErr = nextCoeffErr * rescaleFactor
                val scaledRhsErr = nextRhsErr * rescaleFactor
                val scaledCombNorm = nextCombNorm * rescaleFactor
                val scaledRhs = nextRhs * rescaleFactor
                val scaledDroppedAct = nextDroppedAct * rescaleFactor
                if (!scaledRescale.isFinite() || scaledRescale <= 0.0 ||
                    !scaledRhs.isFinite() || !scaledCoeffErr.isFinite() || !scaledRhsErr.isFinite() ||
                    scaledCoeffErr > MAX_COEFF_ERR ||
                    !scaledDroppedAct.isFinite() ||
                    !scaledCombNorm.isFinite() || scaledCombNorm > MAX_MULTIPLIER_NORM * scaledRescale
                ) {
                    retireRow(q)
                    continue
                }

                val newCols = IntArray(outSize)
                val newVals = DoubleArray(outSize)
                for (k in 0 until outSize) {
                    newCols[k] = scratchCols[k]
                    val sv = scratchVals[k] * rescaleFactor
                    if (!sv.isFinite() || sv == 0.0) {
                        abortRow = true
                        break
                    }
                    newVals[k] = sv
                }
                if (abortRow) {
                    retireRow(q)
                    continue
                }

                // Commit column counts and row state.
                for (k in 0 until removedCols.size) {
                    releaseColumn(removedCols[k])
                }
                for (k in 0 until fillCols.size) {
                    val col = fillCols[k]
                    colRows[col].add(q)
                    colCount[col]++
                }
                rowBuckets.remove(q)
                row.cols = newCols
                row.vals = newVals
                row.rhs = scaledRhs
                row.maxAbs = newMaxAbs * rescaleFactor
                row.rescale = scaledRescale
                row.coeffErr = scaledCoeffErr
                row.rhsErr = scaledRhsErr
                row.combSlack = nextCombSlack * rescaleFactor
                row.combNorm = scaledCombNorm
                row.droppedCoeffNorm = nextDroppedCoeff * rescaleFactor
                row.droppedActivity = scaledDroppedAct
                if (outSize == 1) {
                    (if (row.isDroppable) droppableSingletons else nonDroppableSingletons).addLast(q)
                } else {
                    bucketInsert(q, outSize)
                }
            }
            return null
        }

        private fun bucketInsert(r: Int, deg: Int) {
            rowBuckets.move(r, deg)
            if (deg < minRowDegree) minRowDegree = deg
            if (deg > maxRowDegree) maxRowDegree = deg
        }
    }
}
