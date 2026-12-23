package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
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
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.klause.util.NO_SCALING_MIN_MAGNITUDE
import com.eignex.klause.util.roundedBinaryLog
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.toDouble
import kotlin.math.abs

internal class FloatDependentResult(
    val droppedSlots: IntArrayList,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

// Pure binary64 sparse Markowitz elimination with threshold pivoting for unconditional equalities in numerical mode.
// Tracks per-row power-of-two rescaling, rounding error, cancelled-term activity, and combined source slack so rows
// whose residual stays within their own slack are dropped, rows violating the combined slack refute the model, and
// ambiguous or ill-conditioned rows stay in the matrix for the LP solver.
internal object FloatDependentEqualities {
    private const val MAX_ROW_ENTRIES = 4096
    private const val MAX_TOTAL_ENTRIES = 262144
    private const val PIVOT_THRESHOLD = 0.1
    private const val MARKOWITZ_SEARCH_LIMIT = 8
    private const val MACHINE_EPS = 1.1102230246251565e-16
    private const val CONVERSION_EPS = 4.0 * MACHINE_EPS
    private const val STEP_EPS = 8.0 * MACHINE_EPS
    private const val CANCEL_EPS = 16.0 * MACHINE_EPS
    private const val MAX_COEFF_ERR = 1e-10
    private const val MAX_DROPPED_COEFF = 1e-12
    private const val MAX_MULTIPLIER_NORM = 1e4
    private const val MIN_NORMAL_SCALE = 1e-250
    private const val MAX_NORMAL_SCALE = 1e250
    private const val FLOAT_ROW_READ_WEIGHT = 4L
    private const val FLOAT_ELIM_WORK_WEIGHT = 4L
    private const val EXPONENT_BIAS = 1023L
    private const val SIGNIFICAND_BITS = 52
    private const val MIN_NORMAL_EXP = -1022
    private const val MAX_NORMAL_EXP = 1023
    private const val DEKKER_SPLIT = 134217729.0
    private const val DEKKER_MIN = 1e-130
    private const val DEKKER_MAX = 1e140
    private const val MIN_NORMAL_MAG = 2.2250738585072014e-308
    private const val SIGNIFICAND_MASK = 0x000F_FFFF_FFFF_FFFFL

    fun isUnconditionalNumericalEquality(row: MatrixRow): Boolean = when (row) {
        is MatrixRow.LongRow -> row.isUnconditional && !row.excluded &&
            row.hasLower && row.hasUpper && row.lower == row.upper &&
            !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == row.upperDivisor
        is MatrixRow.WideRow -> row.isUnconditional && !row.excluded &&
            row.lower != null && row.upper != null && row.lower == row.upper &&
            !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == row.upperDivisor
        is MatrixRow.DoubleRow -> row.isUnconditional && !row.excluded &&
            row.lower.isFinite() && row.upper.isFinite() && row.lower == row.upper &&
            !row.lowerStrict && !row.upperStrict
    }

    fun findDependentAndRefute(
        matrix: PresolveMatrix,
        skipSlots: Bits?,
        scan: PresolveScan,
    ): FloatDependentResult {
        val columns = matrix.columns
        val colMap = MutableIntIntMap()
        val colRefs = IntArrayList()
        val rowColsList = ArrayList<IntArray>()
        val rowValsList = ArrayList<DoubleArray>()
        val rowRhsList = ArrayList<Double>()
        val rowMaxAbsList = ArrayList<Double>()
        val rowOrigMaxAbsList = ArrayList<Double>()
        val rowDropSlackList = ArrayList<Double>()
        val rowRefuteSlackList = ArrayList<Double>()
        val rowCoeffErrList = ArrayList<Double>()
        val rowRhsErrList = ArrayList<Double>()
        val rowDroppedCoeffList = ArrayList<Double>()
        val rowDroppedActList = ArrayList<Double>()
        val droppableSlotOf = IntArrayList()
        val constantDrops = IntArrayList()
        var entries = 0L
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
            if (entries + raw.refs.size > MAX_TOTAL_ENTRIES) return false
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
                    val vBound = maxAbsVarBound(colRefs[cols[k]], columns)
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
                    val vBound = maxAbsVarBound(colRefs[cols[k]], columns)
                    droppedAct = if (!vBound.isFinite() || !droppedAct.isFinite()) {
                        Double.POSITIVE_INFINITY
                    } else {
                        droppedAct + termErr * vBound
                    }
                }
                if (!coeffErr.isFinite()) coeffErr = Double.POSITIVE_INFINITY
            }
            if (!droppedAct.isFinite() || !droppedCoeff.isFinite() || droppedCoeff > MAX_DROPPED_COEFF ||
                !rhsErr.isFinite()
            ) {
                return true
            }

            entries += n
            rowColsList.add(cols)
            rowValsList.add(normVals)
            rowRhsList.add(normBound)
            rowMaxAbsList.add(normMaxAbs)
            rowOrigMaxAbsList.add(origMaxAbs)
            rowDropSlackList.add(dropSlack)
            rowRefuteSlackList.add(refuteSlack)
            rowCoeffErrList.add(coeffErr)
            rowRhsErrList.add(rhsErr)
            rowDroppedCoeffList.add(droppedCoeff)
            rowDroppedActList.add(droppedAct)
            droppableSlotOf.add(droppableSlot)
            return true
        }

        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (skipSlots != null && skipSlots[slot]) continue
            if (scan.poll()) {
                return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
            }
            val mRow = matrix.rowOrNull(slot)
            if (mRow != null) {
                if (!isUnconditionalNumericalEquality(mRow)) continue
                scan.charge(FLOAT_ROW_READ_WEIGHT)
                if (scan.poll()) {
                    return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
                }
                val isFloatTarget = mRow.hasReals || mRow is MatrixRow.DoubleRow || mRow.lowerDivisor != BIG_ONE
                if (isFloatTarget) hasFloatTarget = true
                val raw = extractMatrixRow(mRow, matrix.originOrNull(slot), columns, scan) ?: continue
                if (scan.poll()) {
                    return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
                }
                if (raw.refs.isEmpty()) {
                    if (!isFloatTarget) continue
                    val slack = columns.rowSlack(raw.bound, 0.0)
                    val mag = abs(raw.bound)
                    val bErr = raw.extraRhsErr + if (raw.roundedBound) CONVERSION_EPS * mag else 0.0
                    if (raw.droppedCoeffNorm <= MAX_DROPPED_COEFF &&
                        raw.droppedActivity.isFinite() &&
                        bErr.isFinite()
                    ) {
                        if (mag + bErr + raw.droppedActivity <= 0.5 * slack) {
                            constantDrops.add(slot)
                        } else if (mag - bErr - raw.droppedActivity > slack) {
                            return FloatDependentResult(IntArrayList(), infeasible = true, interrupted = false)
                        }
                    }
                    continue
                }
                val droppableSlot = if (isFloatTarget &&
                    !isBinaryPartitionFloat(raw.refs, raw.vals, raw.bound, columns)) {
                    slot
                } else {
                    -1
                }
                val rowRelaxed = columns.semantics.relaxesRows(mRow.realCount)
                if (!addNormalizedRow(raw, droppableSlot, rowRelaxed)) {
                    // Entry budget reached during ingestion: keep all rows untouched.
                    return FloatDependentResult(constantDrops, infeasible = false, interrupted = false)
                }
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                for (declared in factor.impliedLinearRows) {
                    if (scan.poll()) {
                        return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
                    }
                    if (declared.relation != LinearOp.EQ || declared.activator != LinearRow.ALWAYS || declared.strict) {
                        continue
                    }
                    val isFloatTarget = declared.constants !is IntegralConstants ||
                        (0 until declared.size).any { Term.isReal(declared.ref(it)) }
                    if (isFloatTarget) hasFloatTarget = true
                    val raw = extractLinearRow(declared, columns, scan) ?: continue
                    if (scan.poll()) {
                        return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
                    }
                    if (raw.refs.isEmpty()) {
                        if (!isFloatTarget) continue
                        val slack = columns.rowSlack(raw.bound, 0.0)
                        val mag = abs(raw.bound)
                        val bErr = raw.extraRhsErr + if (raw.roundedBound) CONVERSION_EPS * mag else 0.0
                        if (raw.droppedCoeffNorm <= MAX_DROPPED_COEFF &&
                            raw.droppedActivity.isFinite() &&
                            bErr.isFinite() &&
                            mag - bErr - raw.droppedActivity > slack
                        ) {
                            return FloatDependentResult(IntArrayList(), infeasible = true, interrupted = false)
                        }
                        continue
                    }
                    var realCount = 0
                    for (r in raw.refs) if (Term.isReal(r)) realCount++
                    val rowRelaxed = columns.semantics.relaxesRows(realCount)
                    if (!addNormalizedRow(raw, droppableSlot = -1, rowRelaxed = rowRelaxed)) {
                        return FloatDependentResult(constantDrops, infeasible = false, interrupted = false)
                    }
                }
            }
        }

        if (scan.stopped || scan.poll()) {
            return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
        }
        if (!hasFloatTarget || rowColsList.size < 2) {
            return FloatDependentResult(constantDrops, infeasible = false, interrupted = false)
        }

        val numCols = colRefs.size
        val colMaxAbsVar = DoubleArray(numCols) { maxAbsVarBound(colRefs[it], columns) }
        val elim = SparseFloatEliminator(
            numCols = numCols,
            colMaxAbsVar = colMaxAbsVar,
            rowCols = rowColsList.toTypedArray(),
            rowVals = rowValsList.toTypedArray(),
            rhs = DoubleArray(rowRhsList.size) { rowRhsList[it] },
            rowMaxAbs = DoubleArray(rowMaxAbsList.size) { rowMaxAbsList[it] },
            origMaxAbs = DoubleArray(rowOrigMaxAbsList.size) { rowOrigMaxAbsList[it] },
            dropSlackNorm = DoubleArray(rowDropSlackList.size) { rowDropSlackList[it] },
            combSlack = DoubleArray(rowRefuteSlackList.size) { rowRefuteSlackList[it] },
            coeffErr = DoubleArray(rowCoeffErrList.size) { rowCoeffErrList[it] },
            rhsErr = DoubleArray(rowRhsErrList.size) { rowRhsErrList[it] },
            droppedCoeffNorm = DoubleArray(rowDroppedCoeffList.size) { rowDroppedCoeffList[it] },
            droppedActivity = DoubleArray(rowDroppedActList.size) { rowDroppedActList[it] },
            droppableSlotOf = droppableSlotOf,
            initialEntries = entries,
            scan = scan,
        )
        val result = elim.run()
        if (result.interrupted) {
            return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
        }
        if (result.infeasible) {
            return FloatDependentResult(IntArrayList(), infeasible = true, interrupted = false)
        }
        for (k in 0 until constantDrops.size) result.droppedSlots.add(constantDrops[k])
        return result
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

    private fun isExactLongDouble(value: Long): Boolean =
        value != Long.MAX_VALUE && value.toDouble().toLong() == value

    private fun extractMatrixRow(
        row: MatrixRow,
        origin: Factor?,
        columns: MatrixColumns,
        scan: PresolveScan,
    ): ExtractedFloatRow? {
        if (row.size > MAX_ROW_ENTRIES) return null
        val n = row.size
        scan.charge(FLOAT_ROW_READ_WEIGHT * n)
        if (scan.poll()) return null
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
            is MatrixRow.LongRow -> {
                val div = row.lowerDivisor.toDouble()
                if (!div.isFinite() || div <= 0.0) return null
                val unitDiv = row.lowerDivisor == BIG_ONE
                val bound = if (unitDiv) row.lower.toDouble() else row.lower.toDouble() / div
                if (!bound.isFinite()) return null
                var roundedCoeffs = !unitDiv
                val roundedBound = !unitDiv || !isExactLongDouble(row.lower)
                val vals = DoubleArray(n) { k ->
                    val raw = row.coeffs[k]
                    if (unitDiv && !isExactLongDouble(raw)) roundedCoeffs = true
                    val v = if (unitDiv) raw.toDouble() else raw.toDouble() / div
                    if (!v.isFinite()) return null
                    v
                }
                ExtractedFloatRow(row.refs, vals, bound, roundedCoeffs, roundedBound)
            }
            is MatrixRow.WideRow -> {
                val lower = row.lower ?: return null
                val div = row.lowerDivisor.toDouble()
                if (!div.isFinite() || div <= 0.0) return null
                val unitDiv = row.lowerDivisor == BIG_ONE
                val bound = if (unitDiv) lower.toDouble() else lower.toDouble() / div
                if (!bound.isFinite()) return null
                val vals = DoubleArray(n) { k ->
                    val v = if (unitDiv) row.coeffs[k].toDouble() else row.coeffs[k].toDouble() / div
                    if (!v.isFinite()) return null
                    v
                }
                ExtractedFloatRow(row.refs, vals, bound, roundedCoeffs = true, roundedBound = true)
            }
        }
    }

    private fun extractLinearRow(
        row: LinearRow,
        columns: MatrixColumns,
        scan: PresolveScan,
    ): ExtractedFloatRow? {
        val constants = row.constants
        val sourceSize = (constants as? RealConstants)?.sourceSize ?: row.size
        if (sourceSize > MAX_ROW_ENTRIES) return null
        scan.charge(FLOAT_ROW_READ_WEIGHT * (sourceSize.toLong() + 1L))
        if (scan.poll()) return null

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
                val bv = nextShift - shift
                val sErr = (shift - (nextShift - bv)) + (rawCoeff - bv)
                shift = nextShift
                shiftErr += abs(sErr)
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
                val bv = sum - old
                val err = (old - (sum - bv)) + (coeff - bv)
                merged.put(ref, sum)
                absSums.put(ref, absSums.getOrDefault(ref, 0.0) + abs(coeff))
                termErrs.put(ref, termErrs.getOrDefault(ref, 0.0) + abs(err))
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
                    val coeffs = constants.coefficientsAt(k)
                    val local = constants.localIndex(k)
                    val start = coeffs.sourceStart(local)
                    val end = coeffs.sourceStart(local + 1)
                    for (pos in start until end) {
                        if ((polls++ and 63) == 0 && scan.poll()) return null
                        if (!addContribution(rawRef, coeffs.sourceAt(pos))) return null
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
                val vBound = maxAbsVarBound(ref, columns)
                droppedAct = if (!vBound.isFinite() || !droppedAct.isFinite()) {
                    Double.POSITIVE_INFINITY
                } else {
                    droppedAct + err * vBound
                }
            }
            if (sum == 0.0) continue
            if (abs(sum) <= maxOf(err, CANCEL_EPS * sumAbs) && abs(sum) < sumAbs) {
                droppedCoeff += abs(sum)
                val vBound = maxAbsVarBound(ref, columns)
                droppedAct = if (!vBound.isFinite() || !droppedAct.isFinite()) {
                    Double.POSITIVE_INFINITY
                } else {
                    droppedAct + abs(sum) * vBound
                }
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

    private fun maxAbsVarBound(ref: Int, columns: MatrixColumns): Double = when {
        Term.isBool(ref) -> 1.0
        Term.isInt(ref) -> {
            val v = Term.intVar(ref)
            if (!columns.isIntClosed(v)) {
                Double.POSITIVE_INFINITY
            } else {
                maxOf(abs(columns.intLower(v).toDouble()), abs(columns.intUpper(v).toDouble()))
            }
        }
        else -> {
            val r = Term.realVar(ref)
            val lo = columns.realLower(r)
            val hi = columns.realUpper(r)
            if (!lo.isFinite() || !hi.isFinite()) {
                Double.POSITIVE_INFINITY
            } else {
                maxOf(abs(lo), abs(hi))
            }
        }
    }

    private fun isBinaryPartitionFloat(
        refs: IntArray,
        vals: DoubleArray,
        bound: Double,
        columns: MatrixColumns,
    ): Boolean {
        if (bound == 0.0) return false
        for (k in refs.indices) {
            val ref = refs[k]
            if (!Term.isInt(ref) || vals[k] != bound) return false
            val v = Term.intVar(ref)
            if (!columns.isIntClosed(v) || columns.intLower(v) < 0L || columns.intUpper(v) > 1L) return false
        }
        return true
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

    private fun powerOfTwo(exponent: Int): Double = Double.fromBits((exponent + EXPONENT_BIAS) shl SIGNIFICAND_BITS)

    private fun isPowerOfTwo(value: Double): Boolean =
        value.isFinite() && value != 0.0 && (value.toRawBits() and SIGNIFICAND_MASK) == 0L

    private fun twoSumError(a: Double, b: Double, sum: Double): Double {
        if (!sum.isFinite()) return Double.POSITIVE_INFINITY
        val bv = sum - a
        if (!bv.isFinite()) return Double.POSITIVE_INFINITY
        val err = abs((a - (sum - bv)) + (b - bv))
        return if (err.isFinite()) err else Double.POSITIVE_INFINITY
    }

    // Exact magnitude of `a * b - fl(a * b)` in the Dekker split range, or a conservative upper bound outside it.
    private fun prodErrorBound(a: Double, b: Double, product: Double): Double {
        if (a == 0.0 || b == 0.0) return 0.0
        if (!product.isFinite()) return Double.POSITIVE_INFINITY
        if (isPowerOfTwo(a) || isPowerOfTwo(b)) {
            return if (abs(product) >= MIN_NORMAL_MAG) 0.0 else Double.MIN_VALUE
        }
        val aa = abs(a)
        val ab = abs(b)
        if (aa < DEKKER_MIN || aa > DEKKER_MAX || ab < DEKKER_MIN || ab > DEKKER_MAX ||
            abs(product) < MIN_NORMAL_MAG
        ) {
            return 2.0 * MACHINE_EPS * abs(product) + Double.MIN_VALUE
        }
        val ca = DEKKER_SPLIT * a
        val aHi = ca - (ca - a)
        val aLo = a - aHi
        val cb = DEKKER_SPLIT * b
        val bHi = cb - (cb - b)
        val bLo = b - bHi
        return abs(((aHi * bHi - product) + aHi * bLo + aLo * bHi) + aLo * bLo)
    }

    // Upper bound on `|valQC - mult * pivVal|` for the eliminated pivot column.
    private fun divResidualBound(valQC: Double, pivVal: Double, mult: Double): Double {
        val prod = mult * pivVal
        val pErr = prodErrorBound(mult, pivVal, prod)
        val diff = valQC - prod
        val sErr = twoSumError(valQC, -prod, diff)
        val total = abs(diff) + pErr + sErr
        return if (total.isFinite()) total else Double.POSITIVE_INFINITY
    }

    private class SparseFloatEliminator(
        private val numCols: Int,
        private val colMaxAbsVar: DoubleArray,
        private val rowCols: Array<IntArray>,
        private val rowVals: Array<DoubleArray>,
        private val rhs: DoubleArray,
        private val rowMaxAbs: DoubleArray,
        private val origMaxAbs: DoubleArray,
        private val dropSlackNorm: DoubleArray,
        private val combSlack: DoubleArray,
        private val coeffErr: DoubleArray,
        private val rhsErr: DoubleArray,
        private val droppedCoeffNorm: DoubleArray,
        private val droppedActivity: DoubleArray,
        private val droppableSlotOf: IntArrayList,
        initialEntries: Long,
        private val scan: PresolveScan,
    ) {
        private val numRows = rowCols.size
        private val rowActive = BooleanArray(numRows) { true }
        private val colActive = BooleanArray(numCols) { true }
        private val colCount = IntArray(numCols)
        private val colRows = Array(numCols) { IntArrayList() }
        private val rowRescale = DoubleArray(numRows) { 1.0 }
        private val combNorm = DoubleArray(numRows) { 1.0 }

        private val rowDegreeHead = IntArray(MAX_ROW_ENTRIES + 1) { -1 }
        private val rowPrev = IntArray(numRows) { -1 }
        private val rowNext = IntArray(numRows) { -1 }
        private val rowBucket = IntArray(numRows) { -1 }
        private var minRowDegree = MAX_ROW_ENTRIES + 1

        private val singletonCols = IntArrayDeque()
        private val nonDroppableSingletons = IntArrayDeque()
        private val droppableSingletons = IntArrayDeque()

        private val rowVisited = IntArray(numRows)
        private var visitStamp = 0
        private var totalActiveEntries = initialEntries
        private var hitEntryLimit = false

        private val scratchCols = IntArray(MAX_ROW_ENTRIES + 1)
        private val scratchVals = DoubleArray(MAX_ROW_ENTRIES + 1)
        private val removedCols = IntArrayList()
        private val fillCols = IntArrayList()

        private val droppedSlots = IntArrayList()

        fun run(): FloatDependentResult {
            val initNonDropSingletons = IntArrayList()
            val initDropSingletons = IntArrayList()
            for (r in 0 until numRows) {
                val cols = rowCols[r]
                for (k in cols.indices) {
                    val c = cols[k]
                    colRows[c].add(r)
                    colCount[c]++
                }
                if (cols.size == 1) {
                    if (droppableSlotOf[r] < 0) initNonDropSingletons.add(r) else initDropSingletons.add(r)
                }
            }
            for (r in numRows - 1 downTo 0) {
                val deg = rowCols[r].size
                if (deg >= 2) bucketInsert(r, deg)
            }
            enqueueSortedSingletons(initNonDropSingletons, nonDroppableSingletons)
            enqueueSortedSingletons(initDropSingletons, droppableSingletons)
            for (c in 0 until numCols) {
                if (colCount[c] == 1) singletonCols.addLast(c)
            }

            while (!hitEntryLimit) {
                if (scan.poll()) {
                    return FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
                }
                if (peelSingletonColumns()) continue
                val singletonRow = popSingletonRow()
                if (singletonRow >= 0) {
                    val c = rowCols[singletonRow][0]
                    val outcome = eliminatePivot(singletonRow, c, rowVals[singletonRow][0])
                    if (outcome != 0) return finishOutcome(outcome)
                    continue
                }
                val pivot = selectMarkowitzPivot() ?: break
                val p = pivot.first
                val c = pivot.second
                val pivIdx = findColumn(rowCols[p], c)
                val outcome = eliminatePivot(p, c, rowVals[p][pivIdx])
                if (outcome != 0) return finishOutcome(outcome)
            }
            return FloatDependentResult(droppedSlots, infeasible = false, interrupted = false)
        }

        private fun finishOutcome(code: Int): FloatDependentResult = when (code) {
            OUTCOME_INFEASIBLE -> FloatDependentResult(IntArrayList(), infeasible = true, interrupted = false)
            else -> FloatDependentResult(IntArrayList(), infeasible = false, interrupted = true)
        }

        private fun enqueueSortedSingletons(rows: IntArrayList, target: IntArrayDeque) {
            if (rows.isEmpty()) return
            if (rows.size == 1) {
                target.addLast(rows[0])
                return
            }
            val order = argsortBy(rows.size) { a, b ->
                val ra = rows[a]
                val rb = rows[b]
                val cmp = origMaxAbs[rb].compareTo(origMaxAbs[ra])
                if (cmp != 0) cmp else ra.compareTo(rb)
            }
            for (k in order.indices) target.addLast(rows[order[k]])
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
                if (rowActive[r] && findColumn(rowCols[r], c) >= 0) return r
            }
            return -1
        }

        private fun popSingletonRow(): Int {
            while (nonDroppableSingletons.isNotEmpty()) {
                val r = nonDroppableSingletons.removeFirst()
                if (rowActive[r] && rowCols[r].size == 1) return r
            }
            while (droppableSingletons.isNotEmpty()) {
                val r = droppableSingletons.removeFirst()
                if (rowActive[r] && rowCols[r].size == 1) return r
            }
            return -1
        }

        private fun selectMarkowitzPivot(): Pair<Int, Int>? {
            while (minRowDegree <= MAX_ROW_ENTRIES && rowDegreeHead[minRowDegree] < 0) {
                minRowDegree++
            }
            if (minRowDegree > MAX_ROW_ENTRIES) return null

            var bestP = -1
            var bestC = -1
            var bestScore = Long.MAX_VALUE
            var bestDroppable = true
            var bestPow2 = false
            var bestOrigMax = -1.0
            var inspected = 0
            var d = minRowDegree
            while (d <= MAX_ROW_ENTRIES && inspected < MARKOWITZ_SEARCH_LIMIT) {
                var r = rowDegreeHead[d]
                while (r >= 0 && inspected < MARKOWITZ_SEARCH_LIMIT) {
                    inspected++
                    val cols = rowCols[r]
                    val vals = rowVals[r]
                    val threshold = PIVOT_THRESHOLD * rowMaxAbs[r]
                    var candC = -1
                    var candColCount = Int.MAX_VALUE
                    var candPow2 = false
                    var candAbs = -1.0
                    for (k in cols.indices) {
                        val av = abs(vals[k])
                        if (av < threshold) continue
                        val c = cols[k]
                        val cc = colCount[c]
                        val pow2 = isPowerOfTwo(av)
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
                        val droppable = droppableSlotOf[r] >= 0
                        val origMax = origMaxAbs[r]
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
                    r = rowNext[r]
                }
                if (bestP >= 0 && bestScore <= (d - 1L) * (d - 1L)) break
                d++
            }
            return if (bestP >= 0) bestP to bestC else null
        }

        private fun commitPivot(p: Int, c: Int) {
            rowActive[p] = false
            bucketRemove(p)
            colActive[c] = false
            val pCols = rowCols[p]
            totalActiveEntries -= pCols.size
            for (k in pCols.indices) {
                val col = pCols[k]
                colCount[col]--
                if (col != c && colActive[col] && colCount[col] == 1) {
                    singletonCols.addLast(col)
                }
            }
        }

        private fun retireRow(q: Int) {
            if (!rowActive[q]) return
            rowActive[q] = false
            bucketRemove(q)
            val qCols = rowCols[q]
            totalActiveEntries -= qCols.size
            for (k in qCols.indices) {
                val col = qCols[k]
                colCount[col]--
                if (colActive[col] && colCount[col] == 1) {
                    singletonCols.addLast(col)
                }
            }
        }

        // Returns 0 to continue, OUTCOME_INFEASIBLE on contradiction, OUTCOME_INTERRUPTED on cancellation.
        private fun eliminatePivot(p: Int, c: Int, pivVal: Double): Int {
            commitPivot(p, c)
            val pCols = rowCols[p]
            val pVals = rowVals[p]
            val pRhs = rhs[p]
            val pMaxAbs = rowMaxAbs[p]
            val pCoeffErr = coeffErr[p]
            val pRhsErr = rhsErr[p]
            val pCombSlack = combSlack[p]
            val pCombNorm = combNorm[p]
            val pDroppedCoeff = droppedCoeffNorm[p]
            val pDroppedAct = droppedActivity[p]

            val stamp = ++visitStamp
            val list = colRows[c]
            for (idx in 0 until list.size) {
                val q = list[idx]
                if (!rowActive[q] || rowVisited[q] == stamp) continue
                rowVisited[q] = stamp
                val qCols = rowCols[q]
                val posC = findColumn(qCols, c)
                if (posC < 0) continue

                val qVals = rowVals[q]
                val mult = qVals[posC] / pivVal
                if (!mult.isFinite()) {
                    retireRow(q)
                    continue
                }
                scan.charge(FLOAT_ELIM_WORK_WEIGHT * (qCols.size.toLong() + pCols.size))
                if (scan.poll()) return OUTCOME_INTERRUPTED

                val absMult = abs(mult)
                val nextCombNorm = combNorm[q] + absMult * pCombNorm
                if (!nextCombNorm.isFinite() || nextCombNorm > MAX_MULTIPLIER_NORM * rowRescale[q]) {
                    retireRow(q)
                    continue
                }

                val nextCoeffErr = coeffErr[q] + absMult * pCoeffErr +
                    STEP_EPS * (rowMaxAbs[q] + absMult * pMaxAbs)
                val rhsProd = mult * pRhs
                val nextRhs = rhs[q] - rhsProd
                if (!nextRhs.isFinite() || !nextCoeffErr.isFinite()) {
                    retireRow(q)
                    continue
                }
                val nextRhsErr = rhsErr[q] + absMult * pRhsErr +
                    prodErrorBound(mult, pRhs, rhsProd) + twoSumError(rhs[q], -rhsProd, nextRhs)
                if (!nextRhsErr.isFinite()) {
                    retireRow(q)
                    continue
                }
                val nextCombSlack = combSlack[q] + absMult * pCombSlack
                var nextDroppedCoeff = droppedCoeffNorm[q] + absMult * pDroppedCoeff
                var nextDroppedAct = if (!droppedActivity[q].isFinite() || !pDroppedAct.isFinite()) {
                    Double.POSITIVE_INFINITY
                } else {
                    droppedActivity[q] + absMult * pDroppedAct
                }

                fun recordCoeffError(col: Int, errMag: Double) {
                    if (errMag == 0.0) return
                    nextDroppedCoeff += errMag
                    val vBound = colMaxAbsVar[col]
                    nextDroppedAct = if (!vBound.isFinite() || !nextDroppedAct.isFinite()) {
                        Double.POSITIVE_INFINITY
                    } else {
                        nextDroppedAct + errMag * vBound
                    }
                }

                removedCols.clear()
                fillCols.clear()
                var iq = 0
                var ip = 0
                var outSize = 0
                var newMaxAbs = 0.0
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
                                val roundErr = prodErrorBound(mult, pVals[ip], termP) + twoSumError(oldQ, -termP, v)
                                recordCoeffError(colQ, roundErr)
                                val cancelTol = maxOf(nextCoeffErr, CANCEL_EPS * maxOf(abs(oldQ), abs(termP)))
                                if (abs(v) <= cancelTol) {
                                    removedCols.add(colQ)
                                    recordCoeffError(colQ, abs(v))
                                } else {
                                    if (outSize >= MAX_ROW_ENTRIES) {
                                        abortRow = true
                                        break
                                    }
                                    scratchCols[outSize] = colQ
                                    scratchVals[outSize] = v
                                    outSize++
                                    val av = abs(v)
                                    if (av > newMaxAbs) newMaxAbs = av
                                }
                            }
                            iq++
                            ip++
                        }
                        colQ < colP -> {
                            if (outSize >= MAX_ROW_ENTRIES) {
                                abortRow = true
                                break
                            }
                            val v = qVals[iq]
                            scratchCols[outSize] = colQ
                            scratchVals[outSize] = v
                            outSize++
                            val av = abs(v)
                            if (av > newMaxAbs) newMaxAbs = av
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
                                if (outSize >= MAX_ROW_ENTRIES) {
                                    abortRow = true
                                    break
                                }
                                scratchCols[outSize] = colP
                                scratchVals[outSize] = v
                                outSize++
                                fillCols.add(colP)
                                val av = abs(v)
                                if (av > newMaxAbs) newMaxAbs = av
                            }
                            ip++
                        }
                    }
                }

                if (abortRow) {
                    retireRow(q)
                    continue
                }

                if (outSize == 0) {
                    retireRow(q)
                    if (nextCoeffErr > MAX_COEFF_ERR * maxOf(1.0, rowMaxAbs[q])) continue
                    val scale = rowRescale[q]
                    val dropCoeff = nextDroppedCoeff / scale
                    if (!dropCoeff.isFinite() || dropCoeff > MAX_DROPPED_COEFF) continue
                    val residual = abs(nextRhs) / scale
                    val rErr = nextRhsErr / scale
                    val dropAct = nextDroppedAct / scale
                    val refuteSlack = nextCombSlack / scale
                    val ownDrop = dropSlackNorm[q]
                    val slot = droppableSlotOf[q]
                    if (slot >= 0 && dropAct.isFinite() && residual + rErr + dropAct <= ownDrop) {
                        droppedSlots.add(slot)
                    } else if (refuteSlack.isFinite() && dropAct.isFinite() &&
                        residual - rErr - dropAct > refuteSlack
                    ) {
                        return OUTCOME_INFEASIBLE
                    }
                    continue
                }

                val nextTotalEntries = totalActiveEntries - qCols.size + outSize
                if (nextTotalEntries > MAX_TOTAL_ENTRIES) {
                    retireRow(q)
                    hitEntryLimit = true
                    break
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

                val scaledRescale = rowRescale[q] * rescaleFactor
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
                    val col = removedCols[k]
                    colCount[col]--
                    if (colActive[col] && colCount[col] == 1) singletonCols.addLast(col)
                }
                for (k in 0 until fillCols.size) {
                    val col = fillCols[k]
                    colRows[col].add(q)
                    colCount[col]++
                }
                totalActiveEntries = nextTotalEntries
                bucketRemove(q)
                rowCols[q] = newCols
                rowVals[q] = newVals
                rhs[q] = scaledRhs
                rowMaxAbs[q] = newMaxAbs * rescaleFactor
                rowRescale[q] = scaledRescale
                coeffErr[q] = scaledCoeffErr
                rhsErr[q] = scaledRhsErr
                combSlack[q] = nextCombSlack * rescaleFactor
                combNorm[q] = scaledCombNorm
                droppedCoeffNorm[q] = nextDroppedCoeff * rescaleFactor
                droppedActivity[q] = scaledDroppedAct
                if (outSize == 1) {
                    if (droppableSlotOf[q] < 0) nonDroppableSingletons.addLast(q) else droppableSingletons.addLast(q)
                } else {
                    bucketInsert(q, outSize)
                }
            }
            return 0
        }

        private fun findColumn(cols: IntArray, target: Int): Int {
            var lo = 0
            var hi = cols.size - 1
            while (lo <= hi) {
                val mid = (lo + hi) ushr 1
                val v = cols[mid]
                when {
                    v < target -> lo = mid + 1
                    v > target -> hi = mid - 1
                    else -> return mid
                }
            }
            return -1
        }

        private fun bucketInsert(r: Int, deg: Int) {
            val head = rowDegreeHead[deg]
            rowPrev[r] = -1
            rowNext[r] = head
            if (head >= 0) rowPrev[head] = r
            rowDegreeHead[deg] = r
            rowBucket[r] = deg
            if (deg < minRowDegree) minRowDegree = deg
        }

        private fun bucketRemove(r: Int) {
            val deg = rowBucket[r]
            if (deg < 0) return
            val prev = rowPrev[r]
            val next = rowNext[r]
            if (prev >= 0) rowNext[prev] = next else rowDegreeHead[deg] = next
            if (next >= 0) rowPrev[next] = prev
            rowPrev[r] = -1
            rowNext[r] = -1
            rowBucket[r] = -1
        }
    }

    private const val OUTCOME_INFEASIBLE = 1
    private const val OUTCOME_INTERRUPTED = 2
}
