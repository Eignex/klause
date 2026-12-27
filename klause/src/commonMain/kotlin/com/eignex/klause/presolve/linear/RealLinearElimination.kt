package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.HIGHAM_U
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.REAL_ELIM_DEKKER_MAX
import com.eignex.klause.presolve.REAL_ELIM_DEKKER_MIN
import com.eignex.klause.presolve.REAL_ELIM_DOUBLETON_MAX_RATIO
import com.eignex.klause.presolve.REAL_ELIM_MAX_MULTIPLIER
import com.eignex.klause.presolve.REAL_ELIM_MIN_PIVOT_ABS
import com.eignex.klause.presolve.REAL_ELIM_PIVOT_RATIO
import com.eignex.klause.presolve.REAL_ELIM_SHIFT_ERROR_FRACTION
import com.eignex.klause.presolve.REAL_ELIM_ZERO_CANCEL_REL
import com.eignex.klause.presolve.RELAXED_ROUNDING_ERROR_FLOOR
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.klause.util.NO_SCALING_MIN_MAGNITUDE
import com.eignex.klause.util.VELTKAMP_SPLIT
import com.eignex.klause.util.roundedBinaryLog
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// Pure binary64 LP presolve reductions over real columns under a positive feasibility tolerance:
// - column-singleton equalities (free, implied-free, and slack-column conversion to inequality),
// - doubleton equalities with pivot ratio <= 1 and bound transfer,
// - implied-free and bounded real column multi-aggregation with fill-in and conditioning caps,
// - mixed real/integer/Boolean objective rewriting (exact Long updates on discrete columns),
// - singleton-column projection for one-sided inequalities.
// Every rewritten row preserves equilibrated tolerance strictness (no coefficient-norm inflation)
// and records a RebuildStep.RealAffineValue for witness reconstruction. Zero BigInt/BigFraction.
internal object RealLinearElimination {

    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objective: LinearObjective?,
        objectiveRealCoeffs: DoubleArray?,
        allowObjectiveRewrite: Boolean,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        val columns = matrix.columns
        if (!columns.relaxesRows || matrix.numRealVars == 0) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }
        if (cursor.hasVisitedSlots &&
            matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        return PresolveScan(control).use { scan ->
            val numReals = matrix.numRealVars
            val activeObjective = matrix.objective ?: objective
            val objState = ObjectiveState(
                real = DoubleArray(numReals) { r ->
                    activeObjective?.realCoefficientValues?.getOrElse(r) { 0.0 }
                        ?: objectiveRealCoeffs?.getOrElse(r) { 0.0 }
                        ?: 0.0
                },
                ints = LongArray(matrix.numIntVars) { v ->
                    activeObjective?.intCoefficientValues?.getOrElse(v) { 0L } ?: 0L
                },
                bools = LongArray(matrix.numBoolVars) { b ->
                    activeObjective?.boolWeightValues?.getOrElse(b) { 0L } ?: 0L
                },
                canRewrite = allowObjectiveRewrite && activeObjective != null,
            )

            val occ = matrix.occurrences
            val eliminated = Bits(numReals)
            val queuedSlot = Bits(maxOf(1, matrix.slotCount))
            val eqQueue = IntArrayDeque()
            val steps = ArrayList<RebuildStep>()

            fun enqueueIfEquality(slot: Int) {
                if (slot !in 0 until matrix.slotCount || slot >= queuedSlot.size) return
                if (queuedSlot[slot]) return
                val row = matrix.rowOrNull(slot) ?: return
                if (isCandidateEquality(row)) {
                    queuedSlot.set(slot)
                    eqQueue.addLast(slot)
                }
            }

            for (slot in 0 until matrix.slotCount) {
                if ((slot and 63) == 0 && scan.poll()) return@use MatrixPassResult.INTERRUPTED
                if (!matrix.isRow(slot)) continue
                val row = matrix.rowOrNull(slot) ?: continue
                if (isCandidateEquality(row)) {
                    queuedSlot.set(slot)
                    eqQueue.addLast(slot)
                }
            }

            if (eqQueue.isEmpty()) {
                matrix.syncCursor(cursor)
                return@use MatrixPassResult.UNCHANGED
            }

            while (eqQueue.isNotEmpty() && !matrix.infeasible) {
                if (scan.poll()) break
                val slot = eqQueue.removeFirst()
                if (slot < queuedSlot.size) queuedSlot.clear(slot)
                val row = matrix.readRow(slot, scan) ?: continue
                if (!isCandidateEquality(row)) continue
                val n = row.size
                if (n < 2) continue
                val dbl = row.inDoubles()
                val coeffs = dbl.coeffs
                val rhs = dbl.lower
                if (!rhs.isFinite()) continue
                var rowMaxAbs = 0.0
                var allFinite = true
                for (k in 0 until n) {
                    val ac = abs(coeffs[k])
                    if (!ac.isFinite() || ac == 0.0) {
                        allFinite = false
                        break
                    }
                    if (ac > rowMaxAbs) rowMaxAbs = ac
                }
                if (!allFinite || rowMaxAbs == 0.0) continue

                // Pass 1: free or implied-free column singleton in equality (drops row and column, zero fill-in).
                var eliminatedInRow = false
                val minSingletonPivot = maxOf(REAL_ELIM_PIVOT_RATIO * rowMaxAbs, REAL_ELIM_MIN_PIVOT_ABS)
                for (k in 0 until n) {
                    val ref = row.refs[k]
                    if (!Term.isReal(ref)) continue
                    val r = Term.realVar(ref)
                    if (eliminated[r] || columns.isRealEliminated(r) || columns.isRealFixed(r) ||
                        occ.realDegree(r) != 1
                    ) {
                        continue
                    }
                    val liveSlots = matrix.liveRealSlots(r, scan)
                    if (liveSlots.size != 1 || liveSlots[0] != slot) continue
                    val a = coeffs[k]
                    if (abs(a) < minSingletonPivot || !hasFiniteQuotients(rhs, coeffs, k, a)) continue
                    val c = objState.real[r]
                    val loR = columns.realLower(r)
                    val hiR = columns.realUpper(r)
                    if (!isImpliedFreeReal(r, k, row.refs, coeffs, rhs, columns)) continue
                    if (c != 0.0 && !objState.canRewrite) continue
                    val objUpdate = if (c != 0.0) {
                        computeObjectiveUpdate(
                            r, k, row.refs, coeffs, rhs, a, c, objState, columns, matrix.objectiveOffset,
                        ) ?: continue
                    } else {
                        null
                    }
                    val (restRefs, negRestCoeffs) = extractComplementTerms(row.refs, coeffs, k)
                    matrix.tombstone(slot, scan)
                    if (objUpdate != null) {
                        objState.apply(r, objUpdate, matrix)
                    }
                    steps.add(
                        RebuildStep.RealAffineValue(
                            variable = r,
                            constTerm = rhs,
                            termRefs = restRefs,
                            termCoeffs = negRestCoeffs,
                            divisor = a,
                            clampLower = loR,
                            clampUpper = hiR,
                        ),
                    )
                    eliminated.set(r)
                    enqueueNeighborEqualities(restRefs, matrix, scan, ::enqueueIfEquality)
                    eliminatedInRow = true
                    break
                }
                if (eliminatedInRow || matrix.infeasible || scan.stopped) continue

                // Pass 2: doubleton equality (zero fill-in; drops row and column with bound transfer).
                if (n == 2) {
                    val done = trySubstituteDoubleton(
                        matrix = matrix,
                        slot = slot,
                        refs = row.refs,
                        coeffs = coeffs,
                        rhs = rhs,
                        objState = objState,
                        eliminated = eliminated,
                        steps = steps,
                        scan = scan,
                        enqueueSlot = ::enqueueIfEquality,
                    )
                    if (done) continue
                }

                // Pass 3: general implied-free real column substitution (drops row and column within fill-in cap).
                if (n in 3..REAL_ELIM_MAX_ROW_LEN) {
                    val done = trySubstituteImpliedFree(
                        matrix = matrix,
                        slot = slot,
                        refs = row.refs,
                        coeffs = coeffs,
                        rhs = rhs,
                        rowMaxAbs = rowMaxAbs,
                        objState = objState,
                        eliminated = eliminated,
                        steps = steps,
                        scan = scan,
                        enqueueSlot = ::enqueueIfEquality,
                    )
                    if (done) continue
                }

                // Pass 4: bounded real multi-aggregation (replaces equality with ranged inequality within fill-in cap).
                if (columns.relTolerance == 0.0 && n in 3..REAL_ELIM_MAX_ROW_LEN) {
                    val done = trySubstituteBoundedMultiAgg(
                        matrix = matrix,
                        slot = slot,
                        refs = row.refs,
                        coeffs = coeffs,
                        rhs = rhs,
                        rowMaxAbs = rowMaxAbs,
                        objState = objState,
                        eliminated = eliminated,
                        steps = steps,
                        scan = scan,
                        enqueueSlot = ::enqueueIfEquality,
                    )
                    if (done) continue
                }

                // Pass 5: slack-column elimination (bounded singleton real in equality -> ranged inequality).
                if (columns.relTolerance == 0.0) {
                    tryEliminateSlackColumn(
                        matrix = matrix,
                        slot = slot,
                        refs = row.refs,
                        coeffs = coeffs,
                        rhs = rhs,
                        objState = objState,
                        eliminated = eliminated,
                        steps = steps,
                        scan = scan,
                    )
                }
            }

            if (steps.isNotEmpty()) {
                matrix.pushRebuild(SourceRebuilds(steps.asReversed()))
                if (objState.changed && activeObjective != null) {
                    matrix.setObjective(
                        activeObjective.copy(
                            boolWeights = if (objState.boolChanged) {
                                objState.bools
                            } else {
                                activeObjective.boolWeightValues
                            },
                            intCoefficients = if (objState.intChanged) {
                                objState.ints
                            } else {
                                activeObjective.intCoefficientValues
                            },
                            realCoefficients = objState.real,
                        ),
                    )
                }
            }
            val interrupted = scan.stopped
            if (!interrupted) matrix.syncCursor(cursor)
            MatrixPassResult(
                changed = steps.isNotEmpty() || matrix.infeasible,
                infeasible = matrix.infeasible,
                interrupted = interrupted,
            )
        }
    }

    fun projectSingletonInequalitiesOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objective: LinearObjective?,
        objectiveRealCoeffs: DoubleArray?,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        val columns = matrix.columns
        if (!columns.relaxesRows || matrix.numRealVars == 0) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }
        if (cursor.hasVisitedSlots &&
            matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        return PresolveScan(control).use { scan ->
            val activeObjective = matrix.objective ?: objective
            val occ = matrix.occurrences
            val steps = ArrayList<RebuildStep>()
            val eliminated = Bits(matrix.numRealVars)

            for (r in 0 until matrix.numRealVars) {
                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                if (scan.poll()) break
                if (eliminated[r] || columns.isRealEliminated(r) || columns.isRealFixed(r) ||
                    occ.realDegree(r) != 1
                ) {
                    continue
                }
                val objC = activeObjective?.realCoefficientValues?.getOrElse(r) { 0.0 }
                    ?: objectiveRealCoeffs?.getOrElse(r) { 0.0 }
                    ?: 0.0
                if (objC != 0.0) continue
                val slots = matrix.liveRealSlots(r, scan)
                if (slots.size != 1) continue
                val slot = slots[0]
                val row = matrix.readRow(slot, scan) ?: continue
                if (!isSingleSidedRealInequality(row)) continue
                val ix = row.indexOfRef(Term.ofRealVar(r))
                if (ix < 0) continue
                val dbl = row.inDoubles()
                val a = dbl.coeffs[ix]
                if (!a.isFinite() || a == 0.0) continue
                val bound = if (row.hasUpper) dbl.upper else dbl.lower
                if (!bound.isFinite()) continue
                val relaxesDown = row.hasUpper == (a > 0.0)
                val loR = columns.realLower(r)
                val hiR = columns.realUpper(r)
                val relaxingSideOpen = if (relaxesDown) {
                    loR == Double.NEGATIVE_INFINITY
                } else {
                    hiR == Double.POSITIVE_INFINITY
                }
                if (!relaxingSideOpen) continue
                var allFinite = true
                var rowMaxAbs = 0.0
                for (k in dbl.coeffs.indices) {
                    val ac = abs(dbl.coeffs[k])
                    if (!ac.isFinite()) {
                        allFinite = false
                        break
                    }
                    if (ac > rowMaxAbs) rowMaxAbs = ac
                }
                if (!allFinite || abs(a) < maxOf(REAL_ELIM_PIVOT_RATIO * rowMaxAbs, REAL_ELIM_MIN_PIVOT_ABS) ||
                    !hasFiniteQuotients(bound, dbl.coeffs, ix, a)
                ) {
                    continue
                }
                val (restRefs, negRestCoeffs) = extractComplementTerms(row.refs, dbl.coeffs, ix)
                matrix.tombstone(slot, scan)
                steps.add(
                    RebuildStep.RealAffineValue(
                        variable = r,
                        constTerm = bound,
                        termRefs = restRefs,
                        termCoeffs = negRestCoeffs,
                        divisor = a,
                        clampLower = loR,
                        clampUpper = hiR,
                    ),
                )
                eliminated.set(r)
            }

            if (steps.isNotEmpty()) {
                matrix.pushRebuild(SourceRebuilds(steps.asReversed()))
            }
            val interrupted = scan.stopped
            if (!interrupted) matrix.syncCursor(cursor)
            MatrixPassResult(changed = steps.isNotEmpty(), interrupted = interrupted)
        }
    }

    private class ObjectiveState(
        val real: DoubleArray,
        val ints: LongArray,
        val bools: LongArray,
        val canRewrite: Boolean,
    ) {
        var changed: Boolean = false
        var intChanged: Boolean = false
        var boolChanged: Boolean = false
        var offsetErrAcc: Double = 0.0

        fun apply(r: Int, update: ObjectiveUpdate, matrix: PresolveMatrix) {
            real[r] = 0.0
            for (k in update.realVars.indices) real[update.realVars[k]] = update.realVals[k]
            for (k in update.intVars.indices) {
                ints[update.intVars[k]] = update.intVals[k]
                intChanged = true
            }
            for (k in update.boolVars.indices) {
                bools[update.boolVars[k]] = update.boolVals[k]
                boolChanged = true
            }
            if (update.constDelta != 0.0) matrix.addObjectiveOffset(update.constDelta)
            offsetErrAcc += update.offsetErr
            changed = true
        }
    }

    private class ObjectiveUpdate(
        val realVars: IntArray,
        val realVals: DoubleArray,
        val intVars: IntArray,
        val intVals: LongArray,
        val boolVars: IntArray,
        val boolVals: LongArray,
        val constDelta: Double,
        val offsetErr: Double,
    )

    private class RangedBounds(
        val lower: Double,
        val upper: Double,
        val exact: Boolean,
    )

    private class RewrittenTarget(
        val slot: Int,
        val row: MatrixRow.DoubleRow,
    )

    private fun isCandidateEquality(row: MatrixRow): Boolean {
        if (!row.isUnconditional || row.excluded || row.lowerStrict || row.upperStrict) return false
        if (!row.isPoint || !row.hasReals || row.size < 2) return false
        return row is MatrixRow.DoubleRow || (row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE)
    }

    private fun isSingleSidedRealInequality(row: MatrixRow): Boolean {
        if (!row.isUnconditional || row.excluded || row.lowerStrict || row.upperStrict) return false
        if (!(row.hasLower xor row.hasUpper) || row.size < 2) return false
        return row is MatrixRow.DoubleRow || (row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE)
    }

    private fun isSubstitutableTarget(row: MatrixRow): Boolean {
        if (!row.isUnconditional || row.excluded || row.lowerStrict || row.upperStrict) return false
        return row is MatrixRow.DoubleRow || (row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE)
    }

    private fun columnEnd(ref: Int, lower: Boolean, columns: MatrixColumns): Double = when {
        Term.isBool(ref) -> {
            val v = Lit.variable(Term.lit(ref))
            val pinned = columns.boolValueOrNull(v)
            when {
                pinned != null -> if (pinned) 1.0 else 0.0
                lower -> 0.0
                else -> 1.0
            }
        }
        Term.isInt(ref) -> {
            val v = Term.intVar(ref)
            if (lower) {
                if (columns.hasIntLower(v)) columns.intLower(v).toDouble().nextDown() else Double.NEGATIVE_INFINITY
            } else {
                if (columns.hasIntUpper(v)) columns.intUpper(v).toDouble().nextUp() else Double.POSITIVE_INFINITY
            }
        }
        else -> {
            val r = Term.realVar(ref)
            if (lower) columns.realLower(r) else columns.realUpper(r)
        }
    }

    private fun isImpliedFreeReal(
        r: Int,
        pivotIdx: Int,
        refs: IntArray,
        coeffs: DoubleArray,
        rhs: Double,
        columns: MatrixColumns,
    ): Boolean {
        val loR = columns.realLower(r)
        val hiR = columns.realUpper(r)
        if (!loR.isFinite() && !hiR.isFinite()) return true
        val n = refs.size
        val gamma = (n + 2).toDouble() * HIGHAM_U
        if (gamma >= 0.01) return false
        var minSum = 0.0
        var maxSum = 0.0
        var minMag = 0.0
        var maxMag = 0.0
        var minInf = false
        var maxInf = false
        for (k in 0 until n) {
            if (k == pivotIdx) continue
            val c = coeffs[k]
            val rising = c > 0.0
            val loEnd = c * columnEnd(refs[k], lower = rising, columns)
            val hiEnd = c * columnEnd(refs[k], lower = !rising, columns)
            if (loEnd.isFinite()) {
                minSum += loEnd
                minMag += abs(loEnd)
            } else {
                minInf = true
            }
            if (hiEnd.isFinite()) {
                maxSum += hiEnd
                maxMag += abs(hiEnd)
            } else {
                maxInf = true
            }
        }
        val minRest = if (minInf || !minSum.isFinite() || !minMag.isFinite()) {
            Double.NEGATIVE_INFINITY
        } else {
            minSum - (gamma * minMag + RELAXED_ROUNDING_ERROR_FLOOR)
        }
        val maxRest = if (maxInf || !maxSum.isFinite() || !maxMag.isFinite()) {
            Double.POSITIVE_INFINITY
        } else {
            maxSum + (gamma * maxMag + RELAXED_ROUNDING_ERROR_FLOOR)
        }
        val a = coeffs[pivotIdx]
        val impliedLo: Double
        val impliedHi: Double
        if (a > 0.0) {
            impliedLo = if (maxRest.isFinite()) {
                val subErr = 2.0 * HIGHAM_U * (abs(rhs) + maxMag) + RELAXED_ROUNDING_ERROR_FLOOR
                (((rhs - maxRest) - subErr) / a).nextDown()
            } else {
                Double.NEGATIVE_INFINITY
            }
            impliedHi = if (minRest.isFinite()) {
                val subErr = 2.0 * HIGHAM_U * (abs(rhs) + minMag) + RELAXED_ROUNDING_ERROR_FLOOR
                (((rhs - minRest) + subErr) / a).nextUp()
            } else {
                Double.POSITIVE_INFINITY
            }
        } else {
            impliedLo = if (minRest.isFinite()) {
                val subErr = 2.0 * HIGHAM_U * (abs(rhs) + minMag) + RELAXED_ROUNDING_ERROR_FLOOR
                (((rhs - minRest) + subErr) / a).nextDown()
            } else {
                Double.NEGATIVE_INFINITY
            }
            impliedHi = if (maxRest.isFinite()) {
                val subErr = 2.0 * HIGHAM_U * (abs(rhs) + maxMag) + RELAXED_ROUNDING_ERROR_FLOOR
                (((rhs - maxRest) - subErr) / a).nextUp()
            } else {
                Double.POSITIVE_INFINITY
            }
        }
        val loCovered = !loR.isFinite() || (impliedLo.isFinite() && impliedLo >= loR)
        val hiCovered = !hiR.isFinite() || (impliedHi.isFinite() && impliedHi <= hiR)
        return loCovered && hiCovered
    }

    private fun computeSlackRangedBounds(
        rhs: Double,
        a: Double,
        loR: Double,
        hiR: Double,
        absTolerance: Double,
    ): RangedBounds? {
        val newLo: Double
        val newHi: Double
        var maxProdMag = abs(rhs)
        var exact = true
        if (a > 0.0) {
            if (hiR.isFinite()) {
                val p = a * hiR
                if (!p.isFinite()) return null
                newLo = MatrixColumns.normalizeZero(rhs - p)
                if (!isExactProduct(a, hiR, p) || !isExactDiff(rhs, p, newLo)) exact = false
                maxProdMag = maxOf(maxProdMag, abs(p))
            } else {
                newLo = Double.NEGATIVE_INFINITY
            }
            if (loR.isFinite()) {
                val p = a * loR
                if (!p.isFinite()) return null
                newHi = MatrixColumns.normalizeZero(rhs - p)
                if (!isExactProduct(a, loR, p) || !isExactDiff(rhs, p, newHi)) exact = false
                maxProdMag = maxOf(maxProdMag, abs(p))
            } else {
                newHi = Double.POSITIVE_INFINITY
            }
        } else {
            if (loR.isFinite()) {
                val p = a * loR
                if (!p.isFinite()) return null
                newLo = MatrixColumns.normalizeZero(rhs - p)
                if (!isExactProduct(a, loR, p) || !isExactDiff(rhs, p, newLo)) exact = false
                maxProdMag = maxOf(maxProdMag, abs(p))
            } else {
                newLo = Double.NEGATIVE_INFINITY
            }
            if (hiR.isFinite()) {
                val p = a * hiR
                if (!p.isFinite()) return null
                newHi = MatrixColumns.normalizeZero(rhs - p)
                if (!isExactProduct(a, hiR, p) || !isExactDiff(rhs, p, newHi)) exact = false
                maxProdMag = maxOf(maxProdMag, abs(p))
            } else {
                newHi = Double.POSITIVE_INFINITY
            }
        }
        if ((newLo != Double.NEGATIVE_INFINITY && !newLo.isFinite()) ||
            (newHi != Double.POSITIVE_INFINITY && !newHi.isFinite())
        ) {
            return null
        }
        val shiftErr = if (exact) 0.0 else 4.0 * HIGHAM_U * maxProdMag + RELAXED_ROUNDING_ERROR_FLOOR
        if (shiftErr > absTolerance * REAL_ELIM_SHIFT_ERROR_FRACTION) return null
        return RangedBounds(newLo, newHi, exact)
    }

    private fun tryEliminateSlackColumn(
        matrix: PresolveMatrix,
        slot: Int,
        refs: IntArray,
        coeffs: DoubleArray,
        rhs: Double,
        objState: ObjectiveState,
        eliminated: Bits,
        steps: ArrayList<RebuildStep>,
        scan: PresolveScan,
    ): Boolean {
        val columns = matrix.columns
        val occ = matrix.occurrences
        val n = refs.size
        for (k in 0 until n) {
            val ref = refs[k]
            if (!Term.isReal(ref)) continue
            val r = Term.realVar(ref)
            if (eliminated[r] || columns.isRealEliminated(r) || columns.isRealFixed(r) ||
                occ.realDegree(r) != 1
            ) {
                continue
            }
            val cR = objState.real[r]
            if (cR != 0.0 && !objState.canRewrite) continue
            val liveSlots = matrix.liveRealSlots(r, scan)
            if (liveSlots.size != 1 || liveSlots[0] != slot) continue
            val loR = columns.realLower(r)
            val hiR = columns.realUpper(r)
            if (loR >= hiR || (!loR.isFinite() && !hiR.isFinite())) continue
            val a = coeffs[k]
            var maxAbsRest = 0.0
            for (j in 0 until n) {
                if (j == k) continue
                val ac = abs(coeffs[j])
                if (ac > maxAbsRest) maxAbsRest = ac
            }
            val rowMaxAbs = maxOf(abs(a), maxAbsRest)
            if (abs(a) < maxOf(REAL_ELIM_PIVOT_RATIO * rowMaxAbs, REAL_ELIM_MIN_PIVOT_ABS) ||
                abs(a) > maxOf(1.0, maxAbsRest) ||
                targetRowEquilLower(maxAbsRest) < sourceRowEquilScale(rowMaxAbs) ||
                !hasFiniteQuotients(rhs, coeffs, k, a)
            ) {
                continue
            }
            val ranged = computeSlackRangedBounds(rhs, a, loR, hiR, columns.absTolerance) ?: continue
            val objUpdate = if (cR != 0.0) {
                computeObjectiveUpdate(r, k, refs, coeffs, rhs, a, cR, objState, columns, matrix.objectiveOffset)
                    ?: continue
            } else {
                null
            }
            val restRefs = IntArray(n - 1)
            val restCoeffs = DoubleArray(n - 1)
            val negRestCoeffs = DoubleArray(n - 1)
            var w = 0
            for (j in 0 until n) {
                if (j == k) continue
                restRefs[w] = refs[j]
                restCoeffs[w] = coeffs[j]
                negRestCoeffs[w] = MatrixColumns.normalizeZero(-coeffs[j])
                w++
            }
            val replacement = MatrixRow.ofDouble(restRefs, restCoeffs, lower = ranged.lower, upper = ranged.upper)
            matrix.replaceRow(slot, replacement, foldSingleVar = false, control = scan)
            if (objUpdate != null) objState.apply(r, objUpdate, matrix)
            steps.add(
                RebuildStep.RealAffineValue(
                    variable = r,
                    constTerm = rhs,
                    termRefs = restRefs,
                    termCoeffs = negRestCoeffs,
                    divisor = a,
                    clampLower = loR,
                    clampUpper = hiR,
                ),
            )
            eliminated.set(r)
            return true
        }
        return false
    }

    private fun trySubstituteBoundedMultiAgg(
        matrix: PresolveMatrix,
        slot: Int,
        refs: IntArray,
        coeffs: DoubleArray,
        rhs: Double,
        rowMaxAbs: Double,
        objState: ObjectiveState,
        eliminated: Bits,
        steps: ArrayList<RebuildStep>,
        scan: PresolveScan,
        enqueueSlot: (Int) -> Unit,
    ): Boolean {
        val columns = matrix.columns
        val occ = matrix.occurrences
        val n = refs.size
        val minPivot = maxOf(REAL_ELIM_PIVOT_RATIO * rowMaxAbs, REAL_ELIM_MIN_PIVOT_ABS)
        val rowEquil = sourceRowEquilScale(rowMaxAbs)
        var bestK = -1
        var bestDeg = Int.MAX_VALUE
        var bestRanged: RangedBounds? = null
        for (k in 0 until n) {
            val ref = refs[k]
            if (!Term.isReal(ref)) continue
            val r = Term.realVar(ref)
            if (eliminated[r] || columns.isRealEliminated(r) || columns.isRealFixed(r)) continue
            val deg = occ.realDegree(r)
            if (deg <= 1 || deg >= bestDeg) continue
            // Replacing the equality by an (n - 1)-term ranged row and eliminating r from (deg - 1) other rows
            // incurs net fill-in (n - 2) * (deg - 1) - 1 = (n - 1) * (deg - 1) - deg.
            val fillIn = (n - 1).toLong() * (deg - 1).toLong() - deg.toLong()
            if (fillIn > REAL_ELIM_MAX_FILL_IN) continue
            val loR = columns.realLower(r)
            val hiR = columns.realUpper(r)
            if (loR >= hiR || (!loR.isFinite() && !hiR.isFinite())) continue
            val a = coeffs[k]
            var maxAbsRest = 0.0
            for (j in 0 until n) {
                if (j == k) continue
                val ac = abs(coeffs[j])
                if (ac > maxAbsRest) maxAbsRest = ac
            }
            if (abs(a) < minPivot ||
                targetRowEquilLower(maxAbsRest) < rowEquil ||
                !hasFiniteQuotients(rhs, coeffs, k, a)
            ) {
                continue
            }
            val cR = objState.real[r]
            if (cR != 0.0 && !objState.canRewrite) continue
            val ranged = computeSlackRangedBounds(rhs, a, loR, hiR, columns.absTolerance) ?: continue
            // Unclamped sample reconstruction avoids displacing substituted target rows; require the
            // replacement row's maximum possible equilibrated tolerance scale to stay within |a|
            // (with margin when ranged bounds are inexact) so r stays inside [loR - e, hiR + e].
            val replEquilUpper = replacementEquilUpper(maxAbsRest)
            val boundSafety = if (ranged.exact) 1.0 else 1.0 - REAL_ELIM_SHIFT_ERROR_FRACTION
            if (!replEquilUpper.isFinite() || replEquilUpper > boundSafety * abs(a)) continue
            bestK = k
            bestDeg = deg
            bestRanged = ranged
        }
        if (bestK < 0) return false
        val r = Term.realVar(refs[bestK])
        val aR = coeffs[bestK]
        val cR = objState.real[r]
        val objUpdate = if (cR != 0.0) {
            computeObjectiveUpdate(r, bestK, refs, coeffs, rhs, aR, cR, objState, columns, matrix.objectiveOffset)
                ?: return false
        } else {
            null
        }
        val targets = prepareTargets(matrix, slot, r, bestK, refs, coeffs, rhs, aR, scan) ?: return false
        if (scan.stopped) return false

        commitTargets(matrix, targets, scan, enqueueSlot)
        if (matrix.infeasible) return true
        val restRefs = IntArray(n - 1)
        val restCoeffs = DoubleArray(n - 1)
        val negRestCoeffs = DoubleArray(n - 1)
        var w = 0
        for (j in 0 until n) {
            if (j == bestK) continue
            restRefs[w] = refs[j]
            restCoeffs[w] = coeffs[j]
            negRestCoeffs[w] = MatrixColumns.normalizeZero(-coeffs[j])
            w++
        }
        val ranged = checkNotNull(bestRanged)
        val replacement = MatrixRow.ofDouble(restRefs, restCoeffs, lower = ranged.lower, upper = ranged.upper)
        matrix.replaceRow(slot, replacement, foldSingleVar = false, control = scan)
        if (objUpdate != null) objState.apply(r, objUpdate, matrix)
        steps.add(
            RebuildStep.RealAffineValue(
                variable = r,
                constTerm = rhs,
                termRefs = restRefs,
                termCoeffs = negRestCoeffs,
                divisor = aR,
                clampLower = columns.realLower(r),
                clampUpper = columns.realUpper(r),
                sampleBoundSlack = columns.absTolerance,
            ),
        )
        eliminated.set(r)
        enqueueNeighborEqualities(restRefs, matrix, scan, enqueueSlot)
        return true
    }

    private fun trySubstituteDoubleton(
        matrix: PresolveMatrix,
        slot: Int,
        refs: IntArray,
        coeffs: DoubleArray,
        rhs: Double,
        objState: ObjectiveState,
        eliminated: Bits,
        steps: ArrayList<RebuildStep>,
        scan: PresolveScan,
        enqueueSlot: (Int) -> Unit,
    ): Boolean {
        val columns = matrix.columns
        // Prefer larger |a_r| so |a_s / a_r| <= 1.0 (zero tolerance amplification and zero coefficient growth).
        val firstOrder = if (abs(coeffs[0]) >= abs(coeffs[1])) intArrayOf(0, 1) else intArrayOf(1, 0)
        for (p in firstOrder) {
            val sIdx = 1 - p
            val pRef = refs[p]
            val sRef = refs[sIdx]
            if (!Term.isReal(pRef)) continue
            val r = Term.realVar(pRef)
            if (eliminated[r] || columns.isRealEliminated(r) || columns.isRealFixed(r)) continue
            val aR = coeffs[p]
            val aS = coeffs[sIdx]
            if (abs(aR) < REAL_ELIM_MIN_PIVOT_ABS || !hasFiniteQuotients(rhs, coeffs, p, aR)) continue
            val impliedFree = isImpliedFreeReal(r, p, refs, coeffs, rhs, columns)
            // Transferring bounds requires |a_s| <= |a_r| <= REAL_ELIM_DOUBLETON_MAX_RATIO * |a_s| so neither
            // reconstruction nor the transferred bound amplifies tolerance excessively, and s must be real.
            if (!impliedFree && (abs(aR) < abs(aS) || abs(aR) > REAL_ELIM_DOUBLETON_MAX_RATIO * abs(aS) ||
                    !Term.isReal(sRef))
            ) {
                continue
            }
            if (impliedFree && abs(aR) < REAL_ELIM_PIVOT_RATIO * maxOf(abs(aR), abs(aS))) continue
            val cR = objState.real[r]
            if (cR != 0.0 && !objState.canRewrite) continue
            val objUpdate = if (cR != 0.0) {
                computeObjectiveUpdate(r, p, refs, coeffs, rhs, aR, cR, objState, columns, matrix.objectiveOffset)
                    ?: continue
            } else {
                null
            }
            val loR = columns.realLower(r)
            val hiR = columns.realUpper(r)
            var transferLo = Double.NEGATIVE_INFINITY
            var transferHi = Double.POSITIVE_INFINITY
            if (!impliedFree) {
                val maxTransferErr = columns.absTolerance * REAL_ELIM_SHIFT_ERROR_FRACTION
                val sameSign = (aR > 0.0) == (aS > 0.0)
                if (sameSign) {
                    if (hiR.isFinite()) {
                        transferLo = safeDoubletonBound(rhs, aR, hiR, aS, isLower = true, maxTransferErr)
                        if (!transferLo.isFinite()) continue
                    }
                    if (loR.isFinite()) {
                        transferHi = safeDoubletonBound(rhs, aR, loR, aS, isLower = false, maxTransferErr)
                        if (!transferHi.isFinite()) continue
                    }
                } else {
                    if (loR.isFinite()) {
                        transferLo = safeDoubletonBound(rhs, aR, loR, aS, isLower = true, maxTransferErr)
                        if (!transferLo.isFinite()) continue
                    }
                    if (hiR.isFinite()) {
                        transferHi = safeDoubletonBound(rhs, aR, hiR, aS, isLower = false, maxTransferErr)
                        if (!transferHi.isFinite()) continue
                    }
                }
                // Refuse bound transfer if it would cross s's existing bounds within the doubleton's own slack band,
                // leaving borderline feasible doubletons to the LP solver instead of risking false infeasibility.
                val s = Term.realVar(sRef)
                val rowScale = maxOf(1.0, 2.0 * maxOf(abs(aR), abs(aS)))
                val transferSlack = (abs(aR) * columns.absTolerance + columns.absTolerance * rowScale) / abs(aS)
                val curLoS = columns.realLower(s)
                val curHiS = columns.realUpper(s)
                if ((transferLo.isFinite() && curHiS.isFinite() && transferLo > curHiS - transferSlack) ||
                    (transferHi.isFinite() && curLoS.isFinite() && transferHi < curLoS + transferSlack)
                ) {
                    continue
                }
            }
            val targets = prepareTargets(matrix, slot, r, p, refs, coeffs, rhs, aR, scan) ?: continue
            if (scan.stopped) return false

            if (!impliedFree) {
                val s = Term.realVar(sRef)
                if (transferLo.isFinite()) matrix.tightenRealLower(s, transferLo, scan)
                if (!matrix.infeasible && transferHi.isFinite()) matrix.tightenRealUpper(s, transferHi, scan)
                if (matrix.infeasible) return true
            }
            commitTargets(matrix, targets, scan, enqueueSlot)
            if (matrix.infeasible) return true
            matrix.tombstone(slot, scan)
            if (objUpdate != null) objState.apply(r, objUpdate, matrix)
            steps.add(
                RebuildStep.RealAffineValue(
                    variable = r,
                    constTerm = rhs,
                    termRefs = intArrayOf(sRef),
                    termCoeffs = doubleArrayOf(MatrixColumns.normalizeZero(-aS)),
                    divisor = aR,
                    clampLower = loR,
                    clampUpper = hiR,
                ),
            )
            eliminated.set(r)
            if (Term.isReal(sRef)) {
                enqueueNeighborEqualities(intArrayOf(sRef), matrix, scan, enqueueSlot)
            }
            return true
        }
        return false
    }

    private fun trySubstituteImpliedFree(
        matrix: PresolveMatrix,
        slot: Int,
        refs: IntArray,
        coeffs: DoubleArray,
        rhs: Double,
        rowMaxAbs: Double,
        objState: ObjectiveState,
        eliminated: Bits,
        steps: ArrayList<RebuildStep>,
        scan: PresolveScan,
        enqueueSlot: (Int) -> Unit,
    ): Boolean {
        val columns = matrix.columns
        val occ = matrix.occurrences
        val n = refs.size
        val minPivot = maxOf(REAL_ELIM_PIVOT_RATIO * rowMaxAbs, REAL_ELIM_MIN_PIVOT_ABS)
        // Pick the smallest-degree eligible implied-free real column in this equality.
        var bestK = -1
        var bestDeg = Int.MAX_VALUE
        for (k in 0 until n) {
            val ref = refs[k]
            if (!Term.isReal(ref)) continue
            val r = Term.realVar(ref)
            if (eliminated[r] || columns.isRealEliminated(r) || columns.isRealFixed(r)) continue
            if (abs(coeffs[k]) < minPivot || !hasFiniteQuotients(rhs, coeffs, k, coeffs[k])) continue
            val deg = occ.realDegree(r)
            if (deg <= 1 || deg >= bestDeg) continue
            val fillIn = (n - 1).toLong() * (deg - 1).toLong() - (n.toLong() + deg.toLong() - 1L)
            if (fillIn > REAL_ELIM_MAX_FILL_IN) continue
            val cR = objState.real[r]
            if (cR != 0.0 && !objState.canRewrite) continue
            if (!isImpliedFreeReal(r, k, refs, coeffs, rhs, columns)) continue
            bestK = k
            bestDeg = deg
        }
        if (bestK < 0) return false

        val r = Term.realVar(refs[bestK])
        val aR = coeffs[bestK]
        val cR = objState.real[r]
        val objUpdate = if (cR != 0.0) {
            computeObjectiveUpdate(r, bestK, refs, coeffs, rhs, aR, cR, objState, columns, matrix.objectiveOffset)
                ?: return false
        } else {
            null
        }
        val targets = prepareTargets(matrix, slot, r, bestK, refs, coeffs, rhs, aR, scan) ?: return false
        if (scan.stopped) return false

        commitTargets(matrix, targets, scan, enqueueSlot)
        if (matrix.infeasible) return true
        matrix.tombstone(slot, scan)
        if (objUpdate != null) objState.apply(r, objUpdate, matrix)
        val (restRefs, negRestCoeffs) = extractComplementTerms(refs, coeffs, bestK)
        steps.add(
            RebuildStep.RealAffineValue(
                variable = r,
                constTerm = rhs,
                termRefs = restRefs,
                termCoeffs = negRestCoeffs,
                divisor = aR,
                clampLower = columns.realLower(r),
                clampUpper = columns.realUpper(r),
                sampleBoundSlack = columns.absTolerance,
            ),
        )
        eliminated.set(r)
        enqueueNeighborEqualities(restRefs, matrix, scan, enqueueSlot)
        return true
    }

    private fun prepareTargets(
        matrix: PresolveMatrix,
        defSlot: Int,
        r: Int,
        pivotIdx: Int,
        defRefs: IntArray,
        defCoeffs: DoubleArray,
        defRhs: Double,
        aR: Double,
        scan: PresolveScan,
    ): List<RewrittenTarget>? {
        val columns = matrix.columns
        if (columns.relTolerance > 0.0 && defRhs != 0.0) return null
        val liveSlots = matrix.liveRealSlots(r, scan)
        if (scan.stopped) return null
        val shiftBudget = columns.absTolerance * REAL_ELIM_SHIFT_ERROR_FRACTION
        var defMaxAbs = 0.0
        for (k in defCoeffs.indices) {
            val ac = abs(defCoeffs[k])
            if (ac > defMaxAbs) defMaxAbs = ac
        }
        val defEquil = sourceRowEquilScale(defMaxAbs)
        val out = ArrayList<RewrittenTarget>(maxOf(0, liveSlots.size - 1))
        val pivotRef = Term.ofRealVar(r)

        for (qSlot in liveSlots) {
            if (qSlot == defSlot) continue
            if (scan.poll()) return null
            if (!matrix.isRow(qSlot)) return null
            val qRow = matrix.readRow(qSlot, scan) ?: return null
            if (!isSubstitutableTarget(qRow)) return null
            val qDbl = qRow.inDoubles()
            val qRefs = qRow.refs
            val qCoeffs = qDbl.coeffs
            val qPos = qRow.indexOfRef(pivotRef)
            if (qPos < 0) continue
            val aQR = qCoeffs[qPos]
            if (!aQR.isFinite() || aQR == 0.0) return null
            val mult = aQR / aR
            if (!mult.isFinite() || abs(mult) > REAL_ELIM_MAX_MULTIPLIER) return null
            val multExact = isExactProduct(mult, aR, aQR)

            var oldMaxAbs = 0.0
            for (k in qCoeffs.indices) {
                val ac = abs(qCoeffs[k])
                if (!ac.isFinite()) return null
                if (ac > oldMaxAbs) oldMaxAbs = ac
            }
            val oldEquil = sourceRowEquilScale(oldMaxAbs)
            val scaledDefEquil = abs(mult) * defEquil
            if (!scaledDefEquil.isFinite() || scaledDefEquil > oldEquil) return null
            val scaleLimit = maxOf(NO_SCALING_MAX_MAGNITUDE, oldMaxAbs)

            val rhsShift = mult * defRhs
            if (!rhsShift.isFinite()) return null
            val newLo = if (qRow.hasLower) {
                MatrixColumns.normalizeZero(qDbl.lower - rhsShift)
            } else {
                Double.NEGATIVE_INFINITY
            }
            val newHi = if (qRow.hasUpper) {
                MatrixColumns.normalizeZero(qDbl.upper - rhsShift)
            } else {
                Double.POSITIVE_INFINITY
            }
            if ((qRow.hasLower && !newLo.isFinite()) || (qRow.hasUpper && !newHi.isFinite())) return null
            val maxBoundMag = maxOf(
                if (qRow.hasLower) abs(qDbl.lower) else 0.0,
                if (qRow.hasUpper) abs(qDbl.upper) else 0.0,
            )
            val shiftErr = if (rhsShift != 0.0) {
                4.0 * HIGHAM_U * (maxBoundMag + abs(rhsShift)) + RELAXED_ROUNDING_ERROR_FLOOR
            } else {
                0.0
            }
            if (shiftErr > shiftBudget) return null

            // Merge sorted canonical term lists: qRow - mult * defRow.
            val maxOut = qRefs.size + defRefs.size
            val outRefs = IntArray(maxOut)
            val outCoeffs = DoubleArray(maxOut)
            var outSize = 0
            var newMaxAbs = 0.0
            var droppedActivity = shiftErr
            var iq = 0
            var ip = 0
            while (iq < qRefs.size || ip < defRefs.size) {
                if (ip == pivotIdx) {
                    ip++
                    continue
                }
                if (iq == qPos) {
                    iq++
                    continue
                }
                val keyQ = if (iq < qRefs.size) MatrixRow.canonicalOrderKey(qRefs[iq]) else Long.MAX_VALUE
                val keyP = if (ip < defRefs.size) MatrixRow.canonicalOrderKey(defRefs[ip]) else Long.MAX_VALUE
                when {
                    keyQ == keyP -> {
                        val oldC = qCoeffs[iq]
                        val subC = mult * defCoeffs[ip]
                        val v = oldC - subC
                        if (!v.isFinite()) return null
                        val mag = maxOf(abs(oldC), abs(subC))
                        val termExact = multExact &&
                            isExactProduct(mult, defCoeffs[ip], subC) &&
                            isExactDiff(oldC, subC, v)
                        if (!termExact) {
                            val vBound = maxAbsColumnBound(qRefs[iq], columns)
                            val roundErr = 4.0 * HIGHAM_U * mag + RELAXED_ROUNDING_ERROR_FLOOR
                            val actErr = roundErr * vBound
                            if (!vBound.isFinite() || !actErr.isFinite() || droppedActivity + actErr > shiftBudget) {
                                return null
                            }
                            droppedActivity += actErr
                        }
                        val canDrop = if (v == 0.0) {
                            true
                        } else if (abs(v) <= REAL_ELIM_ZERO_CANCEL_REL * mag) {
                            val vBound = maxAbsColumnBound(qRefs[iq], columns)
                            val actErr = abs(v) * vBound
                            if (vBound.isFinite() && actErr.isFinite() && droppedActivity + actErr <= shiftBudget) {
                                droppedActivity += actErr
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                        if (!canDrop) {
                            val av = abs(v)
                            if (av > scaleLimit) return null
                            if (av > newMaxAbs) newMaxAbs = av
                            outRefs[outSize] = qRefs[iq]
                            outCoeffs[outSize] = MatrixColumns.normalizeZero(v)
                            outSize++
                        }
                        iq++
                        ip++
                    }
                    keyQ < keyP -> {
                        val v = qCoeffs[iq]
                        val av = abs(v)
                        if (av > scaleLimit) return null
                        if (av > newMaxAbs) newMaxAbs = av
                        outRefs[outSize] = qRefs[iq]
                        outCoeffs[outSize] = MatrixColumns.normalizeZero(v)
                        outSize++
                        iq++
                    }
                    else -> {
                        val v = -mult * defCoeffs[ip]
                        if (!v.isFinite()) return null
                        val termExact = multExact && isExactProduct(mult, defCoeffs[ip], -v)
                        if (!termExact) {
                            val vBound = maxAbsColumnBound(defRefs[ip], columns)
                            val roundErr = 3.0 * HIGHAM_U * abs(v) + RELAXED_ROUNDING_ERROR_FLOOR
                            val actErr = roundErr * vBound
                            if (!vBound.isFinite() || !actErr.isFinite() || droppedActivity + actErr > shiftBudget) {
                                return null
                            }
                            droppedActivity += actErr
                        }
                        if (v != 0.0) {
                            val av = abs(v)
                            if (av > scaleLimit) return null
                            if (av > newMaxAbs) newMaxAbs = av
                            outRefs[outSize] = defRefs[ip]
                            outCoeffs[outSize] = MatrixColumns.normalizeZero(v)
                            outSize++
                        }
                        ip++
                    }
                }
            }
            if (outSize == 0) {
                val combinedSlack = 2.0 * (oldEquil + scaledDefEquil) * columns.absTolerance
                if ((qRow.hasLower && newLo > 0.0 && newLo <= combinedSlack) ||
                    (qRow.hasUpper && newHi < 0.0 && -newHi <= combinedSlack)
                ) {
                    return null
                }
            } else {
                val newEquil = targetRowEquilLower(newMaxAbs)
                if (newEquil < oldEquil || scaledDefEquil > newEquil) return null
            }
            val rewritten = MatrixRow.ofDouble(
                refs = if (outSize == outRefs.size) outRefs else outRefs.copyOf(outSize),
                coeffs = if (outSize == outCoeffs.size) outCoeffs else outCoeffs.copyOf(outSize),
                lower = newLo,
                upper = newHi,
            )
            out.add(RewrittenTarget(qSlot, rewritten))
        }
        return out
    }

    private fun sourceRowEquilScale(maxAbs: Double): Double =
        if (maxAbs in NO_SCALING_MIN_MAGNITUDE..NO_SCALING_MAX_MAGNITUDE) 1.0 else maxOf(1.0, maxAbs)

    private fun targetRowEquilLower(maxAbs: Double): Double =
        if (maxAbs in NO_SCALING_MIN_MAGNITUDE..NO_SCALING_MAX_MAGNITUDE) 1.0 else maxAbs

    // Upper bound on `2^-rowExp` after power-of-two equilibration (row exponents are non-decreasing after pass 1).
    private fun replacementEquilUpper(maxAbs: Double): Double {
        val exp = roundedBinaryLog(maxAbs)
        return when {
            exp <= 0 -> 1.0
            exp <= 1023 -> Double.fromBits((exp + 1023L) shl 52)
            else -> Double.POSITIVE_INFINITY
        }
    }

    private fun maxAbsColumnBound(ref: Int, columns: MatrixColumns): Double = when {
        Term.isBool(ref) -> 1.0
        Term.isInt(ref) -> {
            val v = Term.intVar(ref)
            if (!columns.hasIntLower(v) || !columns.hasIntUpper(v)) {
                Double.POSITIVE_INFINITY
            } else {
                maxOf(abs(columns.intLower(v).toDouble()), abs(columns.intUpper(v).toDouble()))
            }
        }
        else -> {
            val r = Term.realVar(ref)
            val lo = columns.realLower(r)
            val hi = columns.realUpper(r)
            if (!lo.isFinite() || !hi.isFinite()) Double.POSITIVE_INFINITY else maxOf(abs(lo), abs(hi))
        }
    }

    private fun commitTargets(
        matrix: PresolveMatrix,
        targets: List<RewrittenTarget>,
        scan: PresolveScan,
        enqueueSlot: (Int) -> Unit,
    ) {
        for (target in targets) {
            if (matrix.infeasible) return
            val fold = target.row.size == 0
            val kept = matrix.replaceRow(target.slot, target.row, foldSingleVar = fold, control = scan)
            if (kept && isCandidateEquality(target.row)) {
                enqueueSlot(target.slot)
            }
        }
    }

    private fun hasFiniteQuotients(rhs: Double, coeffs: DoubleArray, pivotIdx: Int, aR: Double): Boolean {
        if (!(rhs / aR).isFinite()) return false
        for (k in coeffs.indices) {
            if (k == pivotIdx) continue
            if (!(coeffs[k] / aR).isFinite()) return false
        }
        return true
    }

    // Outward-rounded bound transfer `(rhs - aR * boundR) / aS`, accounting for intermediate product and
    // subtraction error; returns NaN when cancellation error exceeds [maxError].
    private fun safeDoubletonBound(
        rhs: Double,
        aR: Double,
        boundR: Double,
        aS: Double,
        isLower: Boolean,
        maxError: Double,
    ): Double {
        val prod = aR * boundR
        if (!prod.isFinite()) return Double.NaN
        val num = rhs - prod
        if (!num.isFinite()) return Double.NaN
        val numErr = 3.0 * HIGHAM_U * (abs(rhs) + abs(prod)) + RELAXED_ROUNDING_ERROR_FLOOR
        if (!numErr.isFinite() || numErr / abs(aS) > maxError) return Double.NaN
        val safeNum = if (isLower == (aS > 0.0)) num - numErr else num + numErr
        val raw = safeNum / aS
        if (!raw.isFinite()) return Double.NaN
        return if (isLower) raw.nextDown() else raw.nextUp()
    }

    // Exact binary64 product check via Dekker splitting: true iff a * b == prod with zero rounding error.
    private fun isExactProduct(a: Double, b: Double, prod: Double): Boolean {
        if (a == 0.0 || b == 0.0) return prod == 0.0
        if (!prod.isFinite()) return false
        val aa = abs(a)
        val ab = abs(b)
        if (aa !in REAL_ELIM_DEKKER_MIN..REAL_ELIM_DEKKER_MAX ||
            ab !in REAL_ELIM_DEKKER_MIN..REAL_ELIM_DEKKER_MAX
        ) {
            return false
        }
        val ca = VELTKAMP_SPLIT * a
        val ah = ca - (ca - a)
        val al = a - ah
        val cb = VELTKAMP_SPLIT * b
        val bh = cb - (cb - b)
        val bl = b - bh
        val err = ((ah * bh - prod) + ah * bl + al * bh) + al * bl
        return err == 0.0
    }

    // Exact binary64 addition check (Knuth TwoSum): true iff a + b == sum with zero rounding error.
    private fun isExactSum(a: Double, b: Double, sum: Double): Boolean {
        if (!sum.isFinite()) return false
        val bEff = sum - a
        val aEff = sum - bEff
        val err = (a - aEff) + (b - bEff)
        return err == 0.0
    }

    // Exact binary64 subtraction check (Knuth TwoSum): true iff a - b == diff with zero rounding error.
    private fun isExactDiff(a: Double, b: Double, diff: Double): Boolean {
        if (!diff.isFinite()) return false
        val bEff = a - diff
        val aEff = diff + bEff
        val err = (a - aEff) + (bEff - b)
        return err == 0.0
    }

    private fun computeObjectiveUpdate(
        r: Int,
        pivotIdx: Int,
        refs: IntArray,
        coeffs: DoubleArray,
        rhs: Double,
        aR: Double,
        cR: Double,
        objState: ObjectiveState,
        columns: MatrixColumns,
        currentOffset: Double,
    ): ObjectiveUpdate? {
        val ratio = cR / aR
        if (!ratio.isFinite()) return null
        val ratioExact = isExactProduct(ratio, aR, cR)
        val constDelta = ratio * rhs
        if (!constDelta.isFinite()) return null
        val nextOffset = currentOffset + constDelta
        if (!nextOffset.isFinite()) return null
        val objErrBudget = columns.absTolerance * REAL_ELIM_SHIFT_ERROR_FRACTION
        val constErr = if (ratioExact && isExactProduct(ratio, rhs, constDelta)) {
            0.0
        } else {
            3.0 * HIGHAM_U * abs(constDelta) + RELAXED_ROUNDING_ERROR_FLOOR
        }
        val accumErr = if (isExactSum(currentOffset, constDelta, nextOffset)) {
            0.0
        } else {
            HIGHAM_U * (abs(currentOffset) + abs(constDelta) + abs(nextOffset)) + RELAXED_ROUNDING_ERROR_FLOOR
        }
        val stepOffsetErr = constErr + accumErr
        var totalErr = objState.offsetErrAcc + stepOffsetErr
        if (!totalErr.isFinite() || totalErr > objErrBudget) return null
        val realVars = IntArrayList()
        val realVals = ArrayList<Double>()
        val intVars = IntArrayList()
        val intVals = LongArrayList()
        val boolVars = IntArrayList()
        val boolVals = LongArrayList()
        for (k in refs.indices) {
            if (k == pivotIdx) continue
            val ref = refs[k]
            val prod = ratio * coeffs[k]
            if (!prod.isFinite()) return null
            when {
                Term.isReal(ref) -> {
                    val j = Term.realVar(ref)
                    if (j == r) return null
                    val oldC = objState.real[j]
                    val next = oldC - prod
                    if (!next.isFinite()) return null
                    val termExact = ratioExact &&
                        isExactProduct(ratio, coeffs[k], prod) &&
                        isExactDiff(oldC, prod, next)
                    if (!termExact) {
                        val vBound = maxAbsColumnBound(ref, columns)
                        if (!vBound.isFinite()) return null
                        val termErr = 4.0 * HIGHAM_U * (abs(oldC) + abs(prod)) + RELAXED_ROUNDING_ERROR_FLOOR
                        val actErr = termErr * vBound
                        if (!actErr.isFinite() || totalErr + actErr > objErrBudget) return null
                        totalErr += actErr
                    }
                    realVars.add(j)
                    realVals.add(MatrixColumns.normalizeZero(next))
                }
                Term.isInt(ref) -> {
                    val v = Term.intVar(ref)
                    if (v !in objState.ints.indices) return null
                    val delta = exactLongDelta(ratioExact, ratio, coeffs[k], prod) ?: return null
                    val next = try {
                        subExact(objState.ints[v], delta)
                    } catch (_: CheckedLongOverflowException) {
                        return null
                    }
                    intVars.add(v)
                    intVals.add(next)
                }
                else -> {
                    val lit = Term.lit(ref)
                    if (!Lit.isPositive(lit)) return null
                    val b = Lit.variable(lit)
                    if (b !in objState.bools.indices) return null
                    val delta = exactLongDelta(ratioExact, ratio, coeffs[k], prod) ?: return null
                    val next = try {
                        subExact(objState.bools[b], delta)
                    } catch (_: CheckedLongOverflowException) {
                        return null
                    }
                    boolVars.add(b)
                    boolVals.add(next)
                }
            }
        }
        return ObjectiveUpdate(
            realVars = realVars.toIntArray(),
            realVals = DoubleArray(realVals.size) { realVals[it] },
            intVars = intVars.toIntArray(),
            intVals = intVals.toLongArray(),
            boolVars = boolVars.toIntArray(),
            boolVals = boolVals.toLongArray(),
            constDelta = constDelta,
            offsetErr = stepOffsetErr,
        )
    }

    private fun exactLongDelta(ratioExact: Boolean, ratio: Double, coeff: Double, prod: Double): Long? {
        if (!ratioExact || !isExactProduct(ratio, coeff, prod)) return null
        if (prod != floor(prod) || abs(prod) > MAX_EXACT_INTEGER.toDouble()) return null
        return prod.toLong()
    }

    private fun extractComplementTerms(
        refs: IntArray,
        coeffs: DoubleArray,
        pivotIdx: Int,
    ): Pair<IntArray, DoubleArray> {
        val n = refs.size - 1
        val outRefs = IntArray(n)
        val outCoeffs = DoubleArray(n)
        var w = 0
        for (k in refs.indices) {
            if (k == pivotIdx) continue
            outRefs[w] = refs[k]
            outCoeffs[w] = MatrixColumns.normalizeZero(-coeffs[k])
            w++
        }
        return outRefs to outCoeffs
    }

    private fun enqueueNeighborEqualities(
        refs: IntArray,
        matrix: PresolveMatrix,
        scan: PresolveScan,
        enqueueSlot: (Int) -> Unit,
    ) {
        val occ = matrix.occurrences
        for (ref in refs) {
            if (!Term.isReal(ref)) continue
            val v = Term.realVar(ref)
            if (occ.realDegree(v) <= 2) {
                for (s in matrix.liveRealSlots(v, scan)) {
                    enqueueSlot(s)
                }
            }
        }
    }
}
