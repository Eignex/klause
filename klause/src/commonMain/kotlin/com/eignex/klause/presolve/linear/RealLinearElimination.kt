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
import com.eignex.klause.util.isExactProduct
import com.eignex.klause.util.isExactSum
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// Pure binary64 LP presolve reductions over real columns under a positive feasibility tolerance:
// - column-singleton equalities (free, implied-free, and slack-column conversion to inequality),
// - doubleton equalities with pivot ratio <= 1 and bound transfer,
// - implied-free real column multi-aggregation with fill-in and conditioning caps,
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
    ): MatrixPassResult = withoutPass(matrix, cursor, control) ?: PresolveScan(control).use { scan ->
        val elimination =
            Elimination(matrix, scan, ObjectiveState(matrix, objective, objectiveRealCoeffs, allowObjectiveRewrite))
        for (slot in 0 until matrix.slotCount) {
            if ((slot and 63) == 0 && scan.poll()) return@use MatrixPassResult.INTERRUPTED
            elimination.enqueueIfEquality(slot)
        }
        elimination.solveEqualities()
        elimination.finish(cursor)
    }

    fun projectSingletonInequalitiesOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objective: LinearObjective?,
        objectiveRealCoeffs: DoubleArray?,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult = withoutPass(matrix, cursor, control) ?: PresolveScan(control).use { scan ->
        val elimination =
            Elimination(matrix, scan, ObjectiveState(matrix, objective, objectiveRealCoeffs, canRewrite = false))
        elimination.projectSingletons()
        elimination.finish(cursor)
    }

    private fun withoutPass(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl,
    ): MatrixPassResult? = matrix.resultWithoutPass(
        cursor, control, empty = !matrix.columns.relaxesRows || matrix.numRealVars == 0,
        bools = true, ints = true, reals = true,
    )

    private class ObjectiveState(
        matrix: PresolveMatrix,
        fallback: LinearObjective?,
        fallbackReals: DoubleArray?,
        canRewrite: Boolean,
    ) {
        private val source = matrix.objective ?: fallback
        val canRewrite = canRewrite && source != null
        val real = DoubleArray(matrix.numRealVars) { r ->
            source?.realCoefficientValues?.getOrElse(r) { 0.0 } ?: fallbackReals?.getOrElse(r) { 0.0 } ?: 0.0
        }
        val ints = LongArray(matrix.numIntVars) { v -> source?.intCoefficientValues?.getOrElse(v) { 0L } ?: 0L }
        val bools = LongArray(matrix.numBoolVars) { b -> source?.boolWeightValues?.getOrElse(b) { 0L } ?: 0L }
        private var changed = false
        private var intChanged = false
        private var boolChanged = false
        var offsetErrAcc = 0.0
            private set

        fun apply(r: Int, update: ObjectiveUpdate, matrix: PresolveMatrix) {
            if (update === ObjectiveUpdate.NONE) return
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

        fun storeInto(matrix: PresolveMatrix) {
            if (!changed || source == null) return
            matrix.setObjective(
                source.copy(
                    boolWeights = if (boolChanged) bools else source.boolWeightValues,
                    intCoefficients = if (intChanged) ints else source.intCoefficientValues,
                    realCoefficients = real,
                ),
            )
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
    ) {
        companion object {
            // For a column the objective does not mention.
            val NONE = ObjectiveUpdate(
                IntArray(0), DoubleArray(0), IntArray(0), LongArray(0), IntArray(0), LongArray(0), 0.0, 0.0,
            )
        }
    }

    // A row in binary64 read as the equality `coeffs · refs = rhs`, which each of its columns may be solved from.
    private class Equality(
        val slot: Int,
        val refs: IntArray,
        val coeffs: DoubleArray,
        val rhs: Double,
        val maxAbs: Double,
    ) {
        val size: Int get() = refs.size

        fun isStablePivot(k: Int): Boolean =
            abs(coeffs[k]) >= maxOf(REAL_ELIM_PIVOT_RATIO * maxAbs, REAL_ELIM_MIN_PIVOT_ABS) && hasFiniteQuotients(k)

        fun hasFiniteQuotients(pivot: Int): Boolean {
            val a = coeffs[pivot]
            if (!(rhs / a).isFinite()) return false
            for (k in coeffs.indices) {
                if (k == pivot) continue
                if (!(coeffs[k] / a).isFinite()) return false
            }
            return true
        }

        // The real column at [pivot] in terms of the rest of the equality, clamped to its bounds.
        fun solvedFor(pivot: Int, columns: MatrixColumns): RebuildStep.RealAffineValue {
            val n = size - 1
            val restRefs = IntArray(n)
            val restCoeffs = DoubleArray(n)
            var w = 0
            for (k in refs.indices) {
                if (k == pivot) continue
                restRefs[w] = refs[k]
                restCoeffs[w] = MatrixColumns.normalizeZero(-coeffs[k])
                w++
            }
            val r = Term.realVar(refs[pivot])
            return RebuildStep.RealAffineValue(
                r, rhs, restRefs, restCoeffs, coeffs[pivot], columns.realLower(r), columns.realUpper(r),
            )
        }
    }

    // The activity error that rounded coefficients may cause before a rewrite exceeds its share of the tolerance.
    private class ErrorBudget(private val columns: MatrixColumns, var spent: Double) {
        private val limit = columns.absTolerance * REAL_ELIM_SHIFT_ERROR_FRACTION

        val isExceeded: Boolean get() = !spent.isFinite() || spent > limit

        // False, with nothing spent, when an error of [perUnit] on the coefficient of [ref] does not fit.
        fun spend(ref: Int, perUnit: Double): Boolean {
            val magnitude = columns.maxMagnitude(ref)
            val error = perUnit * magnitude
            if (!magnitude.isFinite() || !error.isFinite() || spent + error > limit) return false
            spent += error
            return true
        }
    }

    // The terms of a rewritten row, none of which may exceed [scaleLimit].
    private class MergedTerms(capacity: Int, private val scaleLimit: Double) {
        private val refs = IntArray(capacity)
        private val coeffs = DoubleArray(capacity)
        var size = 0
            private set
        var maxAbs = 0.0
            private set

        fun add(ref: Int, coeff: Double): Boolean {
            val magnitude = abs(coeff)
            if (magnitude > scaleLimit) return false
            if (magnitude > maxAbs) maxAbs = magnitude
            refs[size] = ref
            coeffs[size] = MatrixColumns.normalizeZero(coeff)
            size++
            return true
        }

        fun toRow(lower: Double, upper: Double): MatrixRow.DoubleRow =
            MatrixRow.ofDouble(refs.copyOf(size), coeffs.copyOf(size), lower, upper)
    }

    private class RangedBounds(
        val lower: Double,
        val upper: Double,
    )

    private class RewrittenTarget(
        val slot: Int,
        val row: MatrixRow.DoubleRow,
    )

    private fun isCandidateEquality(row: MatrixRow): Boolean =
        isSubstitutableTarget(row) && row.isPoint && row.hasReals && row.size >= 2

    private fun isSingleSidedRealInequality(row: MatrixRow): Boolean =
        isSubstitutableTarget(row) && (row.hasLower xor row.hasUpper) && row.size >= 2

    private fun isSubstitutableTarget(row: MatrixRow): Boolean =
        row.isUnconditional && !row.excluded && row.hasPlainSides

    // NaN when a coefficient is not finite.
    private fun maxAbs(coeffs: DoubleArray): Double {
        var largest = 0.0
        for (c in coeffs) {
            val magnitude = abs(c)
            if (!magnitude.isFinite()) return Double.NaN
            if (magnitude > largest) largest = magnitude
        }
        return largest
    }

    // The row at its only finite side, or null when a value is not finite.
    private fun equalityOf(slot: Int, row: MatrixRow): Equality? {
        val source = row.inDoubles()
        val rhs = if (row.hasUpper) source.upper else source.lower
        val largest = maxAbs(source.coeffs)
        return if (rhs.isFinite() && largest > 0.0) Equality(slot, row.refs, source.coeffs, rhs, largest) else null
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

    private fun isImpliedFreeReal(pivot: Int, eq: Equality, columns: MatrixColumns): Boolean {
        val r = Term.realVar(eq.refs[pivot])
        val loR = columns.realLower(r)
        val hiR = columns.realUpper(r)
        if (!loR.isFinite() && !hiR.isFinite()) return true
        val gamma = (eq.size + 2).toDouble() * HIGHAM_U
        if (gamma >= 0.01) return false
        var minSum = 0.0
        var maxSum = 0.0
        var minMag = 0.0
        var maxMag = 0.0
        for (k in 0 until eq.size) {
            if (k == pivot) continue
            val c = eq.coeffs[k]
            val rising = c > 0.0
            val loEnd = c * columnEnd(eq.refs[k], lower = rising, columns)
            val hiEnd = c * columnEnd(eq.refs[k], lower = !rising, columns)
            minSum += loEnd
            minMag += abs(loEnd)
            maxSum += hiEnd
            maxMag += abs(hiEnd)
        }

        // `rhs - rest` at one end of the rest, moved outward by its rounding error. Not finite when the end is not.
        fun solvedEnd(sum: Double, magnitude: Double, sign: Double): Double {
            val rest = sum + sign * (gamma * magnitude + RELAXED_ROUNDING_ERROR_FLOOR)
            val subErr = 2.0 * HIGHAM_U * (abs(eq.rhs) + magnitude) + RELAXED_ROUNDING_ERROR_FLOOR
            return (eq.rhs - rest) - sign * subErr
        }
        val least = solvedEnd(maxSum, maxMag, 1.0)
        val greatest = solvedEnd(minSum, minMag, -1.0)
        val a = eq.coeffs[pivot]
        val impliedLo = ((if (a > 0.0) least else greatest) / a).nextDown()
        val impliedHi = ((if (a > 0.0) greatest else least) / a).nextUp()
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
        var maxProdMag = abs(rhs)
        var exact = true

        // `rhs - a * end`, or `open` at an infinite end. A finite end whose image overflows gives NaN.
        fun imageOf(end: Double, open: Double): Double {
            if (!end.isFinite()) return open
            val p = a * end
            val image = MatrixColumns.normalizeZero(rhs - p)
            if (!p.isFinite() || !image.isFinite()) return Double.NaN
            if (!isExactProduct(a, end, p) || !isExactSum(rhs, -p, image)) exact = false
            maxProdMag = maxOf(maxProdMag, abs(p))
            return image
        }
        val newLo = imageOf(if (a > 0.0) hiR else loR, Double.NEGATIVE_INFINITY)
        val newHi = imageOf(if (a > 0.0) loR else hiR, Double.POSITIVE_INFINITY)
        if (newLo.isNaN() || newHi.isNaN()) return null
        val shiftErr = if (exact) 0.0 else 4.0 * HIGHAM_U * maxProdMag + RELAXED_ROUNDING_ERROR_FLOOR
        if (shiftErr > absTolerance * REAL_ELIM_SHIFT_ERROR_FRACTION) return null
        return RangedBounds(newLo, newHi)
    }

    // One invocation over a matrix: the columns solved so far and the equalities still to try.
    private class Elimination(
        private val matrix: PresolveMatrix,
        private val scan: PresolveScan,
        private val objective: ObjectiveState,
    ) {
        private val columns = matrix.columns
        private val occ = matrix.occurrences
        private val eliminated = Bits(matrix.numRealVars)
        private val queuedSlot = Bits(maxOf(1, matrix.slotCount))
        private val queue = IntArrayDeque()
        private val steps = ArrayList<RebuildStep>()

        fun enqueueIfEquality(slot: Int) {
            if (slot !in 0 until matrix.slotCount || slot >= queuedSlot.size) return
            if (queuedSlot[slot]) return
            val row = matrix.rowOrNull(slot) ?: return
            if (isCandidateEquality(row)) {
                queuedSlot.set(slot)
                queue.addLast(slot)
            }
        }

        fun solveEqualities() {
            while (queue.isNotEmpty() && !matrix.infeasible) {
                if (scan.poll()) break
                val slot = queue.removeFirst()
                if (slot < queuedSlot.size) queuedSlot.clear(slot)
                val row = matrix.readRow(slot, scan) ?: continue
                if (isCandidateEquality(row)) solve(equalityOf(slot, row) ?: continue)
            }
        }

        fun projectSingletons() {
            for (r in 0 until matrix.numRealVars) {
                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                if (scan.poll()) break
                if (!isOpen(r) || occ.realDegree(r) != 1 || objective.real[r] != 0.0) continue
                val slot = matrix.liveRealSlots(r, scan).singleOrNull() ?: continue
                val row = matrix.readRow(slot, scan) ?: continue
                if (!isSingleSidedRealInequality(row)) continue
                val pivot = row.indexOfRef(Term.ofRealVar(r))
                if (pivot < 0) continue
                val eq = equalityOf(slot, row) ?: continue
                val relaxingSideOpen = if (row.hasUpper == (eq.coeffs[pivot] > 0.0)) {
                    columns.realLower(r) == Double.NEGATIVE_INFINITY
                } else {
                    columns.realUpper(r) == Double.POSITIVE_INFINITY
                }
                if (!relaxingSideOpen || !eq.isStablePivot(pivot)) continue
                matrix.tombstone(slot, scan)
                record(eq.solvedFor(pivot, columns))
            }
        }

        fun finish(cursor: MatrixChangeCursor): MatrixPassResult {
            if (steps.isNotEmpty()) {
                matrix.pushRebuild(SourceRebuilds(steps.asReversed()))
                objective.storeInto(matrix)
            }
            val interrupted = scan.stopped
            if (!interrupted) matrix.syncCursor(cursor)
            return MatrixPassResult(
                changed = steps.isNotEmpty() || matrix.infeasible,
                infeasible = matrix.infeasible,
                interrupted = interrupted,
            )
        }

        private fun solve(eq: Equality) {
            if (eliminateImpliedFreeSingleton(eq) || matrix.infeasible || scan.stopped) return
            if (eq.size == 2 && substituteDoubleton(eq)) return
            if (eq.size in 3..REAL_ELIM_MAX_ROW_LEN && substituteImpliedFree(eq)) return
            if (columns.relTolerance == 0.0) eliminateSlackColumn(eq)
        }

        private fun isOpen(r: Int): Boolean =
            !eliminated[r] && !columns.isRealEliminated(r) && !columns.isRealFixed(r)

        private fun isSingletonOf(slot: Int, r: Int): Boolean =
            isOpen(r) && occ.realDegree(r) == 1 && matrix.liveRealSlots(r, scan).singleOrNull() == slot

        private fun record(solved: RebuildStep.RealAffineValue) {
            steps.add(solved)
            eliminated.set(solved.variable)
        }

        // Drops the equality with the column it solves for.
        private fun eliminate(eq: Equality, pivot: Int, update: ObjectiveUpdate) {
            val solved = eq.solvedFor(pivot, columns)
            matrix.tombstone(eq.slot, scan)
            objective.apply(solved.variable, update, matrix)
            record(solved)
            for (ref in solved.termRefs) {
                if (!Term.isReal(ref)) continue
                val v = Term.realVar(ref)
                if (occ.realDegree(v) <= 2) {
                    for (slot in matrix.liveRealSlots(v, scan)) enqueueIfEquality(slot)
                }
            }
        }

        // A free or implied-free column singleton: drops row and column, zero fill-in.
        private fun eliminateImpliedFreeSingleton(eq: Equality): Boolean {
            for (k in 0 until eq.size) {
                val ref = eq.refs[k]
                if (!Term.isReal(ref) || !isSingletonOf(eq.slot, Term.realVar(ref))) continue
                if (!eq.isStablePivot(k) || !isImpliedFreeReal(k, eq, columns)) continue
                val update = objectiveUpdate(k, eq) ?: continue
                eliminate(eq, k, update)
                return true
            }
            return false
        }

        // A bounded singleton real column turns its equality into a ranged inequality.
        private fun eliminateSlackColumn(eq: Equality) {
            for (k in 0 until eq.size) {
                val ref = eq.refs[k]
                if (!Term.isReal(ref)) continue
                val r = Term.realVar(ref)
                if (objective.real[r] != 0.0 || !isSingletonOf(eq.slot, r)) continue
                val loR = columns.realLower(r)
                val hiR = columns.realUpper(r)
                if (loR >= hiR || (!loR.isFinite() && !hiR.isFinite())) continue
                val a = eq.coeffs[k]
                var maxAbsRest = 0.0
                for (j in 0 until eq.size) {
                    if (j == k) continue
                    val ac = abs(eq.coeffs[j])
                    if (ac > maxAbsRest) maxAbsRest = ac
                }
                if (abs(a) > maxOf(1.0, maxAbsRest) ||
                    targetRowEquilLower(maxAbsRest) < sourceRowEquilScale(eq.maxAbs) || !eq.isStablePivot(k)
                ) {
                    continue
                }
                val ranged = computeSlackRangedBounds(eq.rhs, a, loR, hiR, columns.absTolerance) ?: continue
                val solved = eq.solvedFor(k, columns)
                val restCoeffs = DoubleArray(eq.size - 1) { -solved.termCoeffs[it] }
                val replacement = MatrixRow.ofDouble(solved.termRefs, restCoeffs, ranged.lower, ranged.upper)
                matrix.replaceRow(eq.slot, replacement, foldSingleVar = false, control = scan)
                record(solved)
                return
            }
        }

        // Zero fill-in; drops row and column with bound transfer.
        private fun substituteDoubleton(eq: Equality): Boolean {
            // Prefer larger |a_r| so |a_s / a_r| <= 1.0 (zero tolerance amplification and zero coefficient growth).
            val firstOrder = if (abs(eq.coeffs[0]) >= abs(eq.coeffs[1])) intArrayOf(0, 1) else intArrayOf(1, 0)
            for (p in firstOrder) {
                val sRef = eq.refs[1 - p]
                if (!Term.isReal(eq.refs[p])) continue
                val r = Term.realVar(eq.refs[p])
                if (!isOpen(r)) continue
                val aR = eq.coeffs[p]
                val aS = eq.coeffs[1 - p]
                if (abs(aR) < REAL_ELIM_MIN_PIVOT_ABS || !eq.hasFiniteQuotients(p)) continue
                val impliedFree = isImpliedFreeReal(p, eq, columns)
                // Transferring bounds requires |a_s| <= |a_r| <= REAL_ELIM_DOUBLETON_MAX_RATIO * |a_s| so neither
                // reconstruction nor the transferred bound amplifies tolerance excessively, and s must be real.
                if (!impliedFree && (
                        abs(aR) < abs(aS) || abs(aR) > REAL_ELIM_DOUBLETON_MAX_RATIO * abs(aS) || !Term.isReal(sRef)
                        )
                ) {
                    continue
                }
                if (impliedFree && abs(aR) < REAL_ELIM_PIVOT_RATIO * eq.maxAbs) continue
                val update = objectiveUpdate(p, eq) ?: continue
                var transferLo = Double.NEGATIVE_INFINITY
                var transferHi = Double.POSITIVE_INFINITY
                if (!impliedFree) {
                    val loR = columns.realLower(r)
                    val hiR = columns.realUpper(r)
                    val maxTransferErr = columns.absTolerance * REAL_ELIM_SHIFT_ERROR_FRACTION
                    val sameSign = (aR > 0.0) == (aS > 0.0)
                    val endForLo = if (sameSign) hiR else loR
                    val endForHi = if (sameSign) loR else hiR
                    if (endForLo.isFinite()) {
                        transferLo = safeDoubletonBound(eq.rhs, aR, endForLo, aS, isLower = true, maxTransferErr)
                        if (!transferLo.isFinite()) continue
                    }
                    if (endForHi.isFinite()) {
                        transferHi = safeDoubletonBound(eq.rhs, aR, endForHi, aS, isLower = false, maxTransferErr)
                        if (!transferHi.isFinite()) continue
                    }
                    // Refuse bound transfer if it would cross the bounds of s within the slack band of the doubleton,
                    // leaving borderline feasible doubletons to the LP solver instead of risking false infeasibility.
                    val s = Term.realVar(sRef)
                    val rowScale = maxOf(1.0, 2.0 * eq.maxAbs)
                    val transferSlack = (abs(aR) * columns.absTolerance + columns.absTolerance * rowScale) / abs(aS)
                    val curLoS = columns.realLower(s)
                    val curHiS = columns.realUpper(s)
                    if ((transferLo.isFinite() && curHiS.isFinite() && transferLo > curHiS - transferSlack) ||
                        (transferHi.isFinite() && curLoS.isFinite() && transferHi < curLoS + transferSlack)
                    ) {
                        continue
                    }
                }
                val targets = prepareTargets(eq, p) ?: continue
                if (scan.stopped) return false

                if (!impliedFree) {
                    val s = Term.realVar(sRef)
                    if (transferLo.isFinite()) matrix.tightenRealLower(s, transferLo, scan)
                    if (!matrix.infeasible && transferHi.isFinite()) matrix.tightenRealUpper(s, transferHi, scan)
                    if (matrix.infeasible) return true
                }
                commitTargets(targets)
                if (!matrix.infeasible) eliminate(eq, p, update)
                return true
            }
            return false
        }

        // General implied-free real column substitution: drops row and column within the fill-in cap.
        private fun substituteImpliedFree(eq: Equality): Boolean {
            val n = eq.size
            // Pick the smallest-degree eligible implied-free real column in this equality.
            var bestK = -1
            var bestDeg = Int.MAX_VALUE
            for (k in 0 until n) {
                val ref = eq.refs[k]
                if (!Term.isReal(ref)) continue
                val r = Term.realVar(ref)
                if (!isOpen(r) || !eq.isStablePivot(k)) continue
                val deg = occ.realDegree(r)
                if (deg <= 1 || deg >= bestDeg) continue
                val fillIn = (n - 1).toLong() * (deg - 1).toLong() - (n.toLong() + deg.toLong() - 1L)
                if (fillIn > REAL_ELIM_MAX_FILL_IN) continue
                if (objective.real[r] != 0.0 && !objective.canRewrite) continue
                if (!isImpliedFreeReal(k, eq, columns)) continue
                bestK = k
                bestDeg = deg
            }
            if (bestK < 0) return false

            val update = objectiveUpdate(bestK, eq) ?: return false
            val targets = prepareTargets(eq, bestK) ?: return false
            if (scan.stopped) return false

            commitTargets(targets)
            if (!matrix.infeasible) eliminate(eq, bestK, update)
            return true
        }

        // The rows that mention the pivot, with the equality subtracted from each. Null when one cannot take it.
        private fun prepareTargets(eq: Equality, pivot: Int): List<RewrittenTarget>? {
            if (columns.relTolerance > 0.0 && eq.rhs != 0.0) return null
            val pivotRef = eq.refs[pivot]
            val aR = eq.coeffs[pivot]
            val liveSlots = matrix.liveRealSlots(Term.realVar(pivotRef), scan)
            if (scan.stopped) return null
            val defEquil = sourceRowEquilScale(eq.maxAbs)
            val out = ArrayList<RewrittenTarget>(maxOf(0, liveSlots.size - 1))

            for (qSlot in liveSlots) {
                if (qSlot == eq.slot) continue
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

                val oldMaxAbs = maxAbs(qCoeffs)
                if (oldMaxAbs.isNaN()) return null
                val oldEquil = sourceRowEquilScale(oldMaxAbs)
                val scaledDefEquil = abs(mult) * defEquil
                if (!scaledDefEquil.isFinite() || scaledDefEquil > oldEquil) return null

                val rhsShift = mult * eq.rhs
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
                val budget = ErrorBudget(columns, shiftErr)
                if (budget.isExceeded) return null

                // Merge sorted canonical term lists: qRow - mult * defRow.
                val merged = MergedTerms(qRefs.size + eq.size, maxOf(NO_SCALING_MAX_MAGNITUDE, oldMaxAbs))
                var iq = 0
                var ip = 0
                while (iq < qRefs.size || ip < eq.size) {
                    if (ip == pivot) {
                        ip++
                        continue
                    }
                    if (iq == qPos) {
                        iq++
                        continue
                    }
                    val keyQ = if (iq < qRefs.size) MatrixRow.canonicalOrderKey(qRefs[iq]) else Long.MAX_VALUE
                    val keyP = if (ip < eq.size) MatrixRow.canonicalOrderKey(eq.refs[ip]) else Long.MAX_VALUE
                    when {
                        keyQ == keyP -> {
                            val ref = qRefs[iq]
                            val oldC = qCoeffs[iq]
                            val subC = mult * eq.coeffs[ip]
                            val v = oldC - subC
                            if (!v.isFinite()) return null
                            val mag = maxOf(abs(oldC), abs(subC))
                            val termExact = multExact &&
                                isExactProduct(mult, eq.coeffs[ip], subC) &&
                                isExactSum(oldC, -subC, v)
                            if (!termExact && !budget.spend(ref, 4.0 * HIGHAM_U * mag + RELAXED_ROUNDING_ERROR_FLOOR)) {
                                return null
                            }
                            val dropped = v == 0.0 ||
                                (abs(v) <= REAL_ELIM_ZERO_CANCEL_REL * mag && budget.spend(ref, abs(v)))
                            if (!dropped && !merged.add(ref, v)) return null
                            iq++
                            ip++
                        }
                        keyQ < keyP -> {
                            if (!merged.add(qRefs[iq], qCoeffs[iq])) return null
                            iq++
                        }
                        else -> {
                            val ref = eq.refs[ip]
                            val v = -mult * eq.coeffs[ip]
                            if (!v.isFinite()) return null
                            val termExact = multExact && isExactProduct(mult, eq.coeffs[ip], -v)
                            if (!termExact &&
                                !budget.spend(ref, 3.0 * HIGHAM_U * abs(v) + RELAXED_ROUNDING_ERROR_FLOOR)
                            ) {
                                return null
                            }
                            if (v != 0.0 && !merged.add(ref, v)) return null
                            ip++
                        }
                    }
                }
                if (merged.size == 0) {
                    val combinedSlack = 2.0 * (oldEquil + scaledDefEquil) * columns.absTolerance
                    if ((qRow.hasLower && newLo > 0.0 && newLo <= combinedSlack) ||
                        (qRow.hasUpper && newHi < 0.0 && -newHi <= combinedSlack)
                    ) {
                        return null
                    }
                } else {
                    val newEquil = targetRowEquilLower(merged.maxAbs)
                    if (newEquil < oldEquil || scaledDefEquil > newEquil) return null
                }
                out.add(RewrittenTarget(qSlot, merged.toRow(newLo, newHi)))
            }
            return out
        }

        private fun commitTargets(targets: List<RewrittenTarget>) {
            for (target in targets) {
                if (matrix.infeasible) return
                val fold = target.row.size == 0
                val kept = matrix.replaceRow(target.slot, target.row, foldSingleVar = fold, control = scan)
                if (kept) enqueueIfEquality(target.slot)
            }
        }

        // Null when the objective cannot take the solved column.
        private fun objectiveUpdate(pivot: Int, eq: Equality): ObjectiveUpdate? {
            val r = Term.realVar(eq.refs[pivot])
            val cR = objective.real[r]
            if (cR == 0.0) return ObjectiveUpdate.NONE
            if (!objective.canRewrite) return null
            val currentOffset = matrix.objectiveOffset
            val aR = eq.coeffs[pivot]
            val ratio = cR / aR
            if (!ratio.isFinite()) return null
            val ratioExact = isExactProduct(ratio, aR, cR)
            val constDelta = ratio * eq.rhs
            if (!constDelta.isFinite()) return null
            val nextOffset = currentOffset + constDelta
            if (!nextOffset.isFinite()) return null
            val constErr = if (ratioExact && isExactProduct(ratio, eq.rhs, constDelta)) {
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
            val budget = ErrorBudget(columns, objective.offsetErrAcc + stepOffsetErr)
            if (budget.isExceeded) return null
            val realVars = IntArrayList()
            val realVals = ArrayList<Double>()
            val intVars = IntArrayList()
            val intVals = LongArrayList()
            val boolVars = IntArrayList()
            val boolVals = LongArrayList()
            for (k in eq.refs.indices) {
                if (k == pivot) continue
                val ref = eq.refs[k]
                val coeff = eq.coeffs[k]
                val prod = ratio * coeff
                if (!prod.isFinite()) return null
                if (Term.isReal(ref)) {
                    val j = Term.realVar(ref)
                    if (j == r) return null
                    val oldC = objective.real[j]
                    val next = oldC - prod
                    if (!next.isFinite()) return null
                    val termExact = ratioExact && isExactProduct(ratio, coeff, prod) && isExactSum(oldC, -prod, next)
                    val termErr = 4.0 * HIGHAM_U * (abs(oldC) + abs(prod)) + RELAXED_ROUNDING_ERROR_FLOOR
                    if (!termExact && !budget.spend(ref, termErr)) return null
                    realVars.add(j)
                    realVals.add(MatrixColumns.normalizeZero(next))
                    continue
                }
                if (!ratioExact || !isExactProduct(ratio, coeff, prod)) return null
                if (prod != floor(prod) || abs(prod) > MAX_EXACT_INTEGER.toDouble()) return null
                val isInt = Term.isInt(ref)
                if (!isInt && !Lit.isPositive(Term.lit(ref))) return null
                val v = if (isInt) Term.intVar(ref) else Lit.variable(Term.lit(ref))
                val weights = if (isInt) objective.ints else objective.bools
                if (v !in weights.indices) return null
                val next = subExactOrNull(weights[v], prod.toLong()) ?: return null
                (if (isInt) intVars else boolVars).add(v)
                (if (isInt) intVals else boolVals).add(next)
            }
            return ObjectiveUpdate(
                realVars = realVars.toIntArray(),
                realVals = realVals.toDoubleArray(),
                intVars = intVars.toIntArray(),
                intVals = intVals.toLongArray(),
                boolVars = boolVars.toIntArray(),
                boolVals = boolVals.toLongArray(),
                constDelta = constDelta,
                offsetErr = stepOffsetErr,
            )
        }
    }

    private fun sourceRowEquilScale(maxAbs: Double): Double =
        if (maxAbs in NO_SCALING_MIN_MAGNITUDE..NO_SCALING_MAX_MAGNITUDE) 1.0 else maxOf(1.0, maxAbs)

    private fun targetRowEquilLower(maxAbs: Double): Double =
        if (maxAbs in NO_SCALING_MIN_MAGNITUDE..NO_SCALING_MAX_MAGNITUDE) 1.0 else maxAbs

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
}
