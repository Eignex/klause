package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs

internal class SubSumMatrixResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

// The contracting counterpart of [AffineSingletons]: given a definition y = B + sum(A_j * x_j), a row containing
// the whole sub-sum at a common multiplier k has k * sum(A_j * x_j) replaced by k * y, shrinking its arity.
// The definition is retained, so the rewrite is solution-set preserving and needs no reconstruction.
internal object LinearSubSumAggregation {

    // A density optimization only, so skipping it on giant models is sound.
    private const val MAX_FACTORS = 200_000
    private const val MAX_SCAN_WORK = 1_000_000L
    private const val SCAN_WORK_PER_TERM = 8L
    private const val CANCEL_POLL_MASK = 63L

    private const val MAX_SPARSE_WIDTH = 4096
    private const val MAX_RATIOS = 8
    private const val MAX_SCALE = 4L
    private const val SPARSE_WORK_PER_TERM = 128L
    private const val OVERFLOW_GUARD = 1_000_000_000_000_000L

    private class Work(private val cancellation: ExecutionControl) {
        var visits = 0L
            private set
        private var limit = Long.MAX_VALUE
        var stopped = false
            private set

        fun visit(): Boolean {
            if (stopped) return false
            if (visits >= limit || ((visits and CANCEL_POLL_MASK) == 0L && cancellation())) {
                stopped = true
                return false
            }
            visits++
            cancellation.charge(1L)
            return true
        }

        fun boundScan(terms: Long, workPerTerm: Long = SCAN_WORK_PER_TERM) {
            limit = visits + minOf(MAX_SCAN_WORK, workPerTerm * terms)
        }

        fun canScan(estimate: Long): Boolean = estimate <= limit - visits
    }

    // y = b + sum(form(x_j) * x_j); defSlot keeps the equality from being rewritten against itself.
    private class Definition(
        val defSlot: Int,
        val y: Int,
        val b: Long,
        val form: SparseLongRow,
        val partnerOrder: IntArray,
    )

    fun sparsificationEligible(factorCount: Int): Boolean = factorCount <= MAX_FACTORS

    // --- Matrix-native sub-sum aggregation ---

    fun aggregateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): SubSumMatrixResult {
        if (matrix.infeasible) return SubSumMatrixResult(changed = false, infeasible = true, interrupted = false)
        // Independent tolerance bands do not admit exact substitution through an equality.
        if (matrix.columns.semantics.relaxesRows(0) || matrix.numIntVars < 3 || matrix.liveSlotCount > MAX_FACTORS) {
            matrix.syncCursor(cursor)
            return SubSumMatrixResult(changed = false, infeasible = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots && !matrix.changeLog.hasPendingSlots(cursor)) {
            return SubSumMatrixResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) return SubSumMatrixResult(changed = false, infeasible = false, interrupted = true)

        val work = Work(control)
        val definitions = collectMatrixDefinitions(matrix, work)
        if (work.stopped) return SubSumMatrixResult(changed = false, infeasible = false, interrupted = true)
        if (definitions.isEmpty()) {
            matrix.syncCursor(cursor)
            return SubSumMatrixResult(changed = false, infeasible = false, interrupted = false)
        }

        val occ = matrix.occurrences
        work.boundScan(maxOf(1L, matrix.liveTermCount))

        var changed = false
        val rewritten = IntHashSet()
        val retainedDefinitions = IntHashSet()
        for (def in definitions) {
            if (!work.visit()) break
            if (def.defSlot in rewritten) continue
            val anchorVar = rarestPartnerVar(def, occ, work) ?: continue
            val anchorDegree = occ.intDegree(anchorVar)
            if (anchorDegree <= 1) continue
            val estimate = anchorDegree.toLong() * (3L + 2L * (def.form.size + 1L) + def.form.size)
            if (!work.canScan(estimate)) continue
            val candidates = matrix.liveIntSlots(anchorVar, ExecutionControl.Never)
            for (targetSlot in candidates) {
                if (!work.visit()) break
                if (targetSlot == def.defSlot || targetSlot in rewritten || targetSlot in retainedDefinitions) continue
                val row = matrix.rowOrNull(targetSlot) ?: continue
                if (!isExactIntMatrixRow(row)) continue
                PresolveMatrix.recordRowVisit(control, 1L)
                val longRow = row as MatrixRow.LongRow
                val k = matchMatrixMultiplier(longRow, def, work) ?: continue
                val replacement = rewriteMatrixRow(longRow, def, k, work) ?: continue
                matrix.replaceRow(targetSlot, replacement, foldSingleVar = false, control = ExecutionControl.Never)
                rewritten.add(targetSlot)
                retainedDefinitions.add(def.defSlot)
                changed = true
            }
            if (work.stopped) break
        }
        val interrupted = work.stopped
        if (!interrupted) matrix.syncCursor(cursor)
        return SubSumMatrixResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    // --- Matrix-native row sparsification ---

    fun sparsifyOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): SubSumMatrixResult {
        if (matrix.infeasible) return SubSumMatrixResult(changed = false, infeasible = true, interrupted = false)
        if (matrix.columns.semantics.relaxesRows(0) || !sparsificationEligible(matrix.liveSlotCount)) {
            matrix.syncCursor(cursor)
            return SubSumMatrixResult(changed = false, infeasible = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots && !matrix.changeLog.hasPendingSlots(cursor)) {
            return SubSumMatrixResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) return SubSumMatrixResult(changed = false, infeasible = false, interrupted = true)

        val work = Work(control)
        val equalities = IntArrayList()
        val equalityMagnitudes = LongArrayList()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return SubSumMatrixResult(changed = false, infeasible = false, interrupted = true)
            val row = matrix.rowOrNull(slot) ?: continue
            if (!isSparsifiableEquality(row)) continue
            val longRow = row as MatrixRow.LongRow
            PresolveMatrix.recordRowVisit(control, 1L)
            val mag = rowMagnitudeIfSafe(longRow, work) ?: continue
            if (work.stopped) return SubSumMatrixResult(changed = false, infeasible = false, interrupted = true)
            equalities.add(slot)
            equalityMagnitudes.add(mag)
        }
        if (equalities.isEmpty()) {
            matrix.syncCursor(cursor)
            return SubSumMatrixResult(changed = false, infeasible = false, interrupted = false)
        }

        val occ = matrix.occurrences
        work.boundScan(maxOf(1L, matrix.liveTermCount), SPARSE_WORK_PER_TERM)

        var changed = false
        val rewritten = IntHashSet()
        val retained = IntHashSet()
        for (e in 0 until equalities.size) {
            if (!work.visit() || matrix.infeasible) break
            val premiseSlot = equalities[e]
            if (premiseSlot in rewritten) continue
            val eqRow = matrix.rowOrNull(premiseSlot) as? MatrixRow.LongRow ?: continue
            val eqMag = equalityMagnitudes[e]
            val pivots = MutableIntLongMap(eqRow.size)
            val estimate = sparseMatrixScanEstimate(eqRow, occ, pivots, work) ?: break
            if (!work.canScan(estimate)) continue
            val seen = IntHashSet()
            for (term in 0 until eqRow.size) {
                if (!work.visit() || matrix.infeasible) break
                val variable = Term.intVar(eqRow.refs[term])
                val candidates = matrix.liveIntSlots(variable, ExecutionControl.Never)
                for (targetSlot in candidates) {
                    if (!work.visit() || matrix.infeasible) break
                    if (targetSlot == premiseSlot || targetSlot in rewritten ||
                        targetSlot in retained || !seen.add(targetSlot)
                    ) {
                        continue
                    }
                    val targetRow = matrix.rowOrNull(targetSlot) ?: continue
                    if (!isSparsifiableTarget(targetRow) || eqRow.size > targetRow.size + 1) continue
                    PresolveMatrix.recordRowVisit(control, 1L)
                    val targetLong = targetRow as MatrixRow.LongRow
                    val targetMag = rowMagnitudeIfSafe(targetLong, work) ?: continue
                    val replacement = sparsifyMatrixRow(targetLong, targetMag, eqRow, eqMag, pivots, work) ?: continue
                    val foldEmpty = replacement.size == 0
                    matrix.replaceRow(
                        targetSlot, replacement, foldSingleVar = foldEmpty, control = ExecutionControl.Never,
                    )
                    rewritten.add(targetSlot)
                    retained.add(premiseSlot)
                    changed = true
                }
            }
        }
        val interrupted = work.stopped
        if (!interrupted) matrix.syncCursor(cursor)
        return SubSumMatrixResult(
            changed = changed || matrix.infeasible,
            infeasible = matrix.infeasible,
            interrupted = interrupted,
        )
    }

    // --- Standalone entry points delegating to PresolveMatrix ---

    fun aggregateSubSums(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): PassDelta {
        if (problem.semantics.relaxesRows(0) || problem.numIntVars < 3 ||
            problem.factors.size > MAX_FACTORS || cancellation()
        ) {
            return PassDelta()
        }
        val matrix = PresolveMatrixCodec.load(problem, control = ExecutionControl.Never, foldSingleVar = false)
            ?: return PassDelta()
        val result = aggregateOnMatrix(matrix, matrix.newCursor(), cancellation)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractMatrixFactorDelta(problem, matrix)
    }

    fun sparsifyRows(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): PassDelta {
        if (problem.semantics.relaxesRows(0) || !sparsificationEligible(problem.factors.size) || cancellation()) {
            return PassDelta()
        }
        val matrix = PresolveMatrixCodec.load(problem, control = ExecutionControl.Never, foldSingleVar = false)
            ?: return PassDelta()
        val result = sparsifyOnMatrix(matrix, matrix.newCursor(), cancellation)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractMatrixFactorDelta(problem, matrix)
    }

    private fun extractMatrixFactorDelta(problem: Problem, matrix: PresolveMatrix): PassDelta {
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val origCount = problem.factors.size
        for (slot in 0 until origCount) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
                continue
            }
            val origin = matrix.originOrNull(slot)
            if (origin === problem.factors[slot]) continue
            if (matrix.factorOrNull(slot) === problem.factors[slot]) continue
            val row = matrix.rowOrNull(slot) ?: continue
            dropped.add(slot)
            added.addAll(PresolveMatrixCodec.materializeRow(row))
        }
        if (dropped.isEmpty() && added.isEmpty()) return PassDelta()
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = added)
    }

    // --- Helpers ---

    private fun isExactIntMatrixRow(row: MatrixRow?): Boolean {
        if (row !is MatrixRow.LongRow) return false
        return row.isUnconditional && row.isIntOnly && row.size > 0 &&
            !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE
    }

    private fun isSparsifiableTarget(row: MatrixRow?): Boolean {
        if (!isExactIntMatrixRow(row)) return false
        val longRow = row as MatrixRow.LongRow
        if (longRow.size > MAX_SPARSE_WIDTH) return false
        if ((longRow.hasLower || longRow.excluded) && longRow.lower !in -OVERFLOW_GUARD..OVERFLOW_GUARD) return false
        if (longRow.hasUpper && longRow.upper !in -OVERFLOW_GUARD..OVERFLOW_GUARD) return false
        return true
    }

    private fun isSparsifiableEquality(row: MatrixRow?): Boolean {
        if (!isSparsifiableTarget(row)) return false
        val longRow = row as MatrixRow.LongRow
        return !longRow.excluded && longRow.hasLower && longRow.hasUpper && longRow.lower == longRow.upper
    }

    private fun rowMagnitudeIfSafe(row: MatrixRow.LongRow, work: Work): Long? {
        var magnitude = 0L
        for (k in 0 until row.size) {
            if (!work.visit()) return null
            val c = row.coeffs[k]
            if (c !in -OVERFLOW_GUARD..OVERFLOW_GUARD) return null
            magnitude = maxOf(magnitude, abs(c))
        }
        return magnitude
    }

    private fun collectMatrixDefinitions(matrix: PresolveMatrix, work: Work): List<Definition> {
        val out = ArrayList<Definition>()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return emptyList()
            val row = matrix.rowOrNull(slot) ?: continue
            if (!isExactIntMatrixRow(row)) continue
            val longRow = row as MatrixRow.LongRow
            if (longRow.excluded || !longRow.hasLower || !longRow.hasUpper ||
                longRow.lower != longRow.upper || longRow.size < 3
            ) {
                continue
            }
            val p = unitPivotIndex(longRow, work) ?: continue
            val sign = longRow.coeffs[p]
            val definition = try {
                val columns = IntArrayList(longRow.size - 1)
                val coefficients = LongArrayList(longRow.size - 1)
                for (j in 0 until longRow.size) {
                    if (!work.visit()) return emptyList()
                    if (j == p) continue
                    val coeff = longRow.coeffs[j]
                    if (coeff == 0L) continue
                    columns.add(Term.intVar(longRow.refs[j]))
                    coefficients.add(mulExact(-sign, coeff))
                }
                if (columns.size < 2) continue
                // MatrixRow refs are already sorted in ascending intVar order.
                Definition(
                    defSlot = slot,
                    y = Term.intVar(longRow.refs[p]),
                    b = mulExact(sign, longRow.lower),
                    form = SparseLongRow.takeSorted(columns.toIntArray(), coefficients.toLongArray()),
                    partnerOrder = IntArray(columns.size) { it },
                )
            } catch (_: CheckedLongOverflowException) {
                continue
            }
            out.add(definition)
        }
        return out
    }

    private fun unitPivotIndex(row: MatrixRow.LongRow, work: Work): Int? {
        var best = -1
        for (j in 0 until row.size) {
            if (!work.visit()) return null
            if (row.coeffs[j] != 1L && row.coeffs[j] != -1L) continue
            if (best < 0 || Term.intVar(row.refs[j]) < Term.intVar(row.refs[best])) best = j
        }
        return if (best < 0) null else best
    }

    private fun rarestPartnerVar(
        def: Definition,
        occ: com.eignex.klause.presolve.MatrixOccurrenceIndex,
        work: Work,
    ): Int? {
        var bestVar = -1
        var bestDeg = Int.MAX_VALUE
        for (position in def.partnerOrder) {
            if (!work.visit()) return null
            val v = def.form.columnAt(position)
            val deg = occ.intDegree(v)
            if (deg == 0) return null
            if (deg < bestDeg) {
                bestDeg = deg
                bestVar = v
            }
        }
        return if (bestVar < 0) null else bestVar
    }

    private fun matchMatrixMultiplier(row: MatrixRow.LongRow, def: Definition, work: Work): Long? {
        if (row.size < def.form.size) return null
        var k = 0L
        var ri = 0
        for (position in def.partnerOrder) {
            if (!work.visit()) return null
            val x = def.form.columnAt(position)
            val a = def.form.coefficientAt(position)
            while (ri < row.size && Term.intVar(row.refs[ri]) < x) {
                if (!work.visit()) return null
                ri++
            }
            if (ri == row.size || Term.intVar(row.refs[ri]) != x) return null
            val c = row.coeffs[ri]
            if (a == 0L || (c == Long.MIN_VALUE && a == -1L) || c % a != 0L) return null
            val ratio = c / a
            if (ratio == 0L) return null
            if (k == 0L) {
                k = ratio
            } else if (k != ratio) {
                return null
            }
        }
        return if (k == 0L) null else k
    }

    private fun rewriteMatrixRow(row: MatrixRow.LongRow, def: Definition, k: Long, work: Work): MatrixRow? = try {
        val shift = mulExact(k, def.b)
        if (shift !in -OVERFLOW_GUARD..OVERFLOW_GUARD ||
            ((row.hasLower || row.excluded) && row.lower !in -OVERFLOW_GUARD..OVERFLOW_GUARD) ||
            (row.hasUpper && row.upper !in -OVERFLOW_GUARD..OVERFLOW_GUARD)
        ) {
            null
        } else {
            val refs = IntArrayList(row.size)
            val coeffs = LongArrayList(row.size)
            var partner = 0
            for (j in 0 until row.size) {
                if (!work.visit()) return null
                val variable = Term.intVar(row.refs[j])
                if (partner < def.form.size && def.form.columnAt(partner) == variable) {
                    partner++
                    continue
                }
                if (variable == def.y) addExact(row.coeffs[j], k)
                refs.add(row.refs[j])
                coeffs.add(row.coeffs[j])
            }
            refs.add(Term.ofIntVar(def.y))
            coeffs.add(k)
            val nextLo = if (row.hasLower || row.excluded) addExact(row.lower, shift) else 0L
            val nextHi = if (row.hasUpper) addExact(row.upper, shift) else 0L
            MatrixRow.ofLong(
                refs = refs.toIntArray(),
                coeffs = coeffs.toLongArray(),
                hasLower = row.hasLower,
                lower = nextLo,
                hasUpper = row.hasUpper,
                upper = nextHi,
                excluded = row.excluded,
            )
        }
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun sparseMatrixScanEstimate(
        eqRow: MatrixRow.LongRow,
        occ: com.eignex.klause.presolve.MatrixOccurrenceIndex,
        pivots: MutableIntLongMap,
        work: Work,
    ): Long? {
        var estimate = 0L
        for (term in 0 until eqRow.size) {
            if (!work.visit()) return null
            val variable = Term.intVar(eqRow.refs[term])
            pivots.put(variable, eqRow.coeffs[term])
            val deg = occ.intDegree(variable).toLong()
            estimate += (MAX_RATIOS + 2L) * deg * (1L + 2L * eqRow.size)
        }
        return estimate
    }

    private fun sparsifyMatrixRow(
        target: MatrixRow.LongRow,
        targetMag: Long,
        equality: MatrixRow.LongRow,
        equalityMag: Long,
        pivots: MutableIntLongMap,
        work: Work,
    ): MatrixRow? {
        val ratios = LinkedHashSet<Pair<Long, Long>>()
        for (term in 0 until target.size) {
            if (!work.visit()) return null
            val variable = Term.intVar(target.refs[term])
            val pivot = pivots.getOrDefault(variable, 0L)
            if (pivot == 0L) continue
            val coefficient = target.coeffs[term]
            var a = abs(coefficient)
            var b = abs(pivot)
            while (b != 0L) {
                val remainder = a % b
                a = b
                b = remainder
            }
            val scale = abs(pivot) / a
            if (scale > MAX_SCALE) continue
            val multiplier = (coefficient / a) * if (pivot < 0L) -1L else 1L
            ratios.add(scale to multiplier)
            if (ratios.size == MAX_RATIOS) break
        }
        for ((scale, multiplier) in ratios) {
            if (!work.visit()) return null
            subtractMatrixEquality(target, targetMag, equality, equalityMag, scale, multiplier, work)?.let { return it }
        }
        return null
    }

    private fun subtractMatrixEquality(
        target: MatrixRow.LongRow,
        targetMag: Long,
        equality: MatrixRow.LongRow,
        equalityMag: Long,
        scale: Long,
        multiplier: Long,
        work: Work,
    ): MatrixRow? = try {
        val growthLimit = minOf(OVERFLOW_GUARD, MAX_SCALE * maxOf(targetMag, equalityMag))
        val outRefs = IntArrayList(target.size + equality.size)
        val outCoeffs = LongArrayList(target.size + equality.size)
        var i = 0
        var j = 0
        var fillIn = 0
        while (i < target.size || j < equality.size) {
            if (!work.visit()) return null
            val ref: Int
            val coeff: Long
            val isFillIn: Boolean
            when {
                j >= equality.size || (i < target.size && target.refs[i] < equality.refs[j]) -> {
                    ref = target.refs[i]
                    coeff = mulExact(scale, target.coeffs[i])
                    isFillIn = false
                    i++
                }
                i >= target.size || equality.refs[j] < target.refs[i] -> {
                    ref = equality.refs[j]
                    coeff = subExact(0L, mulExact(multiplier, equality.coeffs[j]))
                    isFillIn = true
                    j++
                }
                else -> {
                    ref = target.refs[i]
                    coeff = subExact(mulExact(scale, target.coeffs[i]), mulExact(multiplier, equality.coeffs[j]))
                    isFillIn = false
                    i++
                    j++
                }
            }
            if (coeff != 0L) {
                if (isFillIn) fillIn++
                if (coeff !in -growthLimit..growthLimit) return null
                outRefs.add(ref)
                outCoeffs.add(coeff)
            }
        }
        if (outRefs.size >= target.size || (fillIn > 0 && outRefs.size > 1)) {
            null
        } else {
            val eqBound = equality.lower
            val nextLo = if (target.hasLower || target.excluded) {
                subExact(mulExact(scale, target.lower), mulExact(multiplier, eqBound))
            } else {
                0L
            }
            val nextHi = if (target.hasUpper) {
                subExact(mulExact(scale, target.upper), mulExact(multiplier, eqBound))
            } else {
                0L
            }
            if (((target.hasLower || target.excluded) && nextLo !in -OVERFLOW_GUARD..OVERFLOW_GUARD) ||
                (target.hasUpper && nextHi !in -OVERFLOW_GUARD..OVERFLOW_GUARD) ||
                !work.visit()
            ) {
                null
            } else {
                MatrixRow.ofLong(
                    refs = if (outRefs.isEmpty()) emptyIntArray() else outRefs.toIntArray(),
                    coeffs = if (outCoeffs.isEmpty()) emptyLongArray() else outCoeffs.toLongArray(),
                    hasLower = target.hasLower,
                    lower = nextLo,
                    hasUpper = target.hasUpper,
                    upper = nextHi,
                    excluded = target.excluded,
                )
            }
        }
    } catch (_: CheckedLongOverflowException) {
        null
    }
}
