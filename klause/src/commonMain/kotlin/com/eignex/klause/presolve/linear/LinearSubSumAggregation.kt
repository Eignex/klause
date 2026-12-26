package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs

// Resumable ordered candidate slots retained across interrupted sub-sum / sparsify rounds on one PresolveMatrix.
internal class LinearSubSumResumeState {
    var pendingSlots: IntArray? = null
    var nextIndex: Int = 0
    var wrapAfter: Boolean = false
    var slotLogAtStop: Int = -1
    var intLogAtStop: Int = -1

    val hasPending: Boolean get() = pendingSlots != null

    fun unchangedSinceStop(matrix: PresolveMatrix): Boolean =
        slotLogAtStop == matrix.changeLog.slotLogSize && intLogAtStop == matrix.changeLog.intColLogSize

    fun recordStop(matrix: PresolveMatrix, slots: IntArray, index: Int, wrap: Boolean) {
        pendingSlots = slots
        nextIndex = index
        wrapAfter = wrap
        slotLogAtStop = matrix.changeLog.slotLogSize
        intLogAtStop = matrix.changeLog.intColLogSize
    }

    fun clear() {
        pendingSlots = null
        nextIndex = 0
        wrapAfter = false
        slotLogAtStop = -1
        intLogAtStop = -1
    }
}

// The contracting counterpart of `AffineSingletons`: given a definition y = B + sum(A_j * x_j), a row containing
// the whole sub-sum at a common multiplier k has k * sum(A_j * x_j) replaced by k * y, shrinking its arity.
// The definition is retained, so the rewrite is solution-set preserving and needs no reconstruction.
internal object LinearSubSumAggregation {

    private class Work(private val cancellation: ExecutionControl) {
        var visits = 0L
            private set
        var stopped = false
            private set

        fun visit(): Boolean {
            if (stopped) return false
            if ((visits and SUB_SUM_CANCEL_POLL_MASK) == 0L && cancellation()) {
                stopped = true
                return false
            }
            visits++
            cancellation.charge(1L)
            return true
        }
    }

    // y = b + sum(form(x_j) * x_j); defSlot keeps the equality from being rewritten against itself.
    private class Definition(
        val defSlot: Int,
        val y: Int,
        val b: Long,
        val form: SparseLongRow,
        val partnerOrder: IntArray,
    )

    // --- Matrix-native sub-sum aggregation ---

    fun aggregateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        resume: LinearSubSumResumeState = LinearSubSumResumeState(),
    ): MatrixPassResult {
        unvisited(matrix, cursor, minimumIntVars = 3, resume, control)?.let { return it }

        val work = Work(control)
        val definitions = collectMatrixDefinitions(matrix, work)
        if (work.stopped) return MatrixPassResult.INTERRUPTED
        if (definitions.isEmpty()) {
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val occ = matrix.occurrences
        // Order definitions cheapest-first so dense blocks cannot starve independent cheap reductions.
        val anchors = IntArray(definitions.size) { -1 }
        val estimates = LongArray(definitions.size) { Long.MAX_VALUE }
        for (i in definitions.indices) {
            if (!work.visit()) return MatrixPassResult.INTERRUPTED
            val def = definitions[i]
            val anchorVar = rarestPartnerVar(def, occ, work) ?: continue
            val anchorDegree = occ.intDegree(anchorVar)
            if (anchorDegree <= 1) continue
            anchors[i] = anchorVar
            estimates[i] = anchorDegree.toLong() * (3L + 2L * (def.form.size + 1L) + def.form.size)
        }
        val defIndexBySlot = MutableIntIntMap(definitions.size)
        for (i in definitions.indices) defIndexBySlot.put(definitions[i].defSlot, i)
        val orderedSlots: IntArray
        val startIdx: Int
        var wrap: Boolean
        if (resume.pendingSlots != null && resume.unchangedSinceStop(matrix)) {
            orderedSlots = resume.pendingSlots!!
            startIdx = resume.nextIndex.coerceIn(0, orderedSlots.size)
            wrap = resume.wrapAfter
        } else {
            val order = argsortBy(definitions.size) { a, b ->
                val cmp = estimates[a].compareTo(estimates[b])
                if (cmp != 0) cmp else definitions[a].defSlot.compareTo(definitions[b].defSlot)
            }
            orderedSlots = IntArray(order.size) { definitions[order[it]].defSlot }
            startIdx = 0
            wrap = false
        }

        var changed = false
        val rewritten = IntHashSet()
        val retainedDefinitions = IntHashSet()
        var stoppedIdx = -1

        fun scanRange(from: Int, to: Int): Boolean {
            var pos = from
            while (pos < to) {
                if (!work.visit()) {
                    stoppedIdx = pos
                    return false
                }
                val defSlot = orderedSlots[pos]
                val idx = defIndexBySlot.getOrDefault(defSlot, -1)
                if (idx < 0) {
                    pos++
                    continue
                }
                val def = definitions[idx]
                val anchorVar = anchors[idx]
                if (anchorVar < 0 || def.defSlot in rewritten) {
                    pos++
                    continue
                }
                val candidates = matrix.liveIntSlots(anchorVar, ExecutionControl.Never)
                for (targetSlot in candidates) {
                    if (!work.visit()) break
                    if (targetSlot == def.defSlot || targetSlot in rewritten || targetSlot in retainedDefinitions) {
                        continue
                    }
                    val row = matrix.rowOrNull(targetSlot) ?: continue
                    if (!isExactIntMatrixRow(row, matrix.columns)) continue
                    PresolveMatrix.recordRowVisit(control, 1L)
                    val longRow = row as MatrixRow.LongRow
                    val k = matchMatrixMultiplier(longRow, def, work) ?: continue
                    val replacement = rewriteMatrixRow(longRow, def, k, work) ?: continue
                    matrix.replaceRow(
                        targetSlot, replacement, foldSingleVar = false, control = ExecutionControl.Never,
                    )
                    rewritten.add(targetSlot)
                    retainedDefinitions.add(def.defSlot)
                    changed = true
                    if (startIdx > 0) wrap = true
                }
                if (work.stopped) {
                    stoppedIdx = pos
                    return false
                }
                pos++
            }
            return true
        }

        val completedFirst = scanRange(startIdx, orderedSlots.size)
        val completedAll = if (!completedFirst) {
            false
        } else if (wrap) {
            wrap = false
            scanRange(0, startIdx)
        } else {
            true
        }
        val interrupted = !completedAll || work.stopped
        if (!interrupted) {
            resume.clear()
            matrix.syncCursor(cursor)
        } else {
            val resumeAt = if (stoppedIdx >= 0) stoppedIdx else startIdx
            resume.recordStop(matrix, orderedSlots, resumeAt, wrap = wrap || changed)
        }
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    // --- Matrix-native row sparsification ---

    fun sparsifyOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        resume: LinearSubSumResumeState = LinearSubSumResumeState(),
    ): MatrixPassResult {
        unvisited(matrix, cursor, minimumIntVars = 1, resume, control)?.let { return it }

        val maxScale = matrix.tuning.subSumMaxScale
        val work = Work(control)
        val equalities = IntArrayList()
        val equalityMagnitudes = LongArrayList()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return MatrixPassResult.INTERRUPTED
            val row = matrix.rowOrNull(slot) ?: continue
            if (!isSparsifiableEquality(row, matrix.columns)) continue
            val longRow = row as MatrixRow.LongRow
            PresolveMatrix.recordRowVisit(control, 1L)
            val mag = rowMagnitudeIfSafe(longRow, work) ?: continue
            if (work.stopped) return MatrixPassResult.INTERRUPTED
            equalities.add(slot)
            equalityMagnitudes.add(mag)
        }
        if (equalities.isEmpty()) {
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val occ = matrix.occurrences
        // Order equalities cheapest-first so dense blocks cannot starve independent cheap sparsifications.
        val estimates = LongArray(equalities.size) { Long.MAX_VALUE }
        for (e in 0 until equalities.size) {
            if (!work.visit()) return MatrixPassResult.INTERRUPTED
            val eqRow = matrix.rowOrNull(equalities[e]) as? MatrixRow.LongRow ?: continue
            var est = 0L
            for (term in 0 until eqRow.size) {
                if (!work.visit()) return MatrixPassResult.INTERRUPTED
                val deg = occ.intDegree(Term.intVar(eqRow.refs[term])).toLong()
                est += deg * (1L + 2L * eqRow.size)
            }
            estimates[e] = est
        }
        val eqIndexBySlot = MutableIntIntMap(equalities.size)
        for (e in 0 until equalities.size) eqIndexBySlot.put(equalities[e], e)
        val orderedSlots: IntArray
        val startIdx: Int
        var wrap: Boolean
        if (resume.pendingSlots != null && resume.unchangedSinceStop(matrix)) {
            orderedSlots = resume.pendingSlots!!
            startIdx = resume.nextIndex.coerceIn(0, orderedSlots.size)
            wrap = resume.wrapAfter
        } else {
            val order = argsortBy(equalities.size) { a, b ->
                val cmp = estimates[a].compareTo(estimates[b])
                if (cmp != 0) cmp else equalities[a].compareTo(equalities[b])
            }
            orderedSlots = IntArray(order.size) { equalities[order[it]] }
            startIdx = 0
            wrap = false
        }

        var changed = false
        val rewritten = IntHashSet()
        val retained = IntHashSet()
        var stoppedIdx = -1

        fun scanRange(from: Int, to: Int): Boolean {
            var pos = from
            while (pos < to) {
                if (!work.visit() || matrix.infeasible) {
                    stoppedIdx = pos
                    return false
                }
                val premiseSlot = orderedSlots[pos]
                val e = eqIndexBySlot.getOrDefault(premiseSlot, -1)
                if (e < 0 || premiseSlot in rewritten) {
                    pos++
                    continue
                }
                val eqRow = matrix.rowOrNull(premiseSlot) as? MatrixRow.LongRow
                if (eqRow == null) {
                    pos++
                    continue
                }
                val eqMag = equalityMagnitudes[e]
                val pivots = MutableIntLongMap(eqRow.size)
                for (term in 0 until eqRow.size) {
                    if (!work.visit()) break
                    pivots.put(Term.intVar(eqRow.refs[term]), eqRow.coeffs[term])
                }
                if (work.stopped) {
                    stoppedIdx = pos
                    return false
                }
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
                        if (!isSparsifiableTarget(targetRow, matrix.columns) ||
                            eqRow.size > targetRow.size + 1
                        ) {
                            continue
                        }
                        PresolveMatrix.recordRowVisit(control, 1L)
                        val targetLong = targetRow as MatrixRow.LongRow
                        val targetMag = rowMagnitudeIfSafe(targetLong, work) ?: continue
                        val replacement = sparsifyMatrixRow(
                            targetLong, targetMag, eqRow, eqMag, pivots, maxScale, work,
                        ) ?: continue
                        val foldEmpty = replacement.size == 0
                        matrix.replaceRow(
                            targetSlot, replacement, foldSingleVar = foldEmpty, control = ExecutionControl.Never,
                        )
                        rewritten.add(targetSlot)
                        retained.add(premiseSlot)
                        changed = true
                        if (startIdx > 0) wrap = true
                    }
                }
                if (work.stopped || matrix.infeasible) {
                    stoppedIdx = pos
                    return false
                }
                pos++
            }
            return true
        }

        val completedFirst = scanRange(startIdx, orderedSlots.size)
        val completedAll = if (!completedFirst) {
            false
        } else if (wrap && !matrix.infeasible) {
            wrap = false
            scanRange(0, startIdx)
        } else {
            true
        }
        val interrupted = !matrix.infeasible && (!completedAll || work.stopped)
        if (!interrupted) {
            resume.clear()
            matrix.syncCursor(cursor)
        } else {
            val resumeAt = if (stoppedIdx >= 0) stoppedIdx else startIdx
            resume.recordStop(matrix, orderedSlots, resumeAt, wrap = wrap || changed)
        }
        return MatrixPassResult(
            changed = changed || matrix.infeasible,
            infeasible = matrix.infeasible,
            interrupted = interrupted,
        )
    }

    // --- Helpers ---

    // The result of a pass with nothing to do, or null when the matrix has rows to look at.
    private fun unvisited(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        minimumIntVars: Int,
        resume: LinearSubSumResumeState,
        control: ExecutionControl,
    ): MatrixPassResult? {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (!resume.hasPending && matrix.idleSince(cursor, empty = matrix.numIntVars < minimumIntVars)) {
            return MatrixPassResult.UNCHANGED
        }
        return if (control()) MatrixPassResult.INTERRUPTED else null
    }

    private fun isExactIntMatrixRow(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (row !is MatrixRow.LongRow) return false
        return row.isUnconditional && row.isIntOnly && row.size > 0 &&
            !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE &&
            !columns.rowEquilibrationAdmitsIntegerSlack(row.coeffs)
    }

    private fun isSparsifiableTarget(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (!isExactIntMatrixRow(row, columns)) return false
        val longRow = row as MatrixRow.LongRow
        if ((longRow.hasLower || longRow.excluded) &&
            longRow.lower !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD
        ) return false
        if (longRow.hasUpper && longRow.upper !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD) return false
        return true
    }

    private fun isSparsifiableEquality(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (!isSparsifiableTarget(row, columns)) return false
        val longRow = row as MatrixRow.LongRow
        return !longRow.excluded && longRow.hasLower && longRow.hasUpper && longRow.lower == longRow.upper
    }

    private fun rowMagnitudeIfSafe(row: MatrixRow.LongRow, work: Work): Long? {
        var magnitude = 0L
        for (k in 0 until row.size) {
            if (!work.visit()) return null
            val c = row.coeffs[k]
            if (c !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD) return null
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
            if (!isExactIntMatrixRow(row, matrix.columns)) continue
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
        if (shift !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD ||
            ((row.hasLower || row.excluded) && row.lower !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD) ||
            (row.hasUpper && row.upper !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD)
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

    @Suppress("LongParameterList")
    private fun sparsifyMatrixRow(
        target: MatrixRow.LongRow,
        targetMag: Long,
        equality: MatrixRow.LongRow,
        equalityMag: Long,
        pivots: MutableIntLongMap,
        maxScale: Long,
        work: Work,
    ): MatrixRow? {
        val ratioCounts = LinkedHashMap<Pair<Long, Long>, Int>()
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
            if (scale > maxScale) continue
            val multiplier = (coefficient / a) * if (pivot < 0L) -1L else 1L
            val key = scale to multiplier
            ratioCounts[key] = (ratioCounts[key] ?: 0) + 1
        }
        if (ratioCounts.isEmpty()) return null
        val ordered = if (ratioCounts.size == 1) {
            ratioCounts.keys
        } else {
            ratioCounts.entries.sortedByDescending { it.value }.map { it.key }
        }
        for ((scale, multiplier) in ordered) {
            if (!work.visit()) return null
            subtractMatrixEquality(
                target, targetMag, equality, equalityMag, scale, multiplier, maxScale, work,
            )?.let { return it }
        }
        return null
    }

    @Suppress("LongParameterList")
    private fun subtractMatrixEquality(
        target: MatrixRow.LongRow,
        targetMag: Long,
        equality: MatrixRow.LongRow,
        equalityMag: Long,
        scale: Long,
        multiplier: Long,
        maxScale: Long,
        work: Work,
    ): MatrixRow? = try {
        val growthLimit = minOf(SUB_SUM_OVERFLOW_GUARD, maxScale * maxOf(targetMag, equalityMag))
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
                j >= equality.size || (
                    i < target.size &&
                        MatrixRow.canonicalOrderKey(target.refs[i]) < MatrixRow.canonicalOrderKey(equality.refs[j])
                    ) -> {
                    ref = target.refs[i]
                    coeff = mulExact(scale, target.coeffs[i])
                    isFillIn = false
                    i++
                }
                i >= target.size ||
                    MatrixRow.canonicalOrderKey(equality.refs[j]) < MatrixRow.canonicalOrderKey(target.refs[i]) -> {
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
        // Avoid introducing dependencies on new columns except when the replacement
        // is unary and can immediately restrict that column. The equality remains live.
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
            if (((target.hasLower || target.excluded) && nextLo !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD) ||
                (target.hasUpper && nextHi !in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD) ||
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
