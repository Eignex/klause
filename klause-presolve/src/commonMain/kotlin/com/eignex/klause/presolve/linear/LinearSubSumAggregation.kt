package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixOccurrenceIndex
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.IntLongLookup
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs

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
    )

    private data class RatioKey(val scale: Long, val multiplier: Long)

    // --- Matrix-native sub-sum aggregation ---

    fun aggregateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        matrix.resultWithoutPass(cursor, control, empty = matrix.numIntVars < 3)?.let { return it }

        val work = Work(control)
        val definitions = collectMatrixDefinitions(matrix, work)
        if (work.stopped) return MatrixPassResult.INTERRUPTED
        if (definitions.isEmpty()) {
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
        val order = cheapestFirst(estimates) { definitions[it].defSlot }

        val rewritten = IntHashSet()
        val retainedDefinitions = IntHashSet()
        var changed = false
        for (defSlot in order) {
            if (!work.visit()) break
            val idx = defIndexBySlot.getOrDefault(defSlot, -1)
            if (idx < 0) continue
            val def = definitions[idx]
            val anchorVar = anchors[idx]
            if (anchorVar < 0 || def.defSlot in rewritten) continue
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
                val replacement = rewriteMatrixRow(longRow, def, k, matrix.columns, work) ?: continue
                matrix.replaceRow(
                    targetSlot, replacement, foldSingleVar = false, control = ExecutionControl.Never,
                )
                rewritten.add(targetSlot)
                retainedDefinitions.add(def.defSlot)
                changed = true
            }
            if (work.stopped) break
        }
        val interrupted = work.stopped || control()
        if (!interrupted) matrix.syncCursor(cursor)
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private inline fun cheapestFirst(estimates: LongArray, slotAt: (Int) -> Int): IntArray {
        val order = argsortBy(estimates.size) { a, b ->
            val cmp = estimates[a].compareTo(estimates[b])
            if (cmp != 0) cmp else slotAt(a).compareTo(slotAt(b))
        }
        return IntArray(order.size) { slotAt(order[it]) }
    }

    // --- Matrix-native row sparsification ---

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun sparsifyOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        matrix.resultWithoutPass(cursor, control, empty = matrix.numIntVars < 1)?.let { return it }

        val maxScale = matrix.tuning.subSumMaxScale
        val work = Work(control)
        val equalities = IntArrayList()
        val equalityMagnitudes = LongArrayList()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return MatrixPassResult.INTERRUPTED
            val row = matrix.rowOrNull(slot)
            if (!isSparsifiableEquality(row, matrix.columns)) continue
            PresolveMatrix.recordRowVisit(control, 1L)
            val longRow = row as MatrixRow.LongRow
            var maxAbs = 0L
            var safe = true
            for (k in 0 until longRow.size) {
                if (!work.visit()) return MatrixPassResult.INTERRUPTED
                val c = longRow.coeffs[k]
                if (!withinGuard(c)) {
                    safe = false
                    break
                }
                maxAbs = maxOf(maxAbs, abs(c))
            }
            if (safe) {
                equalities.add(slot)
                equalityMagnitudes.add(maxAbs)
            }
        }
        if (equalities.isEmpty()) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val occ = matrix.occurrences
        val count = equalities.size
        val estimates = LongArray(count) { Long.MAX_VALUE }
        val eqIndexBySlot = MutableIntIntMap(count)
        for (e in 0 until count) {
            val slot = equalities[e]
            eqIndexBySlot.put(slot, e)
            val eqRow = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: continue
            var est = 0L
            for (k in 0 until eqRow.size) {
                if (!work.visit()) return MatrixPassResult.INTERRUPTED
                est += occ.intDegree(Term.intVar(eqRow.refs[k])).toLong() * (1L + 2L * eqRow.size)
            }
            estimates[e] = est
        }

        val order = cheapestFirst(estimates) { equalities[it] }
        val rewritten = IntHashSet()
        val retained = IntHashSet()
        val pivots = MutableIntLongMap()
        val seen = IntHashSet()
        val ratioCounts = LinkedHashMap<RatioKey, Int>()
        val outRefs = IntArrayList()
        val outCoeffs = LongArrayList()
        var changed = false

        premiseLoop@ for (premiseSlot in order) {
            if (matrix.infeasible || !work.visit()) break
            val e = eqIndexBySlot.getOrDefault(premiseSlot, -1)
            if (e < 0 || premiseSlot in rewritten) continue
            val eqRow = matrix.rowOrNull(premiseSlot) as? MatrixRow.LongRow ?: continue
            val eqMag = equalityMagnitudes[e]
            pivots.clear()
            for (t in 0 until eqRow.size) {
                if (!work.visit()) break@premiseLoop
                pivots.put(Term.intVar(eqRow.refs[t]), eqRow.coeffs[t])
            }
            seen.clear()
            for (term in 0 until eqRow.size) {
                if (matrix.infeasible || work.stopped) break@premiseLoop
                val variable = Term.intVar(eqRow.refs[term])
                val candidates = matrix.liveIntSlots(variable, ExecutionControl.Never)
                for (slot in candidates) {
                    if (matrix.infeasible || !work.visit()) break@premiseLoop
                    if (slot == premiseSlot || slot in rewritten || slot in retained || !seen.add(slot)) continue
                    val targetRow = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: continue
                    if (!isSparsifiableTarget(targetRow, matrix.columns) || eqRow.size > targetRow.size + 1) continue
                    PresolveMatrix.recordRowVisit(control, 1L)
                    val replacement = processSparsifyTarget(
                        matrix.columns, pivots, eqRow, eqMag, targetRow, maxScale, work,
                        ratioCounts, outRefs, outCoeffs,
                    )
                    if (work.stopped) break@premiseLoop
                    if (replacement != null) {
                        matrix.replaceRow(
                            slot, replacement, foldSingleVar = replacement.size == 0, control = ExecutionControl.Never,
                        )
                        rewritten.add(slot)
                        retained.add(premiseSlot)
                        changed = true
                    }
                }
            }
        }

        val done = (!work.stopped && !control()) || matrix.infeasible
        if (done) matrix.syncCursor(cursor)
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = !done)
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun processSparsifyTarget(
        columns: MatrixColumns,
        pivots: IntLongLookup,
        eqRow: MatrixRow.LongRow,
        eqMag: Long,
        targetLong: MatrixRow.LongRow,
        maxScale: Long,
        work: Work,
        ratioCounts: LinkedHashMap<RatioKey, Int>,
        outRefs: IntArrayList,
        outCoeffs: LongArrayList,
    ): MatrixRow? {
        var targetMag = 0L
        for (k in 0 until targetLong.size) {
            if (!work.visit()) return null
            val c = targetLong.coeffs[k]
            if (!withinGuard(c)) return null
            targetMag = maxOf(targetMag, abs(c))
        }
        ratioCounts.clear()
        for (term in 0 until targetLong.size) {
            if (!work.visit()) return null
            val pivot = pivots.getOrDefault(Term.intVar(targetLong.refs[term]), 0L)
            if (pivot == 0L) continue
            val coefficient = targetLong.coeffs[term]
            val divisor = gcdMagnitude(coefficient, pivot).toLong()
            val scale = abs(pivot) / divisor
            if (scale > maxScale) continue
            val multiplier = (coefficient / divisor) * if (pivot < 0L) -1L else 1L
            val key = RatioKey(scale, multiplier)
            ratioCounts[key] = (ratioCounts[key] ?: 0) + 1
        }
        if (ratioCounts.isEmpty()) return null
        val ordered = if (ratioCounts.size == 1) {
            listOf(ratioCounts.keys.first())
        } else {
            ratioCounts.entries.sortedByDescending { it.value }.map { it.key }
        }
        for (key in ordered) {
            if (!work.visit()) return null
            val replacement = subtractMatrixEquality(
                columns, targetLong, targetMag, eqRow, eqMag, key.scale, key.multiplier, maxScale, work,
                outRefs, outCoeffs,
            )
            if (work.stopped) return null
            if (replacement != null) return replacement
        }
        return null
    }

    // --- Helpers ---

    private fun isExactIntMatrixRow(row: MatrixRow?, columns: MatrixColumns): Boolean =
        row != null && row.size > 0 && isAffineFoldableRow(row, columns)

    private fun isSparsifiableTarget(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (!isExactIntMatrixRow(row, columns)) return false
        val longRow = row as MatrixRow.LongRow
        return sidesWithinGuard(longRow, longRow.lower, longRow.upper)
    }

    private fun withinGuard(value: Long): Boolean = value in -SUB_SUM_OVERFLOW_GUARD..SUB_SUM_OVERFLOW_GUARD

    // Whether `lower` and `upper` leave headroom on the sides that `row` states.
    private fun sidesWithinGuard(row: MatrixRow.LongRow, lower: Long, upper: Long): Boolean =
        (!(row.hasLower || row.excluded) || withinGuard(lower)) && (!row.hasUpper || withinGuard(upper))

    private fun isSparsifiableEquality(row: MatrixRow?, columns: MatrixColumns): Boolean {
        if (!isSparsifiableTarget(row, columns)) return false
        val longRow = row as MatrixRow.LongRow
        return !longRow.excluded && longRow.isPoint
    }

    private fun collectMatrixDefinitions(matrix: PresolveMatrix, work: Work): List<Definition> {
        val out = ArrayList<Definition>()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return emptyList()
            val row = matrix.rowOrNull(slot) ?: continue
            if (!isExactIntMatrixRow(row, matrix.columns)) continue
            val longRow = row as MatrixRow.LongRow
            if (longRow.excluded || !longRow.isPoint || longRow.size < 3) continue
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
        occ: MatrixOccurrenceIndex,
        work: Work,
    ): Int? {
        var bestVar = -1
        var bestDeg = Int.MAX_VALUE
        for (position in 0 until def.form.size) {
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
        for (position in 0 until def.form.size) {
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

    private fun rewriteMatrixRow(
        row: MatrixRow.LongRow,
        def: Definition,
        k: Long,
        columns: MatrixColumns,
        work: Work,
    ): MatrixRow? = try {
        val shift = mulExact(k, def.b)
        if (!withinGuard(shift) || !sidesWithinGuard(row, row.lower, row.upper) ||
            columns.coeffEquilibrationAdmitsIntegerSlack(k)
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
                if (variable == def.y) {
                    val merged = addExact(row.coeffs[j], k)
                    if (columns.coeffEquilibrationAdmitsIntegerSlack(merged)) return null
                }
                refs.add(row.refs[j])
                coeffs.add(row.coeffs[j])
            }
            refs.add(Term.ofIntVar(def.y))
            coeffs.add(k)
            val nextLo = if (row.hasLower || row.excluded) addExact(row.lower, shift) else 0L
            val nextHi = if (row.hasUpper) addExact(row.upper, shift) else 0L
            row.withTerms(refs.toIntArray(), coeffs.toLongArray(), nextLo, nextHi, row.activator)
        }
    } catch (_: CheckedLongOverflowException) {
        null
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun subtractMatrixEquality(
        columns: MatrixColumns,
        target: MatrixRow.LongRow,
        targetMag: Long,
        equality: MatrixRow.LongRow,
        equalityMag: Long,
        scale: Long,
        multiplier: Long,
        maxScale: Long,
        work: Work,
        outRefs: IntArrayList,
        outCoeffs: LongArrayList,
    ): MatrixRow? = try {
        val growthLimit = minOf(SUB_SUM_OVERFLOW_GUARD, maxScale * maxOf(targetMag, equalityMag))
        outRefs.clear()
        outCoeffs.clear()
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
                if (coeff !in -growthLimit..growthLimit || columns.coeffEquilibrationAdmitsIntegerSlack(coeff)) {
                    return null
                }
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
            if (!sidesWithinGuard(target, nextLo, nextHi) || !work.visit()) {
                null
            } else {
                target.withTerms(outRefs.toIntArray(), outCoeffs.toLongArray(), nextLo, nextHi, target.activator)
            }
        }
    } catch (_: CheckedLongOverflowException) {
        null
    }
}
