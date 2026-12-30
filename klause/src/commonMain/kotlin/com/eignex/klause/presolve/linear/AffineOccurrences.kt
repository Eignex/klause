package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.linearRows
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.PresolveShared.fitsHalfLong
import com.eignex.klause.presolve.linear.AffineSingletons.AffineCandidate
import com.eignex.klause.util.isExactSum
import com.eignex.klause.util.linearRowActivity
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

internal fun isAffineDefinition(row: MatrixRow?, columns: MatrixColumns): Boolean =
    row is MatrixRow.LongRow && row.isIntOnly && row.size >= 2 && row.lower != Long.MIN_VALUE &&
        DependentEqualities.isUnconditionalExactEquality(row) &&
        !columns.rowEquilibrationAdmitsIntegerSlack(row.coeffs)

internal fun isAffineFoldableRow(row: MatrixRow?, columns: MatrixColumns): Boolean =
    row is MatrixRow.LongRow && row.isUnconditional && row.isIntOnly && row.hasPlainSides &&
        !columns.rowEquilibrationAdmitsIntegerSlack(row.coeffs)

private fun aliasFactorOverflowsLong(factor: Factor, x: Int, replacement: Int): Boolean {
    for (row in factor.linearRows) {
        if (row.constants !is IntegerConstants) continue
        var sum = 0L
        for (i in 0 until row.size) {
            val ref = row.ref(i)
            if (!Term.isInt(ref) || (Term.intVar(ref) != x && Term.intVar(ref) != replacement)) continue
            val coefficient = row.coeff(i)
            val next = sum + coefficient
            if (((sum xor next) and (coefficient xor next)) < 0L) return true
            sum = next
        }
    }
    return false
}

private fun aliasMatrixRowOverflows(row: MatrixRow, x: Int, replacement: Int): Boolean {
    val ix = row.indexOfRef(Term.ofIntVar(x))
    if (ix < 0) return false
    val iy = row.indexOfRef(Term.ofIntVar(replacement))
    if (iy < 0) return false
    return when (row) {
        is MatrixRow.LongRow -> addExactOrNull(row.coeffs[ix], row.coeffs[iy]) == null
        is MatrixRow.WideRow -> false
        is MatrixRow.DoubleRow -> {
            val a = row.coeffs[ix]
            val b = row.coeffs[iy]
            !isExactSum(a, b, a + b)
        }
    }
}

private fun lowerBound(eqIds: IntArray, from: Int): Int {
    val index = eqIds.binarySearchInt(from)
    return if (index >= 0) index else -index - 1
}

// Per-pass affine working state directly over PresolveMatrix and its shared MatrixOccurrenceIndex.
internal class MatrixAffineState(
    val matrix: PresolveMatrix,
    private val baseEqIds: IntArray,
) {
    private val promoted = IntArrayList(0)
    private val promotedSet = IntHashSet()
    private val workWeight = DEFAULT_PASS_WORK_WEIGHT
    private val foldAbsorbCap = matrix.tuning.foldAbsorbCap

    // Folds absorbed per slot, grown lazily as new rows are added.
    private val absorbed = IntArrayList(matrix.slotCount + 1).apply { repeat(matrix.slotCount) { add(0) } }

    // Per-variable count of at-cap foldable rows mentioning it, so anyOtherLinearAtAbsorbCap answers in O(1).
    private val atCapCount = IntArray(matrix.numIntVars)

    val size: Int get() = matrix.slotCount

    private fun absorbedOf(slot: Int): Int = if (slot < absorbed.size) absorbed[slot] else 0

    private fun setAbsorbed(slot: Int, value: Int) {
        while (absorbed.size <= slot) absorbed.add(0)
        absorbed[slot] = value
    }

    private fun inBaseEq(id: Int): Boolean {
        val p = lowerBound(baseEqIds, id)
        return p < baseEqIds.size && baseEqIds[p] == id
    }

    fun nextEqId(from: Int): Int {
        val p = lowerBound(baseEqIds, from)
        var best = if (p < baseEqIds.size) baseEqIds[p] else matrix.slotCount
        for (k in 0 until promoted.size) {
            val id = promoted[k]
            if (id in from until best) best = id
        }
        return best
    }

    fun promotedCount(): Int = promoted.size

    fun promotedAt(k: Int): Int = promoted[k]

    fun forEachEqId(action: (Int) -> Boolean) {
        for (id in baseEqIds) if (!action(id)) return
        for (k in 0 until promoted.size) if (!action(promoted[k])) return
    }

    fun degreeOf(x: Int): Int = matrix.occurrences.intDegree(x)

    fun isContained(x: Int): Boolean = matrix.occurrences.intDegree(x) == 1

    fun readDefinition(slot: Int, scan: PresolveScan): MatrixRow.LongRow? {
        val row = matrix.readRow(slot, scan) ?: return null
        return if (isAffineDefinition(row, matrix.columns)) row as MatrixRow.LongRow else null
    }

    // True when `accepts` holds for every live slot mentioning `x` besides `defSlot`; a stopped scan is false.
    private inline fun everyOtherSlot(defSlot: Int, x: Int, scan: PresolveScan, accepts: (Int) -> Boolean): Boolean {
        var accepted = true
        matrix.occurrences.forEachIntSlot(x, matrix, scan) { slot ->
            if (slot != defSlot) {
                scan.charge(workWeight)
                accepted = !scan.poll() && accepts(slot)
            }
            accepted
        }
        return accepted && !scan.stopped
    }

    fun otherOccurrencesAllLinear(defSlot: Int, x: Int, scan: PresolveScan): Boolean =
        everyOtherSlot(defSlot, x, scan) { slot -> isAffineFoldableRow(matrix.readRow(slot, scan), matrix.columns) }

    fun otherOccurrencesAffineSubstitutable(
        defSlot: Int,
        x: Int,
        scale: Int,
        offset: Int,
        replacement: Int,
        scan: PresolveScan,
    ): Boolean = everyOtherSlot(defSlot, x, scan) { slot ->
        val row = matrix.readRow(slot, scan)
        val factor = if (row == null) matrix.factorOrNull(slot) else null
        when {
            row != null -> isAffineFoldableRow(row, matrix.columns)
            factor == null -> true
            else -> factor.canSubstituteAffine(x, scale, offset, replacement)
        }
    }

    fun foldOverflowsLong(
        defSlot: Int,
        x: Int,
        termVars: IntArray,
        termCoeffs: LongArray,
        constTerm: Long,
        scan: PresolveScan,
    ): Boolean {
        val termsSmall = fitsHalfLong(constTerm) && fitsHalfLong(termCoeffs)
        return !everyOtherSlot(defSlot, x, scan) { slot ->
            val row = matrix.readRow(slot, scan)
            row == null || !isAffineFoldableRow(row, matrix.columns) ||
                !foldMatrixRowOverflowsLong(row as MatrixRow.LongRow, x, termVars, termCoeffs, constTerm, termsSmall)
        }
    }

    fun foldPreservesTolerance(
        defSlot: Int,
        x: Int,
        termVars: IntArray,
        termCoeffs: LongArray,
        scan: PresolveScan,
    ): Boolean {
        val columns = matrix.columns
        if (!columns.semantics.relaxesRows(0)) return true
        return everyOtherSlot(defSlot, x, scan) { slot ->
            val row = matrix.readRow(slot, scan)
            row == null || (
                isAffineFoldableRow(row, columns) &&
                    foldMatrixRowPreservesTolerance(row as MatrixRow.LongRow, x, termVars, termCoeffs, columns)
                )
        }
    }

    fun aliasPreservesTolerance(defSlot: Int, x: Int, replacement: Int, scan: PresolveScan): Boolean {
        val columns = matrix.columns
        if (!columns.relaxesRows) return true
        val xRef = Term.ofIntVar(x)
        val yRef = Term.ofIntVar(replacement)
        return everyOtherSlot(defSlot, x, scan) { slot ->
            val row = matrix.readRow(slot, scan)
            row == null || aliasRowPreservesTolerance(row, xRef, yRef, columns)
        }
    }

    fun aliasOverflowsLong(defSlot: Int, x: Int, replacement: Int, scan: PresolveScan): Boolean =
        !everyOtherSlot(defSlot, x, scan) { slot ->
            val row = matrix.readRow(slot, scan)
            if (row != null) {
                !aliasMatrixRowOverflows(row, x, replacement)
            } else {
                val factor = matrix.factorOrNull(slot)
                factor == null || !aliasFactorOverflowsLong(factor, x, replacement)
            }
        }

    fun anyOtherLinearAtAbsorbCap(defSlot: Int, x: Int): Boolean {
        val total = atCapCount[x]
        if (total == 0) return false
        val selfAtCap = absorbedOf(defSlot) >= foldAbsorbCap &&
            isAffineFoldableRow(matrix.rowOrNull(defSlot), matrix.columns)
        return total > if (selfAtCap) 1 else 0
    }

    fun dropDefinition(slot: Int, scan: PresolveScan) {
        val row = matrix.rowOrNull(slot)
        if (row != null && absorbedOf(slot) >= foldAbsorbCap && isAffineFoldableRow(row, matrix.columns)) {
            adjustAtCapRow(row, -1)
        }
        matrix.tombstone(slot, scan)
    }

    private fun adjustAtCapRow(row: MatrixRow, delta: Int) {
        for (k in 0 until row.size) {
            val ref = row.refs[k]
            if (Term.isInt(ref)) atCapCount[Term.intVar(ref)] += delta
        }
    }

    // The eliminated variable's domain survives as rows over the terms that replace it.
    private fun addDomainBounds(c: AffineCandidate, scan: PresolveScan) {
        if (matrix.infeasible) return
        for (boundRow in domainBoundsOnTerms(matrix.columns, c)) {
            matrix.addRow(boundRow, foldSingleVar = true, control = scan)
            if (matrix.infeasible) break
        }
    }

    // Replaces the row of [slot], counts it again when it stays [atCap], and offers a new definition as a pivot.
    private fun storeRewritten(slot: Int, old: MatrixRow, new: MatrixRow, atCap: Boolean, scan: PresolveScan) {
        val columns = matrix.columns
        val wasDefinition = isAffineDefinition(old, columns)
        if (!matrix.replaceRow(slot, new, foldSingleVar = true, control = scan)) return
        val stored = matrix.rowOrNull(slot) ?: return
        if (atCap && isAffineFoldableRow(stored, columns)) adjustAtCapRow(stored, 1)
        if (isAffineDefinition(stored, columns) && !wasDefinition && !inBaseEq(slot) && promotedSet.add(slot)) {
            promoted.add(slot)
        }
    }

    fun fold(c: AffineCandidate, scan: PresolveScan) {
        val singlePartner = c.termVars.size == 1
        val toRewrite = matrix.liveIntSlots(c.x, scan)
        for (slot in toRewrite) {
            if (slot == c.defIdx || matrix.infeasible) continue
            val row = matrix.readRow(slot, scan)
            if (row != null) {
                if (!isAffineFoldableRow(row, matrix.columns)) continue
                val longRow = row as MatrixRow.LongRow
                val ix = longRow.indexOfRef(Term.ofIntVar(c.x))
                if (ix < 0) continue
                val nextRow = foldAffineIntoMatrixRow(longRow, ix, c)
                val folds = absorbedOf(slot) + 1
                if (folds > foldAbsorbCap) adjustAtCapRow(longRow, -1)
                setAbsorbed(slot, folds)
                storeRewritten(slot, longRow, nextRow, atCap = folds >= foldAbsorbCap, scan)
            } else if (singlePartner) {
                val factor = matrix.factorOrNull(slot) ?: continue
                scan.charge(workWeight * (1L + factor.structuralKeyWeight))
                val next = requireNotNull(
                    factor.substituteAffine(c.x, c.termCoeffs[0].toInt(), c.constTerm.toInt(), c.termVars[0]),
                ) {
                    "substituteAffine returned null for a factor accepted by the candidate gate"
                }
                if (next !== factor) {
                    matrix.replaceFactor(slot, next, scan)
                }
            }
        }
        dropDefinition(c.defIdx, scan)
        addDomainBounds(c, scan)
    }

    fun alias(c: AffineCandidate, scan: PresolveScan) {
        val y = c.termVars[0]
        val mapping = VarRemap.intAlias(matrix.numBoolVars, matrix.numIntVars, c.x, y)
        val touched = matrix.liveIntSlots(c.x, scan)
        for (slot in touched) {
            if (slot == c.defIdx || matrix.infeasible) continue
            val row = matrix.readRow(slot, scan)
            if (row != null) {
                val wasAtCap = absorbedOf(slot) >= foldAbsorbCap && isAffineFoldableRow(row, matrix.columns)
                if (wasAtCap) adjustAtCapRow(row, -1)
                storeRewritten(slot, row, aliasMatrixRow(row, c.x, y), wasAtCap, scan)
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                scan.charge(workWeight * (1L + factor.structuralKeyWeight))
                val remapped = factor.remap(mapping)
                if (remapped !== factor) {
                    matrix.replaceFactor(slot, remapped, scan)
                }
            }
        }
        dropDefinition(c.defIdx, scan)
        atCapCount[c.x] = 0
        addDomainBounds(c, scan)
    }

    companion object {
        fun build(matrix: PresolveMatrix, scan: PresolveScan): MatrixAffineState? {
            val eqIds = IntArrayList(0)
            for (slot in 0 until matrix.slotCount) {
                if (!matrix.isLive(slot)) continue
                scan.charge(1L)
                if (scan.poll()) return null
                val row = matrix.rowOrNull(slot) ?: continue
                if (isAffineDefinition(row, matrix.columns)) {
                    matrix.chargeRowRead(row, scan)
                    eqIds.add(slot)
                }
            }
            return MatrixAffineState(matrix, eqIds.toIntArray())
        }
    }
}

private fun foldAffineIntoMatrixRow(row: MatrixRow.LongRow, ix: Int, c: AffineCandidate): MatrixRow {
    val cX = row.coeffs[ix]
    val newSize = row.size - 1 + c.termVars.size
    val newRefs = IntArray(newSize)
    val newCoeffs = LongArray(newSize)
    var w = 0
    for (j in 0 until row.size) {
        if (j == ix) continue
        newRefs[w] = row.refs[j]
        newCoeffs[w] = row.coeffs[j]
        w++
    }
    for (k in c.termVars.indices) {
        newRefs[w] = Term.ofIntVar(c.termVars[k])
        newCoeffs[w] = cX * c.termCoeffs[k]
        w++
    }
    val shift = cX * c.constTerm
    val nextLower = if (row.hasLower || row.excluded) row.lower - shift else 0L
    val nextUpper = if (row.hasUpper) row.upper - shift else 0L
    return row.withTerms(newRefs, newCoeffs, nextLower, nextUpper, row.activator)
}

private fun aliasMatrixRow(row: MatrixRow, x: Int, y: Int): MatrixRow {
    val xRef = Term.ofIntVar(x)
    val yRef = Term.ofIntVar(y)
    return row.withRefs(IntArray(row.size) { k -> if (row.refs[k] == xRef) yRef else row.refs[k] })
}

private fun domainBoundsOnTerms(columns: MatrixColumns, c: AffineCandidate): List<MatrixRow> {
    val rows = ArrayList<MatrixRow>(2)
    val refs = IntArray(c.termVars.size) { Term.ofIntVar(c.termVars[it]) }
    if (columns.hasIntUpper(c.x)) {
        val bound = columns.intUpper(c.x) - c.constTerm
        if (termActivity(columns, c, upper = true)?.let { it > bound } != false) {
            rows.add(MatrixRow.ofRelation(refs.copyOf(), c.termCoeffs.copyOf(), LinearOp.LE, bound))
        }
    }
    if (columns.hasIntLower(c.x)) {
        val bound = columns.intLower(c.x) - c.constTerm
        if (termActivity(columns, c, upper = false)?.let { it < bound } != false) {
            rows.add(MatrixRow.ofRelation(refs.copyOf(), c.termCoeffs.copyOf(), LinearOp.GE, bound))
        }
    }
    return rows
}

private fun termActivity(columns: MatrixColumns, c: AffineCandidate, upper: Boolean): Long? = try {
    linearRowActivity(
        c.termVars.size, 0L, maximum = upper,
        coefficient = { c.termCoeffs[it] },
        bound = { index, takeUpper ->
            val variable = c.termVars[index]
            if (takeUpper) {
                if (!columns.hasIntUpper(variable)) return null
                columns.intUpper(variable)
            } else {
                if (!columns.hasIntLower(variable)) return null
                columns.intLower(variable)
            }
        },
    ) { total, coefficient, endpoint ->
        addExact(total, mulExact(coefficient, endpoint))
    }
} catch (_: CheckedLongOverflowException) {
    null
}

private fun aliasRowPreservesTolerance(row: MatrixRow, xRef: Int, yRef: Int, columns: MatrixColumns): Boolean {
    // Merging x into y only alters coefficients/equilibration/activity when y already appears in the row.
    val iy = row.indexOfRef(yRef)
    if (iy < 0) return true
    val exactInt = row is MatrixRow.LongRow && row.isIntOnly &&
        row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE &&
        !columns.rowEquilibrationAdmitsIntegerSlack(row.coeffs)
    if (!exactInt) return false
    val ix = row.indexOfRef(xRef)
    val merged = if (ix >= 0) addExactOrNull(row.coeffs[ix], row.coeffs[iy]) else 0L
    return merged != null && !columns.coeffEquilibrationAdmitsIntegerSlack(merged)
}

private fun foldMatrixRowPreservesTolerance(
    row: MatrixRow.LongRow,
    x: Int,
    termVars: IntArray,
    termCoeffs: LongArray,
    columns: MatrixColumns,
): Boolean {
    val ix = row.indexOfRef(Term.ofIntVar(x))
    return ix < 0 || try {
        val cX = row.coeffs[ix]
        termVars.indices.all { k ->
            val prod = mulExact(cX, termCoeffs[k])
            val iy = row.indexOfRef(Term.ofIntVar(termVars[k]))
            val nextCoeff = if (iy >= 0) addExact(row.coeffs[iy], prod) else prod
            !columns.coeffEquilibrationAdmitsIntegerSlack(nextCoeff)
        }
    } catch (_: CheckedLongOverflowException) {
        false
    }
}

private fun foldMatrixRowOverflowsLong(
    row: MatrixRow.LongRow,
    x: Int,
    termVars: IntArray,
    termCoeffs: LongArray,
    constTerm: Long,
    termsSmall: Boolean,
): Boolean {
    val ix = row.indexOfRef(Term.ofIntVar(x))
    if (ix < 0) return false
    val cX = row.coeffs[ix]
    if (termsSmall && fitsHalfLong(cX) &&
        (!row.hasLower || fitsHalfLong(row.lower)) &&
        (!row.hasUpper || fitsHalfLong(row.upper)) &&
        (!row.excluded || fitsHalfLong(row.lower)) &&
        fitsHalfLong(row.coeffs)
    ) {
        return false
    }
    return try {
        val shift = mulExact(cX, constTerm)
        if (row.hasLower || row.excluded) subExact(row.lower, shift)
        if (row.hasUpper) subExact(row.upper, shift)
        for (k in termVars.indices) {
            val prod = mulExact(cX, termCoeffs[k])
            val iy = row.indexOfRef(Term.ofIntVar(termVars[k]))
            if (iy >= 0) addExact(row.coeffs[iy], prod)
        }
        false
    } catch (_: CheckedLongOverflowException) {
        true
    }
}
