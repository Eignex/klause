package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.linearRows
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.linear.AffineSingletons.AffineCandidate
import com.eignex.klause.presolve.linear.AffineSingletons.FOLD_ABSORB_CAP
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

internal fun isAffineDefinition(row: MatrixRow?): Boolean {
    if (row !is MatrixRow.LongRow) return false
    return row.isUnconditional && row.isIntOnly && row.size >= 2 &&
        !row.excluded && row.hasLower && row.hasUpper && row.lower == row.upper &&
        !row.lowerStrict && !row.upperStrict &&
        row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE &&
        row.lower != Long.MIN_VALUE
}

internal fun isAffineFoldableRow(row: MatrixRow?, rewriteStructured: Boolean): Boolean {
    if (row !is MatrixRow.LongRow) return false
    if (!row.isIntOnly || row.lowerStrict || row.upperStrict) return false
    if (row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) return false
    if (row.isUnconditional) return true
    if (!rewriteStructured) return false
    return row.excluded || !row.hasLower || !row.hasUpper || row.lower == row.upper
}

private fun isPlainLinearSlot(matrix: PresolveMatrix, slot: Int, row: MatrixRow): Boolean {
    val origin = matrix.originOrNull(slot)
    if (origin != null) return origin is Linear && origin.isPlainIntegerRow
    return row is MatrixRow.LongRow && row.isUnconditional && row.isIntOnly &&
        !row.lowerStrict && !row.upperStrict &&
        row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE &&
        (row.excluded || !row.hasLower || !row.hasUpper || row.lower == row.upper)
}

private fun isBinaryPartitionRow(columns: MatrixColumns, row: MatrixRow, scan: PresolveScan): Boolean {
    if (row !is MatrixRow.LongRow) return false
    if (!row.isUnconditional || !row.isIntOnly || row.size < 2 || row.excluded) return false
    if (!row.hasLower || !row.hasUpper || row.lower != row.upper || row.lower == 0L) return false
    if (row.lowerStrict || row.upperStrict || row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) return false
    val bound = row.lower
    for (k in 0 until row.size) {
        scan.charge(1L)
        if (scan.poll()) return true
        val v = Term.intVar(row.refs[k])
        if (row.coeffs[k] != bound || !columns.isIntClosed(v) ||
            columns.intLower(v) < 0L || columns.intUpper(v) > 1L
        ) {
            return false
        }
    }
    return true
}

internal fun protectedStructureColumnsOnMatrix(matrix: PresolveMatrix, scan: PresolveScan): IntHashSet? {
    val protected = IntHashSet()
    val columns = matrix.columns
    for (slot in 0 until matrix.slotCount) {
        if (!matrix.isLive(slot)) continue
        scan.charge(1L)
        if (scan.poll()) return null
        val row = matrix.rowOrNull(slot)
        if (row != null) {
            if (!row.hasInts) continue
            val structured = !isPlainLinearSlot(matrix, slot, row) || isBinaryPartitionRow(columns, row, scan)
            if (scan.stopped) return null
            if (!structured) continue
            for (k in 0 until row.size) {
                scan.charge(1L)
                if (scan.poll()) return null
                val ref = row.refs[k]
                if (Term.isInt(ref)) protected.add(Term.intVar(ref))
            }
        } else {
            val factor = matrix.factorOrNull(slot) ?: continue
            if (factor is Clause) continue
            for (v in factor.intVars) {
                scan.charge(1L)
                if (scan.poll()) return null
                protected.add(v)
            }
        }
    }
    return if (scan.stopped) null else protected
}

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
        is MatrixRow.DoubleRow -> !(row.coeffs[ix] + row.coeffs[iy]).isFinite()
    }
}

private fun lowerBound(eqIds: IntArray, from: Int): Int {
    val index = eqIds.binarySearchInt(from)
    return if (index >= 0) index else -index - 1
}

// Per-pass affine working state directly over PresolveMatrix and its shared MatrixOccurrenceIndex.
internal class MatrixAffineState(
    val matrix: PresolveMatrix,
    val rewriteStructured: Boolean,
    private val baseEqIds: IntArray,
) {
    private val promoted = IntArrayList(0)
    private val promotedSet = IntHashSet()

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

    fun degreeOf(x: Int): Int = matrix.occurrences.intDegree(x)

    fun isContained(x: Int): Boolean = matrix.occurrences.intDegree(x) == 1

    fun readDefinition(slot: Int, scan: PresolveScan): MatrixRow.LongRow? {
        val row = matrix.readRow(slot, scan) ?: return null
        return if (isAffineDefinition(row)) row as MatrixRow.LongRow else null
    }

    fun rewriteWeight(defSlot: Int, x: Int, scan: PresolveScan): Long {
        var weight = 0L
        var aborted = false
        matrix.occurrences.forEachIntSlot(x, matrix, scan) { slot ->
            scan.charge(AFFINE_WORK_WEIGHT)
            if (scan()) {
                aborted = true
                return@forEachIntSlot false
            }
            if (slot != defSlot) {
                weight += slotRewriteWeight(slot)
                if (scan()) {
                    aborted = true
                    return@forEachIntSlot false
                }
            }
            true
        }
        return if (aborted || scan.stopped) Long.MAX_VALUE else weight
    }

    private fun slotRewriteWeight(slot: Int): Long {
        val factor = matrix.factorOrNull(slot)
        if (factor != null) return factor.structuralKeyWeight.coerceAtLeast(1).toLong()
        val origin = matrix.originOrNull(slot)
        if (origin != null) return origin.structuralKeyWeight.coerceAtLeast(1).toLong()
        val row = matrix.rowOrNull(slot) ?: return 0L
        return (1 + row.size).toLong()
    }

    fun otherOccurrencesAllLinear(defSlot: Int, x: Int, scan: PresolveScan): Boolean {
        var allLinear = true
        matrix.occurrences.forEachIntSlot(x, matrix, scan) { slot ->
            if (slot == defSlot) return@forEachIntSlot true
            scan.charge(AFFINE_WORK_WEIGHT)
            if (scan.poll()) {
                allLinear = false
                return@forEachIntSlot false
            }
            val row = matrix.readRow(slot, scan)
            if (!isAffineFoldableRow(row, rewriteStructured)) {
                allLinear = false
                return@forEachIntSlot false
            }
            true
        }
        return allLinear && !scan.stopped
    }

    fun otherOccurrencesAffineSubstitutable(
        defSlot: Int,
        x: Int,
        scale: Int,
        offset: Int,
        replacement: Int,
        scan: PresolveScan,
    ): Boolean {
        var ok = true
        matrix.occurrences.forEachIntSlot(x, matrix, scan) { slot ->
            if (slot == defSlot) return@forEachIntSlot true
            scan.charge(AFFINE_WORK_WEIGHT)
            if (scan.poll()) {
                ok = false
                return@forEachIntSlot false
            }
            val row = matrix.readRow(slot, scan)
            if (row != null) {
                if (!isAffineFoldableRow(row, rewriteStructured)) {
                    ok = false
                    return@forEachIntSlot false
                }
                return@forEachIntSlot true
            }
            val factor = matrix.factorOrNull(slot) ?: return@forEachIntSlot true
            val accepted = if (factor is ComparisonClause) {
                rewriteStructured && factor.canSubstituteAffine(x, scale, offset, scan)
            } else {
                factor.canSubstituteAffine(x, scale, offset, replacement)
            }
            if (!accepted) {
                ok = false
                return@forEachIntSlot false
            }
            true
        }
        return ok && !scan.stopped
    }

    fun foldOverflowsLong(
        defSlot: Int,
        x: Int,
        termVars: IntArray,
        termCoeffs: LongArray,
        constTerm: Long,
        scan: PresolveScan,
    ): Boolean {
        val termsSmall = termsFitHalfLong(constTerm, termCoeffs)
        var overflows = false
        matrix.occurrences.forEachIntSlot(x, matrix, scan) { slot ->
            if (slot == defSlot) return@forEachIntSlot true
            scan.charge(AFFINE_WORK_WEIGHT)
            if (scan.poll()) {
                overflows = true
                return@forEachIntSlot false
            }
            val row = matrix.readRow(slot, scan) ?: return@forEachIntSlot true
            if (isAffineFoldableRow(row, rewriteStructured) &&
                foldMatrixRowOverflowsLong(row as MatrixRow.LongRow, x, termVars, termCoeffs, constTerm, termsSmall)
            ) {
                overflows = true
                return@forEachIntSlot false
            }
            true
        }
        return overflows || scan.stopped
    }

    fun aliasOverflowsLong(defSlot: Int, x: Int, replacement: Int, scan: PresolveScan): Boolean {
        var overflows = false
        matrix.occurrences.forEachIntSlot(x, matrix, scan) { slot ->
            if (slot == defSlot) return@forEachIntSlot true
            scan.charge(AFFINE_WORK_WEIGHT)
            if (scan.poll()) {
                overflows = true
                return@forEachIntSlot false
            }
            val row = matrix.readRow(slot, scan)
            if (row != null) {
                if (aliasMatrixRowOverflows(row, x, replacement)) {
                    overflows = true
                    return@forEachIntSlot false
                }
                return@forEachIntSlot true
            }
            val factor = matrix.factorOrNull(slot) ?: return@forEachIntSlot true
            if (aliasFactorOverflowsLong(factor, x, replacement)) {
                overflows = true
                return@forEachIntSlot false
            }
            true
        }
        return overflows || scan.stopped
    }

    fun anyOtherLinearAtAbsorbCap(defSlot: Int, x: Int): Boolean {
        val total = atCapCount[x]
        if (total == 0) return false
        val self = if (absorbedOf(defSlot) >= FOLD_ABSORB_CAP &&
            isAffineFoldableRow(matrix.rowOrNull(defSlot), rewriteStructured)
        ) 1 else 0
        return total - self > 0
    }

    fun dropDefinition(slot: Int, scan: PresolveScan) {
        val row = matrix.rowOrNull(slot)
        if (row != null && absorbedOf(slot) >= FOLD_ABSORB_CAP && isAffineFoldableRow(row, rewriteStructured)) {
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

    fun fold(c: AffineCandidate, scan: PresolveScan): Int {
        val singlePartner = c.termVars.size == 1
        val toRewrite = matrix.liveIntSlots(c.x, scan)
        var minTouched = c.defIdx
        for (slot in toRewrite) if (slot < minTouched) minTouched = slot
        for (slot in toRewrite) {
            if (slot == c.defIdx || matrix.infeasible) continue
            val row = matrix.readRow(slot, scan)
            if (row != null) {
                if (!isAffineFoldableRow(row, rewriteStructured)) continue
                val longRow = row as MatrixRow.LongRow
                val ix = longRow.indexOfRef(Term.ofIntVar(c.x))
                if (ix < 0) continue
                val nextRow = foldAffineIntoMatrixRow(longRow, ix, c)
                val was = absorbedOf(slot)
                val wasDef = isAffineDefinition(longRow)
                if (was >= FOLD_ABSORB_CAP) adjustAtCapRow(longRow, -1)
                setAbsorbed(slot, was + 1)
                val stillLive = matrix.replaceRow(slot, nextRow, foldSingleVar = true, control = scan)
                if (stillLive) {
                    val stored = matrix.rowOrNull(slot)
                    if (stored != null) {
                        if (was + 1 >= FOLD_ABSORB_CAP && isAffineFoldableRow(stored, rewriteStructured)) {
                            adjustAtCapRow(stored, 1)
                        }
                        if (isAffineDefinition(stored) && !wasDef && !inBaseEq(slot) && promotedSet.add(slot)) {
                            promoted.add(slot)
                        }
                    }
                }
            } else if (singlePartner) {
                val factor = matrix.factorOrNull(slot) ?: continue
                scan.charge(AFFINE_WORK_WEIGHT * (1L + factor.structuralKeyWeight))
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
        if (!matrix.infeasible) {
            for (boundRow in domainBoundsOnTerms(matrix.columns, c)) {
                matrix.addRow(boundRow, foldSingleVar = true, control = scan)
                if (matrix.infeasible) break
            }
        }
        return minTouched
    }

    fun alias(c: AffineCandidate, scan: PresolveScan): Int {
        val y = c.termVars[0]
        val mapping = VarRemap.intAlias(matrix.numBoolVars, matrix.numIntVars, c.x, y)
        val touched = matrix.liveIntSlots(c.x, scan)
        var minTouched = c.defIdx
        for (slot in touched) if (slot < minTouched) minTouched = slot
        for (slot in touched) {
            if (slot == c.defIdx || matrix.infeasible) continue
            val row = matrix.readRow(slot, scan)
            if (row != null) {
                val wasAtCap = absorbedOf(slot) >= FOLD_ABSORB_CAP && isAffineFoldableRow(row, rewriteStructured)
                val wasDef = isAffineDefinition(row)
                if (wasAtCap) adjustAtCapRow(row, -1)
                val remapped = aliasMatrixRow(row, c.x, y)
                val stillLive = matrix.replaceRow(slot, remapped, foldSingleVar = true, control = scan)
                if (stillLive) {
                    val stored = matrix.rowOrNull(slot)
                    if (stored != null) {
                        if (wasAtCap && isAffineFoldableRow(stored, rewriteStructured)) {
                            adjustAtCapRow(stored, 1)
                        }
                        if (isAffineDefinition(stored) && !wasDef && !inBaseEq(slot) && promotedSet.add(slot)) {
                            promoted.add(slot)
                        }
                    }
                }
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                scan.charge(AFFINE_WORK_WEIGHT * (1L + factor.structuralKeyWeight))
                val remapped = factor.remap(mapping)
                if (remapped !== factor) {
                    matrix.replaceFactor(slot, remapped, scan)
                }
            }
        }
        dropDefinition(c.defIdx, scan)
        atCapCount[c.x] = 0
        if (!matrix.infeasible) {
            for (boundRow in domainBoundsOnTerms(matrix.columns, c)) {
                matrix.addRow(boundRow, foldSingleVar = true, control = scan)
                if (matrix.infeasible) break
            }
        }
        return minTouched
    }

    companion object {
        fun build(
            matrix: PresolveMatrix,
            rewriteStructured: Boolean,
            scan: PresolveScan,
        ): MatrixAffineState? {
            val eqIds = IntArrayList(0)
            for (slot in 0 until matrix.slotCount) {
                if (!matrix.isLive(slot)) continue
                scan.charge(1L)
                if (scan.poll()) return null
                val row = matrix.rowOrNull(slot) ?: continue
                if (isAffineDefinition(row)) {
                    matrix.chargeRowRead(row, scan)
                    eqIds.add(slot)
                }
            }
            return MatrixAffineState(matrix, rewriteStructured, eqIds.toIntArray())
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
    return MatrixRow.ofLong(
        refs = newRefs,
        coeffs = newCoeffs,
        hasLower = row.hasLower,
        lower = nextLower,
        hasUpper = row.hasUpper,
        upper = nextUpper,
        lowerStrict = row.lowerStrict,
        upperStrict = row.upperStrict,
        excluded = row.excluded,
        activator = row.activator,
    )
}

private fun aliasMatrixRow(row: MatrixRow, x: Int, y: Int): MatrixRow {
    val xRef = Term.ofIntVar(x)
    val yRef = Term.ofIntVar(y)
    val newRefs = IntArray(row.size) { k -> if (row.refs[k] == xRef) yRef else row.refs[k] }
    return when (row) {
        is MatrixRow.LongRow -> MatrixRow.ofLong(
            refs = newRefs,
            coeffs = row.coeffs.copyOf(),
            hasLower = row.hasLower,
            lower = row.lower,
            hasUpper = row.hasUpper,
            upper = row.upper,
            lowerStrict = row.lowerStrict,
            upperStrict = row.upperStrict,
            excluded = row.excluded,
            activator = row.activator,
            lowerDivisor = row.lowerDivisor,
            upperDivisor = row.upperDivisor,
        )
        is MatrixRow.WideRow -> MatrixRow.ofWide(
            refs = newRefs,
            coeffs = row.coeffs.copyOf(),
            lower = row.lower,
            upper = row.upper,
            lowerStrict = row.lowerStrict,
            upperStrict = row.upperStrict,
            excluded = row.excluded,
            activator = row.activator,
            lowerDivisor = row.lowerDivisor,
            upperDivisor = row.upperDivisor,
        )
        is MatrixRow.DoubleRow -> MatrixRow.ofDouble(
            refs = newRefs,
            coeffs = row.coeffs.copyOf(),
            lower = row.lower,
            upper = row.upper,
            lowerStrict = row.lowerStrict,
            upperStrict = row.upperStrict,
            excluded = row.excluded,
            activator = row.activator,
        )
    }
}

private fun domainBoundsOnTerms(columns: MatrixColumns, c: AffineCandidate): List<MatrixRow> {
    val rows = ArrayList<MatrixRow>(2)
    val refs = IntArray(c.termVars.size) { Term.ofIntVar(c.termVars[it]) }
    if (columns.hasIntUpper(c.x)) {
        val bound = columns.intUpper(c.x) - c.constTerm
        if (termActivity(columns, c, upper = true)?.let { it > bound } != false) {
            rows.add(
                MatrixRow.ofLong(
                    refs = refs.copyOf(),
                    coeffs = c.termCoeffs.copyOf(),
                    hasLower = false,
                    lower = 0L,
                    hasUpper = true,
                    upper = bound,
                ),
            )
        }
    }
    if (columns.hasIntLower(c.x)) {
        val bound = columns.intLower(c.x) - c.constTerm
        if (termActivity(columns, c, upper = false)?.let { it < bound } != false) {
            rows.add(
                MatrixRow.ofLong(
                    refs = refs.copyOf(),
                    coeffs = c.termCoeffs.copyOf(),
                    hasLower = true,
                    lower = bound,
                    hasUpper = false,
                    upper = 0L,
                ),
            )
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
        (!row.excluded || fitsHalfLong(row.lower))
    ) {
        var allSmall = true
        for (k in row.coeffs.indices) {
            if (!fitsHalfLong(row.coeffs[k])) {
                allSmall = false
                break
            }
        }
        if (allSmall) return false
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

private fun fitsHalfLong(v: Long): Boolean = v > -(1L shl 31) && v < (1L shl 31)

private fun termsFitHalfLong(constTerm: Long, termCoeffs: LongArray): Boolean {
    if (!fitsHalfLong(constTerm)) return false
    for (c in termCoeffs) if (!fitsHalfLong(c)) return false
    return true
}
