package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.nextDown
import kotlin.math.nextUp

// The implications of single probe branches, lifted into binary conflicts and variable-bound rows unless the matrix
// states them already. Columns are numbered integers first, then Booleans, then reals, and `candidate` is a probe's
// place in its sweep. A lift is admitted within `slice` and while `funded` pays for it, so a sweep that is refused one
// resumes at that candidate.
internal class ProbeImplications(
    private val numInts: Int,
    private val numBools: Int,
    private val slice: Int,
    private val funded: () -> Boolean,
) {
    private val binaries = LongHashSet()
    private val directPairs = LongHashSet()
    private val variableBounds = LongHashSet()
    private val clauses = ArrayList<Clause>()
    private val clauseCandidates = IntArrayList()
    private val rows = ArrayList<MatrixRow>()
    private val rowColumns = IntArrayList()
    private val rowOthers = IntArrayList()
    private val rowCandidates = IntArrayList()
    private var lifted = 0

    // The first candidate whose lifts are incomplete, or -1.
    var firstSkipped: Int = -1
        private set

    fun skipFrom(candidate: Int) {
        if (firstSkipped < 0) firstSkipped = candidate
    }

    fun recordPair(a: Int, b: Int) {
        directPairs.add(packUnorderedPair(a, b))
    }

    fun relates(a: Int, b: Int): Boolean = directPairs.contains(packUnorderedPair(a, b))

    fun recordBinaryClause(first: Int, second: Int) {
        binaries.add(packUnorderedPair(literalCode(first), literalCode(second)))
    }

    private fun literalCode(lit: Int): Int = binaryLitCode(numInts + Lit.variable(lit), Lit.isPositive(lit))

    // An implied row over two columns, of which `binary0` and `binary1` tell the unfixed 0/1 ones.
    fun recordImpliedRow(c0: Int, c1: Int, binary0: Boolean, binary1: Boolean, row: MatrixRow.LongRow) {
        val a0 = row.coeffs[0]
        val a1 = row.coeffs[1]
        recordImplied(c0, c1, binary0, binary1, a0.toDouble(), a1.toDouble(), row.hasLower, row.hasUpper) { upper ->
            recordLongBinaryPairHalf(c0, c1, a0, a1, if (upper) row.upper else row.lower, if (upper) 1L else -1L)
        }
    }

    @Suppress("LongParameterList")
    fun recordImpliedRow(
        c0: Int,
        c1: Int,
        binary0: Boolean,
        binary1: Boolean,
        a0: Double,
        a1: Double,
        lower: Double,
        upper: Double,
    ) {
        recordImplied(c0, c1, binary0, binary1, a0, a1, lower.isFinite(), upper.isFinite()) { isUpper ->
            if (isUpper) recordBinaryPairHalf(c0, c1, a0, a1, upper) else recordBinaryPairHalf(c0, c1, -a0, -a1, -lower)
        }
    }

    @Suppress("LongParameterList")
    private inline fun recordImplied(
        c0: Int,
        c1: Int,
        binary0: Boolean,
        binary1: Boolean,
        a0: Double,
        a1: Double,
        hasLower: Boolean,
        hasUpper: Boolean,
        recordBinaryHalf: (upper: Boolean) -> Unit,
    ) {
        when {
            binary0 && binary1 -> {
                if (hasUpper) recordBinaryHalf(true)
                if (hasLower) recordBinaryHalf(false)
            }
            binary0 != binary1 -> {
                val pCol = if (binary0) c0 else c1
                val yCol = if (binary0) c1 else c0
                val aP = if (binary0) a0 else a1
                val aY = if (binary0) a1 else a0
                if (hasUpper) recordVBoundHalf(pCol, yCol, aP, aY, 1.0)
                if (hasLower) recordVBoundHalf(pCol, yCol, aP, aY, -1.0)
            }
            else -> recordPair(c0, c1)
        }
    }

    @Suppress("LongParameterList")
    private fun recordLongBinaryPairHalf(
        c0: Int,
        c1: Int,
        a0: Long,
        a1: Long,
        rhs: Long,
        sign: Long,
    ) {
        val s0: Long
        val s1: Long
        val b: Long
        if (sign > 0L) {
            s0 = a0
            s1 = a1
            b = rhs
        } else {
            if (a0 == Long.MIN_VALUE || a1 == Long.MIN_VALUE || rhs == Long.MIN_VALUE) return
            s0 = -a0
            s1 = -a1
            b = -rhs
        }
        val forbids11 = try {
            addExact(s0, s1) > b
        } catch (_: CheckedLongOverflowException) {
            s0 > 0L && s1 > 0L
        }
        if (forbids11) binaries.add(binaryImplicationKey(c0, 1, c1, 0))
        if (s0 > b) binaries.add(binaryImplicationKey(c0, 1, c1, 1))
        if (s1 > b) binaries.add(binaryImplicationKey(c0, 0, c1, 0))
        if (0L > b) binaries.add(binaryImplicationKey(c0, 0, c1, 1))
    }

    @Suppress("LongParameterList")
    private fun recordBinaryPairHalf(
        c0: Int,
        c1: Int,
        s0: Double,
        s1: Double,
        rhs: Double,
    ) {
        if (s0 + s1 > rhs) binaries.add(binaryImplicationKey(c0, 1, c1, 0))
        if (s0 > rhs) binaries.add(binaryImplicationKey(c0, 1, c1, 1))
        if (s1 > rhs) binaries.add(binaryImplicationKey(c0, 0, c1, 0))
        if (0.0 > rhs) binaries.add(binaryImplicationKey(c0, 0, c1, 1))
    }

    @Suppress("LongParameterList")
    private fun recordVBoundHalf(
        pCol: Int,
        yCol: Int,
        aP: Double,
        aY: Double,
        sign: Double,
    ) {
        val sP = sign * aP
        val sY = sign * aY
        if (sP == 0.0 || sY == 0.0) return
        variableBounds.add(vBoundKey(pCol, if (sP > 0.0) 1 else 0, yCol, isUpper = sY > 0.0))
    }

    // The lifts return false when refused, and true when lifted or already stated.

    // `col = branchVal` implies `other = otherVal`.
    fun liftBinary(candidate: Int, col: Int, branchVal: Int, other: Int, otherVal: Int): Boolean {
        val key = binaryImplicationKey(col, branchVal, other, otherVal)
        if (binaries.contains(key)) return true
        if (!admit(candidate, binaries, key)) return false
        if (col >= numInts && other >= numInts) {
            clauses.add(
                Clause(intArrayOf(Lit.make(col - numInts, branchVal == 0), Lit.make(other - numInts, otherVal == 1))),
            )
            clauseCandidates.add(candidate)
        } else {
            addRow(candidate, col, other, binaryImplicationRow(refOf(col), branchVal, refOf(other), otherVal))
        }
        return true
    }

    // `col = branchVal` moves one bound of integer `y` from `rootBound` to `branchBound`.
    @Suppress("LongParameterList")
    fun liftIntBound(
        candidate: Int,
        col: Int,
        branchVal: Int,
        y: Int,
        isUpper: Boolean,
        rootBound: Long,
        branchBound: Long,
    ): Boolean {
        val d = if (isUpper) subExactOrNull(rootBound, branchBound) else subExactOrNull(branchBound, rootBound)
        if (d == null || d <= 0L) return true
        val key = vBoundKey(col, branchVal, y, isUpper)
        if (variableBounds.contains(key)) return true
        if (!admit(candidate, variableBounds, key)) return false
        addRow(candidate, col, y, intVBoundRow(refOf(col), branchVal, y, isUpper, rootBound, branchBound, d))
        return true
    }

    // `col = branchVal` moves one bound of real `r` by at least `d`, from `rootBound` rounded outward to `branchBound`.
    @Suppress("LongParameterList")
    fun liftRealBound(
        candidate: Int,
        col: Int,
        branchVal: Int,
        r: Int,
        isUpper: Boolean,
        rootBound: Double,
        branchBound: Double,
        d: Double,
    ): Boolean {
        if (!d.isFinite() || d <= 0.0) return true
        val realCol = numInts + numBools + r
        val key = vBoundKey(col, branchVal, realCol, isUpper)
        if (variableBounds.contains(key)) return true
        val row = buildRealVBoundRow(refOf(col), branchVal, r, isUpper, rootBound, branchBound, d) ?: return true
        if (!admit(candidate, variableBounds, key)) return false
        addRow(candidate, col, realCol, row)
        return true
    }

    private fun admit(candidate: Int, stated: LongHashSet, key: Long): Boolean {
        if (lifted >= slice) {
            skipFrom(candidate)
            return false
        }
        if (!funded()) return false
        stated.add(key)
        lifted++
        return true
    }

    private fun addRow(candidate: Int, col: Int, other: Int, row: MatrixRow) {
        rowColumns.add(col)
        rowOthers.add(other)
        rowCandidates.add(candidate)
        rows.add(row)
    }

    private fun refOf(col: Int): Int =
        if (col >= numInts) Term.ofLit(Lit.make(col - numInts, true)) else Term.ofIntVar(col)

    // Adds the lifts to the matrix as implied factors, for a sweep of `total` candidates that began at `startVar`.
    @Suppress("ReturnCount")
    fun commit(matrix: PresolveMatrix, control: ExecutionControl, startVar: Int, total: Int): CommitOutcome {
        var changed = false
        val cols = matrix.columns
        var earliestUncommitted = -1
        for (i in clauses.indices) {
            if (matrix.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            if (control()) {
                earliestUncommitted = clauseCandidates[i]
                break
            }
            val clause = clauses[i]
            if (clause.literals.any { isFixedOrEliminated(cols, numInts + Lit.variable(it)) }) continue
            matrix.addFactor(clause, implied = true, control = control)
            changed = true
        }
        for (i in rows.indices) {
            if (matrix.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            if (control()) {
                val candidate = rowCandidates[i]
                earliestUncommitted = if (earliestUncommitted < 0) {
                    candidate
                } else {
                    earlierInSweep(earliestUncommitted, candidate, startVar, total)
                }
                break
            }
            if (isFixedOrEliminated(cols, rowColumns[i]) || isFixedOrEliminated(cols, rowOthers[i])) continue
            matrix.addRow(rows[i], implied = true, foldSingleVar = false, control = control)
            changed = true
        }
        return CommitOutcome(changed, earliestUncommitted)
    }

    private fun isFixedOrEliminated(cols: MatrixColumns, col: Int): Boolean = when {
        col < numInts -> cols.isIntFixed(col)
        col < numInts + numBools -> cols.isBoolPinned(col - numInts) || cols.isBoolEliminated(col - numInts)
        else -> cols.isRealEliminated(col - numInts - numBools)
    }
}

internal class CommitOutcome(
    val changed: Boolean,
    val earliestUncommitted: Int,
)

internal fun earlierInSweep(a: Int, b: Int, start: Int, total: Int): Int {
    if (total <= 0) return minOf(a, b)
    val offA = if (a >= total) total else (a - start + total) % total
    val offB = if (b >= total) total else (b - start + total) % total
    return if (offA <= offB) a else b
}

internal fun packOrderedPair(a: Int, b: Int): Long =
    (a.toLong() shl 32) or (b.toLong() and 0xFFFF_FFFFL)

private fun packUnorderedPair(a: Int, b: Int): Long =
    if (a <= b) packOrderedPair(a, b) else packOrderedPair(b, a)

private fun binaryLitCode(col: Int, positive: Boolean): Int =
    (col shl 1) or (if (positive) 1 else 0)

// Contrapositive-invariant key for `col = branchVal => other = otherVal`, matching 2-clause `(litP v litQ)`.
private fun binaryImplicationKey(col: Int, branchVal: Int, other: Int, otherVal: Int): Long =
    packUnorderedPair(
        binaryLitCode(col, positive = branchVal == 0),
        binaryLitCode(other, positive = otherVal == 1),
    )

private fun vBoundKey(pCol: Int, branchVal: Int, targetAllCol: Int, isUpper: Boolean): Long =
    packOrderedPair((pCol shl 1) or branchVal, (targetAllCol shl 1) or (if (isUpper) 1 else 0))

private fun binaryImplicationRow(pRef: Int, branchVal: Int, qRef: Int, otherVal: Int): MatrixRow = when {
    branchVal == 1 && otherVal == 0 -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(1L, 1L),
        hasLower = false,
        lower = 0L,
        hasUpper = true,
        upper = 1L,
    )
    branchVal == 1 && otherVal == 1 -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(1L, -1L),
        hasLower = false,
        lower = 0L,
        hasUpper = true,
        upper = 0L,
    )
    branchVal == 0 && otherVal == 0 -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(-1L, 1L),
        hasLower = false,
        lower = 0L,
        hasUpper = true,
        upper = 0L,
    )
    else -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(1L, 1L),
        hasLower = true,
        lower = 1L,
        hasUpper = false,
        upper = 0L,
    )
}

@Suppress("LongParameterList")
private fun intVBoundRow(
    pRef: Int,
    branchVal: Int,
    yIntVar: Int,
    isUpper: Boolean,
    rootBound: Long,
    branchBound: Long,
    d: Long,
): MatrixRow {
    val yRef = Term.ofIntVar(yIntVar)
    return if (isUpper) {
        if (branchVal == 1) {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, d), false, 0L, true, rootBound)
        } else {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, -d), false, 0L, true, branchBound)
        }
    } else {
        if (branchVal == 1) {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, -d), true, rootBound, false, 0L)
        } else {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, d), true, branchBound, false, 0L)
        }
    }
}

@Suppress("LongParameterList")
private fun buildRealVBoundRow(
    pRef: Int,
    branchVal: Int,
    realVar: Int,
    isUpper: Boolean,
    boundEff: Double,
    branchBound: Double,
    d: Double,
): MatrixRow.DoubleRow? {
    val yRef = Term.ofRealVar(realVar)
    return if (isUpper) {
        if (branchVal == 1) {
            val rhs = maxOf(boundEff, (branchBound + d).nextUp()).nextUp()
            if (!rhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, d), Double.NEGATIVE_INFINITY, rhs)
        } else {
            val rhs = maxOf(branchBound, (boundEff - d).nextUp()).nextUp()
            if (!rhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, -d), Double.NEGATIVE_INFINITY, rhs)
        }
    } else {
        if (branchVal == 1) {
            val lhs = minOf(boundEff, (branchBound - d).nextDown()).nextDown()
            if (!lhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, -d), lhs, Double.POSITIVE_INFINITY)
        } else {
            val lhs = minOf(branchBound, (boundEff + d).nextDown()).nextDown()
            if (!lhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, d), lhs, Double.POSITIVE_INFINITY)
        }
    }
}
