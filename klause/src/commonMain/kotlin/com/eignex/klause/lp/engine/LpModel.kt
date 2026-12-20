package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactSimplexDoubleView
import com.eignex.klause.simplex.exact.ExactSimplexModel
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.sortedNonzeroRowColumns
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.ceil
import kotlin.math.floor

internal enum class Relation { LE, GE, EQ }

// The live bounds a non-global row's validity rests on, which a certificate giving the row dual weight must cite.
// A live-big-M row holds wherever each variable respects the live bound that entered its M. Only bounds tighter than
// the declared ones are recorded. Premise k is x(vars(k)) ≤ thresholds(k) when isUpper(k), else ≥.
internal class LpRowPremises(
    val vars: IntArray,
    val isUpper: BooleanArray,
    val thresholds: LongArray,
    // Literals the row's validity needs; a learned clause leaning on the row cites their negations.
    val boolLits: IntArray = emptyIntArray(),
) {
    fun toExact(): ExactLpPremises = ExactLpPremises(
        vars.indices.map { ExactLpPremise(vars[it], isUpper[it], ExactLpNumber.of(thresholds[it])) },
        boolLits.toList(),
    )
}

// `MAXIMIZE` is negated at build time.
internal enum class Sense { MINIMIZE, MAXIMIZE }

// The Long core holds integer data; real data rides in `doubleView` and exact rational data in `exactState`.
// `LpBuilder` preserves native [lower, upper] bounds per column (an absent side is open, ±∞), negates >= rows to <=,
// and appends logical slack column n + i per row so the all-slack basis is the identity. An equality has a fixed
// slack [0, 0], and the width of a ranged row bounds its slack above. `loShift` holds per-column coordinate origins
// (0 for builder-built models; non-zero only for recentered exact models).
internal class LpModel(
    override val n: Int,
    override val m: Int,
    // Slack columns are implicit unit vectors and never stored.
    val csc: Csc,
    override val rhs: LongArray,
    // Minimization sense, length n + m.
    val cost: LongArray,
    // Meaningful only where `hasUpper` is true.
    override val upper: LongArray,
    override val hasUpper: BooleanArray,
    val loShift: LongArray,
    // The true objective is c·x' + objConstant.
    val objConstant: Long,
    val sense: Sense,
    val tag: IntArray,
    // Meaningful only where `hasLower` is true.
    override val lower: LongArray = LongArray(n + m),
    override val hasLower: BooleanArray = BooleanArray(n + m) { true },
    // True when row i holds at every integer solution of the problem, not only inside the current node's box.
    // Learned artifacts cite only bound atoms and keep rows implicit, so they are valid only when every row their dual
    // certificate leans on is global.
    val rowGlobal: BooleanArray = BooleanArray(m) { true },
    // Strict over the reals. The float simplex ignores it, a sound relaxation; the exact deciders enforce it.
    override val rowStrict: BooleanArray = BooleanArray(m),
    // Citation fallback for non-global rows; null when validity is not expressible as bound atoms, and a certificate
    // leaning on such a row is withheld. Always null where `rowGlobal` is true.
    val rowPremises: Array<LpRowPremises?> = arrayOfNulls(m),
    // Unshifted right-hand sides retained for capture compatibility.
    val flippedRhs: LongArray = rhs,
    // LP-only real columns, absent from CP search.
    val colContinuous: BooleanArray = BooleanArray(n),
    // Present when real data is; the engine then solves it instead of the Long fields.
    override val doubleView: LpDoubleView? = null,
    val exactState: LpExactState? = null,
) : ExactSimplexModel {
    override val numVars: Int get() = n + m

    // The 128-bit integer certification declines on such a model.
    val hasContinuous: Boolean get() = exactState != null || doubleView != null

    // What one exact pass over the matrix multiplies by.
    val coefficientBits: Int by lazy {
        var widest = 1
        for (j in 0 until n) {
            forEachRationalColumn(j) { _, value ->
                widest = maxOf(widest, value.num.magnitudeBitLength(), value.den.magnitudeBitLength())
            }
        }
        widest
    }

    fun costD(j: Int): Double = doubleView?.cost?.get(j) ?: cost[j].toDouble()

    fun rhsD(i: Int): Double = doubleView?.rhs?.get(i) ?: rhs[i].toDouble()

    // Meaningful only where `hasFiniteUpper` is true.
    fun upperD(j: Int): Double = doubleView?.upper?.get(j) ?: upper[j].toDouble()

    fun hasFiniteUpper(j: Int): Boolean = doubleView?.hasUpper?.get(j) ?: hasUpper[j]

    fun hasFiniteLower(j: Int): Boolean = doubleView?.hasLower?.get(j) ?: hasLower[j]

    // Meaningful only where `hasFiniteLower` is true.
    fun lowerD(j: Int): Double = doubleView?.lower?.get(j) ?: lower[j].toDouble()

    fun fixed(j: Int): Boolean = exactState?.model?.column(j)?.bounds?.fixed
        ?: (hasFiniteLower(j) && hasFiniteUpper(j) && (doubleView?.isFixed(j) ?: (lower[j] == upper[j])))

    fun objectiveD(value: Double): Double = exactState?.model?.objective?.let {
        val scale = it.scale.approximation
        val constant = it.externalConstant.approximation
        value / scale + constant
    } ?: value

    override fun loShiftD(j: Int): Double = doubleView?.loShift?.get(j) ?: loShift[j].toDouble()

    val objConstantD: Double get() = doubleView?.objConstant ?: objConstant.toDouble()

    // From `doubleView` when present, else the Long CSC widened.
    inline fun forEachInColumnD(j: Int, action: (row: Int, value: Double) -> Unit) {
        val dv = doubleView
        if (dv != null) {
            for (k in dv.colPtr[j] until dv.colPtr[j + 1]) action(dv.rowIdx[k], dv.colVal[k])
        } else {
            for (k in csc.colPtr[j] until csc.colPtr[j + 1]) action(csc.rowIdx[k], csc.colVal[k].toDouble())
        }
    }

    // Same structure with fresh structural bounds in source coordinates; updates only the bound vectors in O(n),
    // leaving `rhs`, `objConstant` and `loShift` intact. Capture replay uses this copy to import source authority.
    fun rebind(lo: LongArray, hi: LongArray): LpModel {
        require(exactState == null) { "exact state bounds require the bound trail" }
        require(lo.size == n && hi.size == n) { "rebind expects $n bounds, got ${lo.size}/${hi.size}" }
        val newLower = lower.copyOf()
        val newHasLower = hasLower.copyOf()
        val newUpper = upper.copyOf()
        val newHasUpper = hasUpper.copyOf()
        for (j in 0 until n) {
            require(lo[j] <= hi[j]) { "empty domain [${lo[j]}, ${hi[j]}] for column $j" }
            newLower[j] = subExact(lo[j], loShift[j])
            newHasLower[j] = true
            newUpper[j] = subExact(hi[j], loShift[j])
            newHasUpper[j] = true
        }
        val dv = doubleView?.let { view ->
            val dLower = view.lower.copyOf()
            val dHasLower = view.hasLower.copyOf()
            val dUpper = view.upper.copyOf()
            val dHasUpper = view.hasUpper.copyOf()
            val roundedLowers = IntArrayList()
            val roundedUppers = IntArrayList()
            for (j in 0 until n) {
                require(BigFraction.ofDouble(view.loShift[j]) == BigFraction.ofLong(loShift[j])) {
                    "real rebind requires unchanged exact origins"
                }
                dLower[j] = newLower[j].toDouble()
                dHasLower[j] = true
                if (newLower[j].roundsInBinary64()) roundedLowers.add(j)
                dUpper[j] = newUpper[j].toDouble()
                dHasUpper[j] = true
                if (newUpper[j].roundsInBinary64()) roundedUppers.add(j)
            }
            LpDoubleView(
                view.colPtr, view.rowIdx, view.colVal, view.rhs, view.cost, dUpper,
                dHasUpper, view.objConstant, view.loShift, view.inexactCoefficients,
                lazy {
                    view.shifts.value.withStructuralBounds(
                        n,
                        roundedLowers.toIntArray(),
                        List(roundedLowers.size) { BigFraction.ofLong(newLower[roundedLowers[it]]) },
                        roundedUppers.toIntArray(),
                        List(roundedUppers.size) { BigFraction.ofLong(newUpper[roundedUppers[it]]) },
                    )
                },
                view.rowMajor,
                dLower,
                dHasLower,
            )
        }
        return LpModel(
            n = n, m = m, csc = csc, rhs = rhs, cost = cost,
            upper = newUpper, hasUpper = newHasUpper, loShift = loShift,
            objConstant = objConstant, sense = sense, tag = tag,
            lower = newLower, hasLower = newHasLower,
            rowGlobal = rowGlobal, rowStrict = rowStrict, rowPremises = rowPremises, flippedRhs = flippedRhs,
            colContinuous = colContinuous, doubleView = dv,
        )
    }

    // Replaces every structural and logical cost with a single column objective. Objective arrays are copied so
    // retained models and their proof snapshots keep the objective they were built with.
    fun withSingleColumnObjective(col: Int, unitCost: Long): LpModel {
        require(exactState == null) { "exact state objectives require the bound trail" }
        val cost = LongArray(numVars)
        cost[col] = unitCost
        val constant = mulExact(unitCost, loShift[col])
        val dv = doubleView?.copyObjective(unitCost.roundsInBinary64())
        if (dv != null) {
            dv.cost.fill(0.0)
            dv.cost[col] = unitCost.toDouble()
            dv.objConstant = dv.cost[col] * dv.loShift[col]
        }
        return LpModel(
            n = n, m = m, csc = csc, rhs = rhs, cost = cost,
            upper = upper, hasUpper = hasUpper, loShift = loShift,
            objConstant = constant, sense = sense, tag = tag,
            lower = lower, hasLower = hasLower,
            rowGlobal = rowGlobal, rowStrict = rowStrict, rowPremises = rowPremises, flippedRhs = flippedRhs,
            colContinuous = colContinuous,
            doubleView = dv,
        )
    }

    // Tests whether a direction aᵢᵀx is bounded. Replaces every structural and logical cost without modifying
    // retained models.
    fun withRowObjective(cols: IntArray, coeffs: LongArray): LpModel {
        require(exactState == null) { "exact state objectives require the bound trail" }
        require(cols.size == coeffs.size && cols.all { it in 0 until n })
        val cost = LongArray(numVars)
        var constant = 0L
        for (k in cols.indices) {
            cost[cols[k]] = coeffs[k]
            constant = addExact(constant, mulExact(coeffs[k], loShift[cols[k]]))
        }
        val dv = doubleView?.copyObjective(coeffs.any { it.roundsInBinary64() })
        if (dv != null) {
            dv.cost.fill(0.0)
            var dc = 0.0
            for (k in cols.indices) {
                dv.cost[cols[k]] = coeffs[k].toDouble()
                dc += dv.cost[cols[k]] * dv.loShift[cols[k]]
            }
            dv.objConstant = dc
        }
        return LpModel(
            n = n, m = m, csc = csc, rhs = rhs, cost = cost,
            upper = upper, hasUpper = hasUpper, loShift = loShift,
            objConstant = constant, sense = sense, tag = tag,
            lower = lower, hasLower = hasLower,
            rowGlobal = rowGlobal, rowStrict = rowStrict, rowPremises = rowPremises, flippedRhs = flippedRhs,
            colContinuous = colContinuous,
            doubleView = dv,
        )
    }

    fun slackCol(i: Int): Int = n + i

    // Rows ascending; `j` must be structural, since slack columns are implicit.
    inline fun forEachInColumn(j: Int, action: (row: Int, value: Long) -> Unit) {
        for (k in csc.colPtr[j] until csc.colPtr[j + 1]) action(csc.rowIdx[k], csc.colVal[k])
    }

    override fun forEachExactColumn(j: Int, action: (row: Int, value: Long) -> Unit) {
        for (k in csc.colPtr[j] until csc.colPtr[j + 1]) action(csc.rowIdx[k], csc.colVal[k])
    }
}

// Row indices ascend within a column; slack columns are implicit.
internal class Csc(
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colVal: LongArray,
    val rowMajor: LpWordRows? = null,
)

// Built when any real column or row is present, after the same normalizations as the Long core.
internal class LpDoubleView(
    override val colPtr: IntArray,
    override val rowIdx: IntArray,
    override val colVal: DoubleArray,
    override val rhs: DoubleArray,
    val cost: DoubleArray,
    override val upper: DoubleArray,
    override val hasUpper: BooleanArray,
    // Mutable because `LpModel.withSingleColumnObjective` replaces it along with a copied `cost`.
    var objConstant: Double,
    val loShift: DoubleArray,
    // `colVal`, `cost` or `loShift` rounded on conversion or when summing repeated entries. The engines and exact
    // readers share these arrays, so no exact certificate may be taken over such a view.
    val inexactCoefficients: Boolean = false,
    // The float engines solve the rounded arrays; every exact reader goes through `exactRhs`, `exactLower` and
    // `exactUpper`.
    val shifts: Lazy<LpExactShifts> = lazyOf(LpExactShifts.NONE),
    val rowMajor: LpDoubleRows? = null,
    override val lower: DoubleArray = DoubleArray(upper.size),
    override val hasLower: BooleanArray = BooleanArray(upper.size) { true },
) : ExactSimplexDoubleView {
    fun exactRhs(i: Int): BigFraction = shifts.value.rhs(i) ?: exactDouble(rhs[i])

    fun exactLower(j: Int): BigFraction = shifts.value.lower(j) ?: exactDouble(lower[j])

    fun exactUpper(j: Int): BigFraction = shifts.value.upper(j) ?: exactDouble(upper[j])

    // Builds no fraction when neither endpoint rounded.
    fun isFixed(j: Int): Boolean {
        if (!hasLower[j] || !hasUpper[j] || lower[j] != upper[j]) return false
        val s = shifts.value
        val exactLo = s.lower(j)
        val exactHi = s.upper(j)
        if (exactLo == null && exactHi == null) return true
        return (exactLo ?: exactDouble(lower[j])) == (exactHi ?: exactDouble(upper[j]))
    }

    // Rounded down when `outward`, else up; null past Long.
    fun integerLower(j: Int, outward: Boolean): Long? {
        shifts.value.lower(j)?.let { exact ->
            return if (outward) exact.floorLongSafe() else exact.ceilLong()
        }
        val rounded = if (outward) floor(lower[j]) else ceil(lower[j])
        val inLong = rounded >= Long.MIN_VALUE.toDouble() && rounded < Long.MAX_VALUE.toDouble()
        return if (inLong) rounded.toLong() else null
    }

    // Rounded up when `outward`, else down; null past Long.
    fun integerUpper(j: Int, outward: Boolean): Long? {
        shifts.value.upper(j)?.let { exact ->
            return if (outward) exact.ceilLong() else exact.floorLongSafe()
        }
        val rounded = if (outward) ceil(upper[j]) else floor(upper[j])
        val inLong = rounded >= Long.MIN_VALUE.toDouble() && rounded < Long.MAX_VALUE.toDouble()
        return if (inLong) rounded.toLong() else null
    }

    // `objConstant` is its binary64 rounding.
    fun exactObjConstant(): BigFraction {
        val arithmetic = ExactDoubleArithmetic()
        var sum = 0.0
        for (j in loShift.indices) sum = arithmetic.sum(sum, arithmetic.product(cost[j], loShift[j]))
        if (!arithmetic.rounded) return exactDouble(sum)
        var exact = BigFraction.ZERO
        for (j in loShift.indices) {
            if (cost[j] != 0.0 && loShift[j] != 0.0) exact += exactDouble(cost[j]) * exactDouble(loShift[j])
        }
        return exact
    }
}

private val MIN_LONG_FRACTION: BigFraction = BigFraction.ofLong(Long.MIN_VALUE)

private fun BigFraction.floorLongSafe(): Long? {
    if (this == MIN_LONG_FRACTION) return Long.MIN_VALUE
    val negCeil = negated().ceilLong() ?: return null
    return if (negCeil == Long.MIN_VALUE) null else -negCeil
}

// Exact values wherever binary64 rounded a right-hand side or bound; unlisted entries are exact as stored.
internal class LpExactShifts(
    val rows: IntArray,
    val rhs: List<BigFraction>,
    val columns: IntArray,
    val upper: List<BigFraction>,
    val lowerColumns: IntArray = emptyIntArray(),
    val lower: List<BigFraction> = emptyList(),
) {
    init {
        require(rows.size == rhs.size && columns.size == upper.size && lowerColumns.size == lower.size) {
            "exact shift lists differ in size"
        }
        require((1 until rows.size).all { rows[it - 1] < rows[it] }) { "exact shift rows must ascend" }
        require((1 until columns.size).all { columns[it - 1] < columns[it] }) { "exact shift columns must ascend" }
        require((1 until lowerColumns.size).all { lowerColumns[it - 1] < lowerColumns[it] }) {
            "exact shift lower columns must ascend"
        }
    }

    // Null when the stored value is exact.
    fun rhs(i: Int): BigFraction? = rows.binarySearchInt(i).let { if (it >= 0) rhs[it] else null }

    fun lower(j: Int): BigFraction? = lowerColumns.binarySearchInt(j).let { if (it >= 0) lower[it] else null }

    fun upper(j: Int): BigFraction? = columns.binarySearchInt(j).let { if (it >= 0) upper[it] else null }

    // Renumbered by position.
    fun restrict(takenRows: IntArray, takenColumns: IntArray, sourceStructuralColumns: Int): LpExactShifts {
        if (this === NONE) return NONE
        val subRows = IntArrayList()
        val subRhs = ArrayList<BigFraction>()
        for (r in takenRows.indices) {
            rhs(takenRows[r])?.let {
                subRows.add(r)
                subRhs.add(it)
            }
        }
        val subLowerCols = IntArrayList()
        val subLower = ArrayList<BigFraction>()
        val subColumns = IntArrayList()
        val subUpper = ArrayList<BigFraction>()
        for (c in takenColumns.indices) {
            lower(takenColumns[c])?.let {
                subLowerCols.add(c)
                subLower.add(it)
            }
            upper(takenColumns[c])?.let {
                subColumns.add(c)
                subUpper.add(it)
            }
        }
        for (r in takenRows.indices) {
            lower(sourceStructuralColumns + takenRows[r])?.let {
                subLowerCols.add(takenColumns.size + r)
                subLower.add(it)
            }
            upper(sourceStructuralColumns + takenRows[r])?.let {
                subColumns.add(takenColumns.size + r)
                subUpper.add(it)
            }
        }
        return LpExactShifts(
            subRows.toIntArray(),
            subRhs,
            subColumns.toIntArray(),
            subUpper,
            subLowerCols.toIntArray(),
            subLower,
        )
    }

    fun withStructuralBounds(
        structuralColumns: Int,
        newLowerCols: IntArray,
        newLowerVals: List<BigFraction>,
        newUpperCols: IntArray,
        newUpperVals: List<BigFraction>,
    ): LpExactShifts {
        val firstLogicalLo = lowerColumns.indexOfFirst { it >= structuralColumns }
            .let { if (it < 0) lowerColumns.size else it }
        val firstLogicalHi = columns.indexOfFirst { it >= structuralColumns }
            .let { if (it < 0) columns.size else it }
        val mergedLoCols = newLowerCols + lowerColumns.copyOfRange(firstLogicalLo, lowerColumns.size)
        val mergedLoVals = newLowerVals + lower.subList(firstLogicalLo, lower.size)
        val mergedHiCols = newUpperCols + columns.copyOfRange(firstLogicalHi, columns.size)
        val mergedHiVals = newUpperVals + upper.subList(firstLogicalHi, upper.size)
        return LpExactShifts(rows, rhs, mergedHiCols, mergedHiVals, mergedLoCols, mergedLoVals)
    }

    companion object {
        val NONE: LpExactShifts = LpExactShifts(emptyIntArray(), emptyList(), emptyIntArray(), emptyList())
    }
}

// Owns the normalizations described on `LpModel`. Columns keep their native [lower, upper] bounds directly
// without shifting lower bounds into row right-hand sides; absent sides are genuinely open (±∞).
internal class LpBuilder {
    private val lo = LongArrayList()
    private val hi = LongArrayList()
    private val cost = LongArrayList()
    private val tags = IntArrayList()

    // Genuinely open below (−∞) or open above (+∞).
    private val openBelowCols = IntHashSet()
    private val openAboveCols = IntHashSet()

    // Empty for the pure-integer core, which never materializes a double view.
    private val continuousCols = IntHashSet()
    private val contLo = MutableIntDoubleMap()
    private val contHi = MutableIntDoubleMap()
    private val contCost = MutableIntDoubleMap()
    private var anyRealRow = false

    private sealed class RawRow(
        val rel: Relation,
        val global: Boolean,
        val premises: LpRowPremises?,
    ) {
        abstract val size: Int
        abstract val rhs: Long
        open val rhsD: Double? get() = null
        open val strict: Boolean get() = false
        open val lower: Long? get() = null
        open val lowerD: Double? get() = null
        open val inexactCoefficients: Boolean get() = false

        abstract fun columnAt(index: Int): Int
        abstract fun wordAt(index: Int): Long
        open fun doubleAt(index: Int): Double = wordAt(index).toDouble()
    }

    private class IntegerRow(
        private val terms: SparseLongRow,
        rel: Relation,
        override val rhs: Long,
        override val lower: Long?,
        global: Boolean,
        premises: LpRowPremises?,
    ) : RawRow(rel, global, premises) {
        override val size: Int get() = terms.size

        override fun columnAt(index: Int): Int = terms.columnAt(index)
        override fun wordAt(index: Int): Long = terms.coefficientAt(index)
    }

    // Owns its sorted nonzero coefficients; `inexactCoefficients` records binary64 rounding while merging duplicates.
    private class RealRow(
        private val cols: IntArray,
        private val doubles: DoubleArray,
        rel: Relation,
        override val rhsD: Double,
        override val lowerD: Double?,
        override val strict: Boolean,
        override val inexactCoefficients: Boolean,
        global: Boolean,
        premises: LpRowPremises?,
    ) : RawRow(rel, global, premises) {
        override val size: Int get() = cols.size
        override val rhs: Long get() = 0L

        override fun columnAt(index: Int): Int = cols[index]
        override fun wordAt(index: Int): Long = 0L
        override fun doubleAt(index: Int): Double = doubles[index]
    }

    private class CanonicalRealTerms(
        val cols: IntArray,
        val vals: DoubleArray,
        val inexactCoefficients: Boolean,
    )

    private fun canonicalizeRealTerms(cols: IntArray, vals: DoubleArray): CanonicalRealTerms {
        if (cols.isEmpty()) return CanonicalRealTerms(emptyIntArray(), emptyDoubleArray(), false)
        var ordered = true
        var nonzeroCount = 0
        for (index in cols.indices) {
            if (vals[index] != 0.0) nonzeroCount++
            if (index > 0 && cols[index - 1] >= cols[index]) ordered = false
        }
        if (ordered) {
            if (nonzeroCount == cols.size) return CanonicalRealTerms(cols.copyOf(), vals.copyOf(), false)
            if (nonzeroCount == 0) return CanonicalRealTerms(emptyIntArray(), emptyDoubleArray(), false)
            val outCols = IntArray(nonzeroCount)
            val outVals = DoubleArray(nonzeroCount)
            var write = 0
            for (index in cols.indices) {
                val value = vals[index]
                if (value != 0.0) {
                    outCols[write] = cols[index]
                    outVals[write] = value
                    write++
                }
            }
            return CanonicalRealTerms(outCols, outVals, false)
        }

        val order = argsortByIntKey(cols.size) { cols[it] }
        val arithmetic = ExactDoubleArithmetic()
        val outCols = IntArray(cols.size)
        val outVals = DoubleArray(cols.size)
        var outSize = 0
        var start = 0
        while (start < order.size) {
            val column = cols[order[start]]
            var sum = vals[order[start]]
            var end = start + 1
            while (end < order.size && cols[order[end]] == column) {
                sum = arithmetic.sum(sum, vals[order[end]])
                end++
            }
            if (sum != 0.0) {
                outCols[outSize] = column
                outVals[outSize] = sum
                outSize++
            }
            start = end
        }
        if (outSize == 0) return CanonicalRealTerms(emptyIntArray(), emptyDoubleArray(), arithmetic.rounded)
        return CanonicalRealTerms(
            if (outSize == outCols.size) outCols else outCols.copyOf(outSize),
            if (outSize == outVals.size) outVals else outVals.copyOf(outSize),
            arithmetic.rounded,
        )
    }

    private val rows = ArrayList<RawRow>()
    private var rowEntries = 0L

    val constructionSize: Long get() = varCount.toLong() + rowCount + rowEntries

    val varCount: Int get() = lo.size

    val rowCount: Int get() = rows.size

    fun sourceBounds(column: Int): ExactLpBounds {
        require(column in 0 until varCount)
        fun number(upper: Boolean): ExactLpNumber = if (column in continuousCols) {
            ExactLpNumber.ofIeee(if (upper) contHi.getOrDefault(column, 0.0) else contLo.getOrDefault(column, 0.0))
        } else {
            ExactLpNumber.of(if (upper) hi[column] else lo[column])
        }
        return ExactLpBounds(
            if (column in openBelowCols) null else ExactLpSide(number(false)),
            if (column in openAboveCols) null else ExactLpSide(number(true)),
        )
    }

    // `tag` is an opaque caller identifier carried through to `LpModel.tag`.
    fun addVar(lower: Long, upper: Long, cost: Long = 0L, tag: Int = -1): Int {
        require(lower <= upper) { "empty domain [$lower, $upper]" }
        lo.add(lower)
        hi.add(upper)
        this.cost.add(cost)
        tags.add(tag)
        return lo.size - 1
    }

    // A null side is genuinely open (±∞).
    fun addFreeVar(lower: Long?, upper: Long?, cost: Long = 0L, tag: Int = -1): Int {
        if (lower != null && upper != null) require(lower <= upper) { "empty domain [$lower, $upper]" }
        val j = lo.size
        lo.add(lower ?: 0L)
        hi.add(upper ?: 0L)
        this.cost.add(cost)
        tags.add(tag)
        if (lower == null) openBelowCols.add(j)
        if (upper == null) openAboveCols.add(j)
        return j
    }

    fun addOpenAboveVar(lower: Long, cost: Long = 0L, tag: Int = -1): Int = addFreeVar(lower, null, cost, tag)

    // Absent from CP search; a null or infinite side is genuinely open (±∞). The Long slot stays a placeholder zero
    // and the model is solved through the double view.
    fun addRealVar(lower: Double?, upper: Double?, cost: Double = 0.0, tag: Int = -1): Int {
        require(lower == null || (!lower.isNaN() && lower != Double.POSITIVE_INFINITY)) { "invalid lower bound $lower" }
        require(upper == null || (!upper.isNaN() && upper != Double.NEGATIVE_INFINITY)) { "invalid upper bound $upper" }
        val finiteLo = lower?.takeIf { it.isFinite() }
        val finiteHi = upper?.takeIf { it.isFinite() }
        if (finiteLo != null &&
            finiteHi != null) require(finiteLo <= finiteHi) { "empty domain [$finiteLo, $finiteHi]" }
        val j = lo.size
        lo.add(0L)
        hi.add(0L)
        this.cost.add(0L)
        tags.add(tag)
        continuousCols.add(j)
        contCost.put(j, cost)
        if (finiteLo != null) contLo.put(j, finiteLo) else openBelowCols.add(j)
        if (finiteHi != null) contHi.put(j, finiteHi) else openAboveCols.add(j)
        return j
    }

    fun addOpenAboveRealVar(lower: Double, cost: Double): Int = addRealVar(lower, null, cost)

    // Forces the model onto the double view.
    fun addRealRow(
        cols: IntArray,
        vals: DoubleArray,
        rel: Relation,
        rhs: Double,
        strict: Boolean = false,
        premiseLits: IntArray = emptyIntArray(),
        validity: LpRowPremises? = null,
        lower: Double? = null,
    ) {
        require(cols.size == vals.size) { "cols/vals length mismatch: ${cols.size} vs ${vals.size}" }
        val canonical = canonicalizeRealTerms(cols, vals)
        appendRealRow(canonical, rel, rhs, strict, premiseLits, validity, lower, cols.size)
    }

    private fun appendRealRow(
        terms: CanonicalRealTerms,
        rel: Relation,
        rhs: Double,
        strict: Boolean,
        premiseLits: IntArray,
        validity: LpRowPremises?,
        lower: Double?,
        inputSize: Int,
    ) {
        anyRealRow = true
        rows.add(
            RealRow(
                terms.cols,
                terms.vals,
                rel,
                rhsD = rhs,
                lowerD = lower,
                strict = strict,
                inexactCoefficients = terms.inexactCoefficients,
                global = premiseLits.isEmpty() && validity == null,
                premises = if (validity != null) {
                    LpRowPremises(validity.vars, validity.isUpper, validity.thresholds, validity.boolLits + premiseLits)
                } else if (premiseLits.isEmpty()) {
                    null
                } else {
                    LpRowPremises(emptyIntArray(), BooleanArray(0), emptyLongArray(), premiseLits.copyOf())
                },
            ),
        )
        rowEntries += inputSize
    }

    // The logical slack must carry both endpoints without rounding the lower side.
    fun addRealRange(
        cols: IntArray,
        vals: DoubleArray,
        lower: Double,
        upper: Double,
        validity: LpRowPremises? = null,
        preserveFloatSides: Boolean = true,
    ) {
        require(cols.size == vals.size) { "cols/vals length mismatch: ${cols.size} vs ${vals.size}" }
        val canonical = canonicalizeRealTerms(cols, vals)
        if (lower <= upper && (upper - lower).isFinite() && (!preserveFloatSides || keepsFloatRange(lower, upper))) {
            appendRealRow(canonical, Relation.LE, upper, strict = false, emptyIntArray(), validity, lower, cols.size)
        } else {
            appendRealRow(canonical, Relation.GE, lower, strict = false, emptyIntArray(), validity, null, cols.size)
            appendRealRow(canonical, Relation.LE, upper, strict = false, emptyIntArray(), validity, null, cols.size)
        }
    }

    // An interval wider than the compact representation leaves the builder untouched.
    fun addRange(
        cols: IntArray,
        vals: LongArray,
        lower: Long,
        upper: Long,
        premises: LpRowPremises? = null,
    ): Boolean {
        require(cols.size == vals.size) { "row columns and coefficients must align" }
        if (lower > upper || subExactOrNull(upper, lower) == null || lower.roundsInBinary64() ||
            upper.roundsInBinary64()
        ) return false
        val terms = SparseLongRow.snapshot(cols, vals)
        if ((0 until terms.size).any { terms.coefficientAt(it).roundsInBinary64() } ||
            !keepsFloatRange(lower.toDouble(), upper.toDouble())
        ) return false
        appendIntegerRow(terms, Relation.LE, upper, premises == null, premises, cols.size, lower)
        return true
    }

    private fun keepsFloatRange(lower: Double, upper: Double): Boolean {
        val arithmetic = ExactDoubleArithmetic()
        val width = arithmetic.sum(upper, -lower)
        if (arithmetic.rounded) return false
        val checkedLower = arithmetic.sum(upper, -width)
        return !arithmetic.rounded && checkedLower == lower
    }

    // Repeated columns are summed; the arrays are copied. Pass `global` false for rows built from branch-tightened
    // information, with `premises` naming the live bounds that justify them when expressible.
    fun addRow(
        cols: IntArray,
        vals: LongArray,
        rel: Relation,
        rhs: Long,
        global: Boolean = true,
        premises: LpRowPremises? = null,
    ) {
        require(cols.size == vals.size) { "cols/vals length mismatch: ${cols.size} vs ${vals.size}" }
        appendIntegerRow(SparseLongRow.snapshot(cols, vals), rel, rhs, global, premises, cols.size)
    }

    fun addRow(cut: Cut) {
        appendIntegerRow(cut.terms, cut.rel, cut.rhs, cut.global, premises = null, inputSize = cut.terms.size)
    }

    fun addRow(coeffs: Map<Int, Long>, rel: Relation, rhs: Long) {
        val cols = sortedNonzeroRowColumns(coeffs) { it == 0L }
        val vals = LongArray(cols.size) { coeffs.getValue(cols[it]) }
        appendIntegerRow(SparseLongRow.takeSorted(cols, vals), rel, rhs, global = true, premises = null, coeffs.size)
    }

    private fun appendIntegerRow(
        terms: SparseLongRow,
        rel: Relation,
        rhs: Long,
        global: Boolean,
        premises: LpRowPremises?,
        inputSize: Int,
        lower: Long? = null,
    ) {
        rows.add(IntegerRow(terms, rel, rhs, lower, global, premises))
        rowEntries += inputSize
    }

    // Maximization negates the objective; the reported objective re-applies the sign.
    fun build(sense: Sense): LpModel {
        val n = lo.size
        val m = rows.size
        val rhs = LongArray(m)
        val loShift = LongArray(n)
        val hasDoubleView = !continuousCols.isEmpty() || anyRealRow
        var doubleOnlyRows: BooleanArray? = null

        for ((i, row) in rows.withIndex()) {
            if (row.rhsD != null) continue
            val flip = row.rel == Relation.GE
            if (hasDoubleView && flip &&
                (row.rhs == Long.MIN_VALUE || (0 until row.size).any { row.wordAt(it) == Long.MIN_VALUE })
            ) {
                // Leave the compact slots empty when the floating view owns the oriented row.
                val excluded = doubleOnlyRows ?: BooleanArray(m).also { doubleOnlyRows = it }
                excluded[i] = true
                continue
            }
            rhs[i] = if (flip) subExact(0L, row.rhs) else row.rhs
        }

        val csc = compactRows(doubleOnlyRows).columns(n)

        val numVars = n + m
        val cost = LongArray(numVars)
        val lower = LongArray(numVars)
        val hasLower = BooleanArray(numVars)
        val upper = LongArray(numVars)
        val hasUpper = BooleanArray(numVars)
        val signedSense = if (sense == Sense.MAXIMIZE) -1L else 1L
        for (j in 0 until n) {
            cost[j] = mulExact(signedSense, this.cost[j])
            hasLower[j] = j !in openBelowCols
            lower[j] = if (hasLower[j]) lo[j] else 0L
            hasUpper[j] = j !in openAboveCols
            upper[j] = if (hasUpper[j]) hi[j] else 0L
        }
        for (i in 0 until m) {
            val sc = n + i
            cost[sc] = 0L
            hasLower[sc] = true
            lower[sc] = 0L
            val row = rows[i]
            upper[sc] = row.lower?.let { subExact(row.rhs, it) } ?: 0L
            hasUpper[sc] = row.rel == Relation.EQ || row.lower != null
        }

        val doubleView = if (hasDoubleView) buildDoubleView(n, m, signedSense) else null

        return LpModel(
            n = n, m = m, csc = csc,
            rhs = rhs, cost = cost,
            upper = upper, hasUpper = hasUpper, loShift = loShift,
            objConstant = 0L, sense = sense, tag = IntArray(n) { tags[it] },
            lower = lower, hasLower = hasLower,
            rowGlobal = BooleanArray(m) { rows[it].global },
            rowStrict = BooleanArray(m) { rows[it].strict },
            rowPremises = Array(m) { rows[it].premises },
            flippedRhs = rhs,
            colContinuous = BooleanArray(n) { it in continuousCols },
            doubleView = doubleView,
        )
    }

    // Integer columns and rows contribute their Long values widened to double.
    private fun buildDoubleView(n: Int, m: Int, signedSense: Long): LpDoubleView {
        val loD = DoubleArray(n)
        var roundedSource = rows.any { it.inexactCoefficients }
        val rhsD = DoubleArray(m)
        val roundedRows = IntArrayList()
        for ((i, row) in rows.withIndex()) {
            val flip = row.rel == Relation.GE
            val rawRhs = row.rhsD ?: row.rhs.toDouble()
            rhsD[i] = if (flip) -rawRhs else rawRhs
            if (row.rhsD == null) {
                for (k in 0 until row.size) {
                    if (row.wordAt(k).roundsInBinary64()) roundedSource = true
                }
                if (row.rhs.roundsInBinary64()) roundedRows.add(i)
            }
        }
        val rowMajor = doubleRows()
        val columns = rowMajor.columns(n)
        val numVars = n + m
        val costD = DoubleArray(numVars)
        val lowerD = DoubleArray(numVars)
        val hasLowerD = BooleanArray(numVars)
        val upperD = DoubleArray(numVars)
        val hasUpperD = BooleanArray(numVars)
        val signed = signedSense.toDouble()
        val roundedLowerCols = IntArrayList()
        val roundedUpperCols = IntArrayList()
        val arithmetic = ExactDoubleArithmetic()
        for (j in 0 until n) {
            costD[j] = signed * contCost.getOrDefault(j, this.cost[j].toDouble())
            if (j !in continuousCols && this.cost[j].roundsInBinary64()) roundedSource = true
            hasLowerD[j] = j !in openBelowCols
            if (hasLowerD[j]) {
                lowerD[j] = contLo.getOrDefault(j, lo[j].toDouble())
                if (j !in continuousCols && lo[j].roundsInBinary64()) roundedLowerCols.add(j)
            }
            hasUpperD[j] = j !in openAboveCols
            if (hasUpperD[j]) {
                upperD[j] = contHi.getOrDefault(j, hi[j].toDouble())
                if (j !in continuousCols && hi[j].roundsInBinary64()) roundedUpperCols.add(j)
            }
        }
        for ((i, row) in rows.withIndex()) {
            val slack = n + i
            hasLowerD[slack] = true
            lowerD[slack] = 0.0
            hasUpperD[slack] = row.rel == Relation.EQ || row.lower != null || row.lowerD != null
            val rowLowerD = row.lowerD
            if (rowLowerD != null) {
                arithmetic.reset()
                upperD[slack] = arithmetic.sum(checkNotNull(row.rhsD), -rowLowerD)
                if (arithmetic.rounded) roundedUpperCols.add(slack)
            }
            row.lower?.let { rowLower ->
                val width = subExact(row.rhs, rowLower)
                upperD[slack] = width.toDouble()
                if (width.roundsInBinary64()) roundedUpperCols.add(slack)
            }
        }
        return LpDoubleView(
            columns.offsets, columns.rows, columns.values, rhsD, costD, upperD, hasUpperD, 0.0, loD,
            roundedSource,
            exactShifts(roundedRows.toIntArray(), roundedLowerCols.toIntArray(), roundedUpperCols.toIntArray()),
            rowMajor,
            lowerD,
            hasLowerD,
        )
    }

    private fun doubleRows(): LpDoubleRows {
        val entries = LpRowBuffer(rows.size)
        for ((i, row) in rows.withIndex()) {
            val flip = row.rel == Relation.GE
            for (k in 0 until row.size) {
                val value = row.doubleAt(k)
                entries.add(i, row.columnAt(k), (if (flip) -value else value).toRawBits())
            }
        }
        return entries.finishDoubles()
    }

    // Recomputed from the raw inputs when an exact reader first asks.
    private fun exactShifts(
        roundedRows: IntArray,
        roundedLowerCols: IntArray,
        roundedUpperCols: IntArray,
    ): Lazy<LpExactShifts> {
        if (roundedRows.isEmpty() && roundedLowerCols.isEmpty() && roundedUpperCols.isEmpty()) {
            return lazyOf(LpExactShifts.NONE)
        }
        val sources = Array(roundedRows.size) { rows[roundedRows[it]] }
        val exactLowers = List(roundedLowerCols.size) { BigFraction.ofLong(lo[roundedLowerCols[it]]) }
        val n = lo.size
        val exactUppers = List(roundedUpperCols.size) {
            val j = roundedUpperCols[it]
            if (j >= n) exactSlackWidth(rows[j - n]) else BigFraction.ofLong(hi[j])
        }
        return lazy {
            val rhs = sources.map { row ->
                val rawRhs = row.rhsD?.let(::exactDouble) ?: BigFraction.ofLong(row.rhs)
                if (row.rel == Relation.GE) rawRhs.negated() else rawRhs
            }
            LpExactShifts(roundedRows, rhs, roundedUpperCols, exactUppers, roundedLowerCols, exactLowers)
        }
    }

    private fun exactSlackWidth(row: RawRow): BigFraction =
        row.lowerD?.let { exactDouble(checkNotNull(row.rhsD)) - exactDouble(it) }
            ?: BigFraction.ofLong(subExact(row.rhs, checkNotNull(row.lower)))

    private fun compactRows(doubleOnlyRows: BooleanArray?): LpWordRows {
        val entries = LpRowBuffer(rows.size)
        for ((i, row) in rows.withIndex()) {
            if (row.rhsD != null || doubleOnlyRows?.get(i) == true) continue
            val flip = row.rel == Relation.GE
            for (k in 0 until row.size) {
                val value = row.wordAt(k)
                entries.add(i, row.columnAt(k), if (flip) subExact(0L, value) else value)
            }
        }
        return entries.finishWords()
    }
}

private fun LpDoubleView.copyObjective(roundedCost: Boolean): LpDoubleView = LpDoubleView(
    colPtr, rowIdx, colVal, rhs, cost.copyOf(), upper, hasUpper, objConstant, loShift,
    inexactCoefficients || roundedCost, shifts, rowMajor, lower, hasLower,
)

private const val TWO_POW_63: Double = 9.223372036854775808E18

// The saturating Double.toLong would hide 2^63 − 1 rounding up.
private fun Long.roundsInBinary64(): Boolean {
    val d = toDouble()
    return d >= TWO_POW_63 || d.toLong() != this
}
