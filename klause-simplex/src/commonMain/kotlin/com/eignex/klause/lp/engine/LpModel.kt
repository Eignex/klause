package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.isExactDouble
import com.eignex.klause.util.numeric.toLongOrNull
import com.eignex.klause.util.rows.SparseLongRow
import com.eignex.klause.util.rows.columnOrder
import com.eignex.klause.util.rows.mergeColumns
import com.eignex.klause.util.rows.sortedNonzeroRowColumns
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.ceil
import kotlin.math.floor

@InternalKlauseApi
enum class Relation { LE, GE, EQ }

// The live bounds a non-global row's validity rests on, which a certificate giving the row dual weight must cite.
// A live-big-M row holds wherever each variable respects the live bound that entered its M. Only bounds tighter than
// the declared ones are recorded. Premise k is x(vars(k)) ≤ thresholds(k) when isUpper(k), else ≥.
@InternalKlauseApi
class LpRowPremises(
    val vars: IntArray,
    val isUpper: BooleanArray,
    val thresholds: LongArray,
    // Literals the row's validity needs; a learned clause leaning on the row cites their negations.
    val boolLits: IntArray = emptyIntArray(),
) {
    fun snapshot(): LpRowPremises =
        LpRowPremises(vars.copyOf(), isUpper.copyOf(), thresholds.copyOf(), boolLits.copyOf())

    fun matches(other: LpRowPremises): Boolean = vars.contentEquals(other.vars) &&
        isUpper.contentEquals(other.isUpper) && thresholds.contentEquals(other.thresholds) &&
        boolLits.contentEquals(other.boolLits)

    fun toExact(): ExactLpPremises = ExactLpPremises(
        vars.indices.map { ExactLpPremise(vars[it], isUpper[it], ExactLpNumber.of(thresholds[it])) },
        boolLits.toList(),
    )

    // Null when the parallel arrays do not describe premises over real variables.
    fun toExactOrNull(): ExactLpPremises? =
        if (vars.size == isUpper.size && vars.size == thresholds.size && vars.all { it >= 0 }) toExact() else null
}

// `MAXIMIZE` is negated at build time.
@InternalKlauseApi
enum class Sense { MINIMIZE, MAXIMIZE }

// The Long core holds integer data; real data rides in `doubleView` and exact rational data in `exactState`.
// `LpBuilder` preserves native [lower, upper] bounds per column (an absent side is open, ±∞), negates >= rows to <=,
// and appends logical slack column n + i per row so the all-slack basis is the identity. An equality has a fixed
// slack [0, 0], and the width of a ranged row bounds its slack above.
@InternalKlauseApi
class LpModel(
    val n: Int,
    val m: Int,
    // Slack columns are implicit unit vectors and never stored.
    val csc: Csc,
    val rhs: LongArray,
    // Minimization sense, length n + m.
    val cost: LongArray,
    // Meaningful only where `hasUpper` is true.
    val upper: LongArray,
    val hasUpper: BooleanArray,
    // The true objective is c·x + objConstant.
    val objConstant: Long,
    val sense: Sense,
    val tag: IntArray,
    // Meaningful only where `hasLower` is true.
    val lower: LongArray = LongArray(n + m),
    val hasLower: BooleanArray = BooleanArray(n + m) { true },
    // True when row i holds at every integer solution of the problem, not only inside the current node's box.
    // Learned artifacts cite only bound atoms and keep rows implicit, so they are valid only when every row their dual
    // certificate leans on is global.
    val rowGlobal: BooleanArray = BooleanArray(m) { true },
    // Strict over the reals. The float simplex ignores it, a sound relaxation; the exact deciders enforce it.
    val rowStrict: BooleanArray = BooleanArray(m),
    // Citation fallback for non-global rows; null when validity is not expressible as bound atoms, and a certificate
    // leaning on such a row is withheld. Always null where `rowGlobal` is true.
    val rowPremises: Array<LpRowPremises?> = arrayOfNulls(m),
    // LP-only real columns, absent from CP search.
    val colContinuous: BooleanArray = BooleanArray(n),
    // Present when real data is; the engine then solves it instead of the Long fields.
    val doubleView: LpDoubleView? = null,
    val exactState: LpExactState? = null,
) {
    val numVars: Int get() = n + m

    // The 128-bit integer certification declines on such a model.
    val hasContinuous: Boolean get() = exactState != null || doubleView != null

    // What one exact pass over the matrix multiplies by.
    val coefficientBits: Int by lazy {
        exactState?.let { return@lazy it.model.coefficientBits }
        var widest = 1
        for (j in 0 until n) {
            forEachRationalColumn(j) { _, value ->
                widest = maxOf(widest, value.maxBitLength())
            }
        }
        widest
    }

    fun costD(j: Int): Double = doubleView?.costD(j) ?: cost[j].toDouble()

    fun rhsD(i: Int): Double = doubleView?.rhs?.get(i) ?: rhs[i].toDouble()

    // Meaningful only where `hasFiniteUpper` is true.
    fun upperD(j: Int): Double = doubleView?.upperD(j) ?: upper[j].toDouble()

    fun hasFiniteUpper(j: Int): Boolean = doubleView?.hasFiniteUpper(j) ?: hasUpper[j]

    fun hasFiniteLower(j: Int): Boolean = doubleView?.hasFiniteLower(j) ?: hasLower[j]

    // Meaningful only where `hasFiniteLower` is true.
    fun lowerD(j: Int): Double = doubleView?.lowerD(j) ?: lower[j].toDouble()

    fun fixed(j: Int): Boolean = exactState?.model?.column(j)?.bounds?.fixed
        ?: (hasFiniteLower(j) && hasFiniteUpper(j) && (doubleView?.isFixed(j) ?: (lower[j] == upper[j])))

    fun objectiveD(value: Double): Double = exactState?.model?.objective?.let {
        val scale = it.scale.approximation
        val constant = it.externalConstant.approximation
        value / scale + constant
    } ?: value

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

    // Replaces every structural and logical cost. Objective arrays are copied so retained models and their proof
    // snapshots keep the objective they were built with.
    fun withRowObjective(cols: IntArray, coeffs: LongArray): LpModel {
        require(exactState == null) { "exact state objectives require the bound trail" }
        require(cols.size == coeffs.size && cols.all { it in 0 until n })
        val cost = LongArray(numVars)
        val dv = doubleView?.copyObjective(coeffs.any { !it.isExactDouble() })
        for (k in cols.indices) {
            cost[cols[k]] = coeffs[k]
            if (dv != null) dv.cost[cols[k]] = coeffs[k].toDouble()
        }
        return LpModel(
            n = n, m = m, csc = csc, rhs = rhs, cost = cost,
            upper = upper, hasUpper = hasUpper,
            objConstant = 0L, sense = sense, tag = tag,
            lower = lower, hasLower = hasLower,
            rowGlobal = rowGlobal, rowStrict = rowStrict, rowPremises = rowPremises,
            colContinuous = colContinuous, doubleView = dv,
        )
    }

    fun slackCol(i: Int): Int = n + i

    // Rows ascending; `j` must be structural, since slack columns are implicit.
    inline fun forEachInColumn(j: Int, action: (row: Int, value: Long) -> Unit) {
        for (k in csc.colPtr[j] until csc.colPtr[j + 1]) action(csc.rowIdx[k], csc.colVal[k])
    }
}

// Row indices ascend within a column; slack columns are implicit.
@InternalKlauseApi
class Csc(
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colVal: LongArray,
    val rowMajor: LpWordRows? = null,
)

// Projected endpoints are finite. The owner uses infinities for absent sides, while ordinary LP arrays
// keep explicit presence flags and a zero placeholder.
internal fun LpDoubleVector.boundValues(present: BooleanArray? = null): DoubleArray {
    val result = toDoubleArray()
    for (j in result.indices) {
        val finite = result[j].isFinite()
        if (present != null) present[j] = finite
        if (!finite) result[j] = 0.0
    }
    return result
}

private fun LpDoubleVector.boundPresence(): BooleanArray {
    val present = BooleanArray(size)
    forEachIndexed { column, value ->
        present[column] = value.isFinite()
        true
    }
    return present
}

// Built when any real column or row is present, after the same normalizations as the Long core.
@InternalKlauseApi
class LpDoubleView(
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colVal: DoubleArray,
    val rhs: DoubleArray,
    cost: DoubleArray,
    upper: DoubleArray,
    hasUpper: BooleanArray,
    var objConstant: Double,
    // `colVal` or `cost` rounded on conversion or when summing repeated entries. The engines and exact
    // readers share these arrays, so no exact certificate may be taken over such a view.
    val inexactCoefficients: Boolean = false,
    // The float engines solve the rounded arrays; every exact reader goes through `exactRhs`, `exactLower` and
    // `exactUpper`.
    val shifts: Lazy<LpExactShifts> = lazyOf(LpExactShifts.NONE),
    val rowMajor: LpDoubleRows? = null,
    lower: DoubleArray = DoubleArray(upper.size),
    hasLower: BooleanArray = BooleanArray(upper.size) { true },
    val sharedCost: LpDoubleVector? = null,
    internal val sharedLower: LpDoubleVector? = null,
    internal val sharedUpper: LpDoubleVector? = null,
) {
    private val rawCost: DoubleArray = cost
    private val rawLower: DoubleArray = lower
    private val rawHasLower: BooleanArray = hasLower
    private val rawUpper: DoubleArray = upper
    private val rawHasUpper: BooleanArray = hasUpper

    val cost: DoubleArray get() = sharedCost?.toDoubleArray() ?: rawCost
    val lower: DoubleArray get() = sharedLower?.boundValues() ?: rawLower
    val hasLower: BooleanArray get() = sharedLower?.boundPresence() ?: rawHasLower
    val upper: DoubleArray get() = sharedUpper?.boundValues() ?: rawUpper
    val hasUpper: BooleanArray get() = sharedUpper?.boundPresence() ?: rawHasUpper

    fun costD(j: Int): Double = sharedCost?.get(j) ?: rawCost[j]

    fun lowerD(j: Int): Double {
        val value = sharedLower?.get(j) ?: return rawLower[j]
        return if (value == Double.NEGATIVE_INFINITY) 0.0 else value
    }

    fun upperD(j: Int): Double {
        val value = sharedUpper?.get(j) ?: return rawUpper[j]
        return if (value == Double.POSITIVE_INFINITY) 0.0 else value
    }

    fun hasFiniteLower(j: Int): Boolean = sharedLower?.get(j)?.isFinite() ?: rawHasLower[j]

    fun hasFiniteUpper(j: Int): Boolean = sharedUpper?.get(j)?.isFinite() ?: rawHasUpper[j]

    fun exactRhs(i: Int): BigFraction = shifts.value.rhs(i) ?: exactDouble(rhs[i])

    fun exactLower(j: Int): BigFraction = shifts.value.lower(j) ?: exactDouble(lowerD(j))

    fun exactUpper(j: Int): BigFraction = shifts.value.upper(j) ?: exactDouble(upperD(j))

    // Builds no fraction when neither endpoint rounded.
    fun isFixed(j: Int): Boolean {
        if (!hasFiniteLower(j) || !hasFiniteUpper(j) || lowerD(j) != upperD(j)) return false
        val s = shifts.value
        val exactLo = s.lower(j)
        val exactHi = s.upper(j)
        if (exactLo == null && exactHi == null) return true
        return (exactLo ?: exactDouble(lowerD(j))) == (exactHi ?: exactDouble(upperD(j)))
    }

    // Rounded down when `outward`, else up; null past Long.
    fun integerLower(j: Int, outward: Boolean): Long? {
        shifts.value.lower(j)?.let { exact ->
            return if (outward) exact.floorLongOrNull() else exact.ceilLongOrNull()
        }
        return (if (outward) floor(lowerD(j)) else ceil(lowerD(j))).toLongOrNull()
    }

    // Rounded up when `outward`, else down; null past Long.
    fun integerUpper(j: Int, outward: Boolean): Long? {
        shifts.value.upper(j)?.let { exact ->
            return if (outward) exact.ceilLongOrNull() else exact.floorLongOrNull()
        }
        return (if (outward) ceil(upperD(j)) else floor(upperD(j))).toLongOrNull()
    }

    @InternalKlauseApi
    companion object {
        private val EMPTY_DOUBLES = DoubleArray(0)
        private val EMPTY_BOOLEANS = BooleanArray(0)

        fun shared(
            colPtr: IntArray,
            rowIdx: IntArray,
            colVal: DoubleArray,
            rhs: DoubleArray,
            cost: LpDoubleVector,
            lower: LpDoubleVector,
            upper: LpDoubleVector,
            objConstant: Double,
        ): LpDoubleView = LpDoubleView(
            colPtr = colPtr,
            rowIdx = rowIdx,
            colVal = colVal,
            rhs = rhs,
            cost = EMPTY_DOUBLES,
            upper = EMPTY_DOUBLES,
            hasUpper = EMPTY_BOOLEANS,
            objConstant = objConstant,
            lower = EMPTY_DOUBLES,
            hasLower = EMPTY_BOOLEANS,
            sharedCost = cost,
            sharedLower = lower,
            sharedUpper = upper,
        )
    }
}

// Exact values wherever binary64 rounded a right-hand side or bound; unlisted entries are exact as stored.
@InternalKlauseApi
class LpExactShifts(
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
        fun takeSides(source: Int, column: Int) {
            lower(source)?.let {
                subLowerCols.add(column)
                subLower.add(it)
            }
            upper(source)?.let {
                subColumns.add(column)
                subUpper.add(it)
            }
        }
        for (c in takenColumns.indices) takeSides(takenColumns[c], c)
        for (r in takenRows.indices) takeSides(sourceStructuralColumns + takenRows[r], takenColumns.size + r)
        return LpExactShifts(
            subRows.toIntArray(),
            subRhs,
            subColumns.toIntArray(),
            subUpper,
            subLowerCols.toIntArray(),
            subLower,
        )
    }

    @InternalKlauseApi
    companion object {
        val NONE: LpExactShifts = LpExactShifts(emptyIntArray(), emptyList(), emptyIntArray(), emptyList())
    }
}

// Owns the normalizations described on `LpModel`. Columns keep their native [lower, upper] bounds directly
// without shifting lower bounds into row right-hand sides; absent sides are genuinely open (±∞).
@InternalKlauseApi
class LpBuilder {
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
        val arithmetic = ExactDoubleArithmetic()
        val outCols = IntArray(cols.size)
        val outVals = DoubleArray(cols.size)
        val size = mergeColumns(
            cols,
            columnOrder(cols),
            outCols,
            place = { to, from -> outVals[to] = vals[from] },
            add = { to, from -> outVals[to] = arithmetic.sum(outVals[to], vals[from]) },
            isZero = { outVals[it] == 0.0 },
        )
        return CanonicalRealTerms(
            if (size == outCols.size) outCols else outCols.copyOf(size),
            if (size == outVals.size) outVals else outVals.copyOf(size),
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
        if (lower > upper || subExactOrNull(upper, lower) == null || !lower.isExactDouble() ||
            !upper.isExactDouble()
        ) return false
        val terms = SparseLongRow.snapshot(cols, vals)
        if ((0 until terms.size).any { !terms.coefficientAt(it).isExactDouble() } ||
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
            upper = upper, hasUpper = hasUpper,
            objConstant = 0L, sense = sense, tag = IntArray(n) { tags[it] },
            lower = lower, hasLower = hasLower,
            rowGlobal = BooleanArray(m) { rows[it].global },
            rowStrict = BooleanArray(m) { rows[it].strict },
            rowPremises = Array(m) { rows[it].premises },
            colContinuous = BooleanArray(n) { it in continuousCols },
            doubleView = doubleView,
        )
    }

    // Integer columns and rows contribute their Long values widened to double.
    private fun buildDoubleView(n: Int, m: Int, signedSense: Long): LpDoubleView {
        var roundedSource = rows.any { it.inexactCoefficients }
        val rhsD = DoubleArray(m)
        val roundedRows = IntArrayList()
        for ((i, row) in rows.withIndex()) {
            val flip = row.rel == Relation.GE
            val rawRhs = row.rhsD ?: row.rhs.toDouble()
            rhsD[i] = if (flip) -rawRhs else rawRhs
            if (row.rhsD == null) {
                for (k in 0 until row.size) {
                    if (!row.wordAt(k).isExactDouble()) roundedSource = true
                }
                if (!row.rhs.isExactDouble()) roundedRows.add(i)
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
            if (j !in continuousCols && !this.cost[j].isExactDouble()) roundedSource = true
            hasLowerD[j] = j !in openBelowCols
            if (hasLowerD[j]) {
                lowerD[j] = contLo.getOrDefault(j, lo[j].toDouble())
                if (j !in continuousCols && !lo[j].isExactDouble()) roundedLowerCols.add(j)
            }
            hasUpperD[j] = j !in openAboveCols
            if (hasUpperD[j]) {
                upperD[j] = contHi.getOrDefault(j, hi[j].toDouble())
                if (j !in continuousCols && !hi[j].isExactDouble()) roundedUpperCols.add(j)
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
                if (!width.isExactDouble()) roundedUpperCols.add(slack)
            }
        }
        return LpDoubleView(
            columns.offsets, columns.rows, columns.values, rhsD, costD, upperD, hasUpperD, 0.0,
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
    colPtr, rowIdx, colVal, rhs, DoubleArray(cost.size), upper, hasUpper, 0.0,
    inexactCoefficients || roundedCost, shifts, rowMajor, lower, hasLower,
)

@InternalKlauseApi
fun LpModel.integerRayColumnCombination(column: Int, ray: LongArray, accumulator: Int128): BigFraction {
    if (column >= n) return BigFraction.ofLong(ray[column - n])
    val source = exactState?.model
    if (source != null) {
        val entries = source.columnEntries(column)
        accumulator.clear()
        for (index in entries.indices) {
            val entry = entries[index]
            val weight = ray[entry.row]
            if (weight == 0L) continue
            val value = entry.number.exactLong() ?: return rationalRayColumnCombination(column, ray)
            accumulator.addProduct(weight, value)
            if (accumulator.overflow) return rationalRayColumnCombination(column, ray)
        }
        if (accumulator.fitsLong()) return BigFraction.ofLong(accumulator.toLong())
        return BigFraction.ofInteger((bigIntOf(accumulator.hi) shl 64) + bigIntOf(accumulator.lo.toULong()))
    }
    return rationalRayColumnCombination(column, ray)
}

private fun LpModel.rationalRayColumnCombination(column: Int, ray: LongArray): BigFraction {
    var result = BigFraction.ZERO
    forEachRationalColumn(column) { row, coefficient ->
        if (ray[row] != 0L) result += BigFraction.ofLong(ray[row]) * coefficient
    }
    return result
}
