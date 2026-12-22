package com.eignex.klause.lp

import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.sortedRowTerms
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.signum
import kotlin.concurrent.Volatile
import kotlin.math.abs

internal interface ExactColumnValues {
    fun at(column: Int): BigFraction
}

// A witness plus the Boolean assignment that says which conditional rows hold.
internal interface ExactWitness : ExactColumnValues {
    fun truth(boolVar: Int): Boolean
}

// Mixed column space: `[0, realColumns)` are continuous and `realColumns + v` is integer column `v`.
// An `=` is two rows, a `≥` a negated `≤`, and a `≠` one row only once a consumer picks its side, so
// operator complementing happens here once and `rowsInto` states the rows.
internal class ExactComparison(
    val ordered: ExactOrderedTerms,
    val bound: BigFraction,
    val op: LinearOp,
    val strict: Boolean,
    // Decides how a disequality tightens.
    val hasReals: Boolean,
) {
    constructor(
        terms: Map<Int, BigFraction>,
        bound: BigFraction,
        op: LinearOp,
        strict: Boolean,
        hasReals: Boolean,
        ordered: ExactOrderedTerms = ExactOrderedTerms(terms),
    ) : this(ordered, bound, op, strict, hasReals)

    fun activityAt(values: ExactColumnValues): BigFraction {
        var total = BigFraction.ZERO
        ordered.forEach { column, coefficient -> total += coefficient * values.at(column) }
        return total
    }

    fun holdsAt(values: ExactColumnValues): Boolean {
        val value = activityAt(values)
        return when (op) {
            LinearOp.LE -> if (strict) value < bound else value <= bound
            LinearOp.GE -> if (strict) value > bound else value >= bound
            LinearOp.EQ -> value == bound
            LinearOp.NE -> value != bound
        }
    }

    // Reading the side of a `≠` off a satisfying point keeps the row implied by the model rather than
    // strengthening it.
    fun directionAt(values: ExactColumnValues): LinearOp = if (activityAt(values) < bound) LinearOp.LE else LinearOp.GE

    // Integral terms take no value between a strict integer bound and its neighbour, so an LP over the tightened row
    // cannot rest on an endpoint the strict row excludes.
    fun integerTightened(): ExactComparison {
        if (!strict || hasReals || !ordered.coefficients.all { it.isInteger }) return this
        val tightened = when (op) {
            LinearOp.LE -> bound.ceil() - BigFraction.ONE
            LinearOp.GE -> bound.floor() + BigFraction.ONE
            LinearOp.EQ, LinearOp.NE -> return this
        }
        return ExactComparison(ordered, tightened, op, strict = false, hasReals = false)
    }

    fun rowsInto(rows: MutableList<ExactRationalInequality>, values: ExactColumnValues) =
        rowsInto(rows, if (op == LinearOp.NE) directionAt(values) else null)

    // `direction` is read only for a `≠`. An integer disequality tightens by one; a continuous one turns
    // strict, because no next value exists below a real bound.
    fun rowsInto(
        rows: MutableList<ExactRationalInequality>,
        direction: LinearOp? = null,
        retainConstant: Boolean = false,
    ) {
        if (ordered.isEmpty() && !retainConstant) {
            val holds = when (op) {
                LinearOp.LE -> if (strict) BigFraction.ZERO < bound else BigFraction.ZERO <= bound
                LinearOp.GE -> if (strict) BigFraction.ZERO > bound else BigFraction.ZERO >= bound
                LinearOp.EQ -> bound.isZero
                LinearOp.NE -> !bound.isZero
            }
            if (!holds) rows += exactRow(emptyMap(), BigFraction.MINUS_ONE)
            return
        }
        when (op) {
            LinearOp.LE -> rows += ordered.row(bound, strict)

            LinearOp.GE -> rows += ordered.negatedRow(bound.negated(), strict)

            LinearOp.EQ -> {
                rows += ordered.row(bound, strict = false)
                rows += ordered.negatedRow(bound.negated(), strict = false)
            }

            LinearOp.NE -> when (requireNotNull(direction) { "exact disequality direction is missing" }) {
                LinearOp.LE -> rows += ordered.row(if (hasReals) bound else bound - BigFraction.ONE, hasReals)

                LinearOp.GE -> rows += ordered.negatedRow(
                    if (hasReals) bound.negated() else bound.negated() - BigFraction.ONE,
                    hasReals,
                )

                else -> error("exact disequality direction must be an inequality")
            }
        }
    }
}

// Under a false activator the row states its exact complement, not a big-M weakening.
internal fun LinearRow.exactComparison(
    realColumns: Int,
    truth: Boolean,
    booleanValue: (Int) -> Boolean,
): ExactComparison = exactForm(realColumns).comparison(truth, booleanValue)

// Flat open-addressing intern table so identical ordered row terms share one allocation without boxed maps.
// Thresholds, relation signs and Boolean terms remain with each row.
internal class ExactRowTermPool {
    private var table = arrayOfNulls<ExactOrderedTerms>(16)
    private var count = 0

    fun intern(candidate: ExactOrderedTerms): ExactOrderedTerms {
        if (candidate.isEmpty()) return ExactOrderedTerms.EMPTY
        if ((count + 1) * 3 >= table.size * 2) grow()
        return insert(table, candidate)
    }

    private fun grow() {
        val next = arrayOfNulls<ExactOrderedTerms>(table.size * 2)
        for (entry in table) {
            if (entry != null) placeUnique(next, entry)
        }
        table = next
    }

    private fun insert(slots: Array<ExactOrderedTerms?>, candidate: ExactOrderedTerms): ExactOrderedTerms {
        val mask = slots.size - 1
        var index = mix(candidate.hashCode()) and mask
        while (true) {
            val existing = slots[index]
            if (existing == null) {
                slots[index] = candidate
                count++
                return candidate
            }
            if (existing == candidate) return existing
            index = (index + 1) and mask
        }
    }

    private fun placeUnique(slots: Array<ExactOrderedTerms?>, entry: ExactOrderedTerms) {
        val mask = slots.size - 1
        var index = mix(entry.hashCode()) and mask
        while (slots[index] != null) index = (index + 1) and mask
        slots[index] = entry
    }

    private fun mix(hash: Int): Int = hash xor (hash ushr 16)
}

// Booleans are left open: a Boolean term only moves the right-hand side and the activator only picks the
// operator, so one form serves the row under every assignment.
internal class ExactRowForm(
    private val rhs: BigFraction,
    private val booleanLiterals: IntArray,
    private val booleanCoefficients: List<BigFraction>,
    val relation: LinearOp,
    val strict: Boolean,
    val hasReals: Boolean,
    val ordered: ExactOrderedTerms,
) {
    val hasBooleanTerms get() = booleanLiterals.isNotEmpty()

    fun sameNumericInputs(previous: List<BigFraction>, current: List<BigFraction>, visit: () -> Boolean): Boolean {
        for (column in ordered.columns) {
            if (!visit() || previous[column] != current[column]) return false
        }
        return true
    }

    fun hintComparison(
        booleanValue: (Int) -> Boolean?,
        admit: (BigFraction) -> Boolean,
        preflight: (BigFraction, BigFraction) -> Boolean,
    ): ExactComparison? {
        if (!admit(rhs)) return null
        for (index in 0 until ordered.size) {
            if (!admit(ordered.coefficientAt(index))) return null
        }
        var bound = rhs
        for (k in booleanLiterals.indices) {
            val literal = booleanLiterals[k]
            val value = booleanValue(Lit.variable(literal)) ?: return null
            val coefficient = booleanCoefficients[k]
            if (!admit(coefficient)) return null
            if (value == Lit.isPositive(literal)) {
                if (!preflight(bound, coefficient)) return null
                bound -= coefficient
                if (!admit(bound)) return null
            }
        }
        return ExactComparison(ordered, bound, relation, strict, hasReals)
    }

    fun comparison(truth: Boolean, booleanValue: (Int) -> Boolean): ExactComparison {
        var bound = rhs
        for (k in booleanLiterals.indices) {
            val literal = booleanLiterals[k]
            if (booleanValue(Lit.variable(literal)) == Lit.isPositive(literal)) bound -= booleanCoefficients[k]
        }
        return ExactComparison(
            ordered,
            bound,
            if (truth) relation else relation.complemented(),
            strict = if (truth) strict else !strict,
            hasReals = hasReals,
        )
    }

    // The comparison with each Boolean term over its 0/1 column instead of folded into the bound.
    fun columnComparison(truth: Boolean, column: (Int) -> Int): ExactComparison {
        if (!hasBooleanTerms) return comparison(truth) { false }
        val terms = ordered.toMap().toMutableMap()
        var bound = rhs
        for (k in booleanLiterals.indices) {
            val literal = booleanLiterals[k]
            val coefficient = booleanCoefficients[k]
            if (Lit.isPositive(literal)) {
                terms.add(column(Lit.variable(literal)), coefficient)
            } else {
                bound -= coefficient
                terms.add(column(Lit.variable(literal)), coefficient.negated())
            }
        }
        return ExactComparison(
            terms,
            bound,
            if (truth) relation else relation.complemented(),
            strict = if (truth) strict else !strict,
            hasReals = hasReals,
        )
    }

    fun floatHintTruth(point: DoubleArray, booleanValue: (Int) -> Boolean?): Boolean? {
        var bound = rhs.toDouble()
        if (!bound.isFinite()) return null
        for (k in booleanLiterals.indices) {
            val literal = booleanLiterals[k]
            val value = booleanValue(Lit.variable(literal)) ?: return null
            if (value == Lit.isPositive(literal)) {
                bound -= booleanCoefficients[k].toDouble()
                if (!bound.isFinite()) return null
            }
        }
        var activity = 0.0
        var absSum = abs(bound)
        for (index in 0 until ordered.size) {
            val column = ordered.columnAt(index)
            if (column !in point.indices) return null
            val product = ordered.coefficientAt(index).toDouble() * point[column]
            if (!product.isFinite()) return null
            activity += product
            absSum += abs(product)
        }
        if (!activity.isFinite() || !absSum.isFinite()) return null
        val tight = 1e-9 * (1.0 + absSum)
        val margin = 1e-6 * (1.0 + absSum)
        return when (relation) {
            LinearOp.LE -> if (strict) {
                when {
                    activity < bound - margin -> true
                    activity >= bound - tight -> false
                    else -> null
                }
            } else {
                when {
                    activity <= bound + tight -> true
                    activity > bound + margin -> false
                    else -> null
                }
            }

            LinearOp.GE -> if (strict) {
                when {
                    activity > bound + margin -> true
                    activity <= bound + tight -> false
                    else -> null
                }
            } else {
                when {
                    activity >= bound - tight -> true
                    activity < bound - margin -> false
                    else -> null
                }
            }

            LinearOp.EQ -> when {
                abs(activity - bound) <= tight -> true
                abs(activity - bound) > margin -> false
                else -> null
            }

            LinearOp.NE -> when {
                abs(activity - bound) > margin -> true
                abs(activity - bound) <= tight -> false
                else -> null
            }
        }
    }

    fun floatAccepts(
        truth: Boolean,
        point: DoubleArray,
        booleanValue: (Int) -> Boolean,
        direction: LinearOp? = null,
    ): Boolean {
        var bound = rhs.toDouble()
        if (!bound.isFinite()) return false
        for (k in booleanLiterals.indices) {
            val literal = booleanLiterals[k]
            if (booleanValue(Lit.variable(literal)) == Lit.isPositive(literal)) {
                bound -= booleanCoefficients[k].toDouble()
                if (!bound.isFinite()) return false
            }
        }
        var activity = 0.0
        var absSum = abs(bound)
        for (index in 0 until ordered.size) {
            val column = ordered.columnAt(index)
            if (column !in point.indices) return false
            val product = ordered.coefficientAt(index).toDouble() * point[column]
            if (!product.isFinite()) return false
            activity += product
            absSum += abs(product)
        }
        if (!activity.isFinite() || !absSum.isFinite()) return false
        val tight = 1e-9 * (1.0 + absSum)
        val margin = 1e-6 * (1.0 + absSum)
        val op = if (truth) relation else relation.complemented()
        val isStrict = if (truth) strict else !strict
        return when (op) {
            LinearOp.LE -> if (isStrict) activity < bound - margin else activity <= bound + tight
            LinearOp.GE -> if (isStrict) activity > bound + margin else activity >= bound - tight
            LinearOp.EQ -> abs(activity - bound) <= tight
            LinearOp.NE -> when (direction) {
                LinearOp.LE -> activity < bound - margin
                LinearOp.GE -> activity > bound + margin
                else -> false
            }
        }
    }
}

internal fun LinearRow.exactForm(realColumns: Int, pool: ExactRowTermPool? = null): ExactRowForm {
    val c = constants
    val rhs = when (c) {
        is IntegerConstants -> c.bound.asFraction()
        is IntegralConstants -> c.exactBound.asFraction()
        is RealConstants -> c.bound.asFraction()
    }
    var numericCount = 0
    var booleanCount = 0
    var hasRealTerm = c is RealConstants
    for (k in 0 until size) {
        val reference = ref(k)
        when {
            Term.isBool(reference) -> booleanCount++

            Term.isReal(reference) -> {
                hasRealTerm = true
                numericCount++
            }

            else -> numericCount++
        }
    }
    val booleanLiterals = if (booleanCount == 0) EMPTY_INT_ARRAY else IntArray(booleanCount)
    val booleanCoefficients = if (booleanCount == 0) null else arrayOfNulls<BigFraction>(booleanCount)
    val columns = if (numericCount == 0) EMPTY_INT_ARRAY else IntArray(numericCount)
    val coefficients = if (numericCount == 0) null else arrayOfNulls<BigFraction>(numericCount)
    var boolCursor = 0
    var numericCursor = 0
    var canonical = true
    var previousColumn = -1
    for (k in 0 until size) {
        val coefficient = when (c) {
            is IntegerConstants -> c.coeff(k).asFraction()
            is IntegralConstants -> c.exactCoeff(k).asFraction()
            is RealConstants -> checkNotNull(c.exactCoeff(k))
        }
        val reference = ref(k)
        if (Term.isBool(reference)) {
            booleanLiterals[boolCursor] = Term.lit(reference)
            checkNotNull(booleanCoefficients)[boolCursor] = coefficient
            boolCursor++
        } else {
            val column = if (Term.isInt(reference)) realColumns + Term.intVar(reference) else Term.realVar(reference)
            if (column <= previousColumn || coefficient.isZero) canonical = false
            previousColumn = column
            columns[numericCursor] = column
            checkNotNull(coefficients)[numericCursor] = coefficient
            numericCursor++
        }
    }
    val rawOrdered = if (numericCount == 0) {
        ExactOrderedTerms.EMPTY
    } else {
        val typed = requireTypedCoefficients(checkNotNull(coefficients))
        if (canonical) {
            ExactOrderedTerms(columns, typed.asList())
        } else {
            canonicalOrderedTerms(columns, typed)
        }
    }
    val ordered = pool?.intern(rawOrdered) ?: rawOrdered
    val booleanList = if (booleanCoefficients == null) {
        emptyList()
    } else {
        requireTypedCoefficients(booleanCoefficients).asList()
    }
    return ExactRowForm(
        rhs = rhs,
        booleanLiterals = booleanLiterals,
        booleanCoefficients = booleanList,
        relation = relation,
        strict = strict,
        hasReals = hasRealTerm,
        ordered = ordered,
    )
}

@Suppress("UNCHECKED_CAST")
private fun requireTypedCoefficients(values: Array<BigFraction?>): Array<BigFraction> = values as Array<BigFraction>

private fun canonicalOrderedTerms(columns: IntArray, coefficients: Array<BigFraction>): ExactOrderedTerms {
    sortTermArrays(columns, coefficients)
    var write = 0
    var read = 0
    while (read < columns.size) {
        val column = columns[read]
        var sum = coefficients[read++]
        while (read < columns.size && columns[read] == column) {
            sum += coefficients[read++]
        }
        if (!sum.isZero) {
            columns[write] = column
            coefficients[write] = sum
            write++
        }
    }
    if (write == 0) return ExactOrderedTerms.EMPTY
    val finalColumns = if (write == columns.size) columns else columns.copyOf(write)
    val finalCoefficients = if (write == coefficients.size) coefficients else Array(write) { coefficients[it] }
    return ExactOrderedTerms(finalColumns, finalCoefficients.asList())
}

private fun sortTermArrays(columns: IntArray, coefficients: Array<BigFraction>) {
    val n = columns.size
    if (n <= 1) return
    if (n <= 16) {
        for (i in 1 until n) {
            val column = columns[i]
            val coeff = coefficients[i]
            var j = i - 1
            while (j >= 0 && columns[j] > column) {
                columns[j + 1] = columns[j]
                coefficients[j + 1] = coefficients[j]
                j--
            }
            columns[j + 1] = column
            coefficients[j + 1] = coeff
        }
        return
    }
    // Heapsort avoids recursion and extra allocations for wide unsorted rows.
    fun siftDown(start: Int, end: Int) {
        var root = start
        while (true) {
            var child = (root shl 1) + 1
            if (child >= end) break
            if (child + 1 < end && columns[child] < columns[child + 1]) child++
            if (columns[root] >= columns[child]) break
            val tmpCol = columns[root]
            columns[root] = columns[child]
            columns[child] = tmpCol
            val tmpCoeff = coefficients[root]
            coefficients[root] = coefficients[child]
            coefficients[child] = tmpCoeff
            root = child
        }
    }
    for (start in (n ushr 1) - 1 downTo 0) siftDown(start, n)
    for (end in n - 1 downTo 1) {
        val tmpCol = columns[0]
        columns[0] = columns[end]
        columns[end] = tmpCol
        val tmpCoeff = coefficients[0]
        coefficients[0] = coefficients[end]
        coefficients[end] = tmpCoeff
        siftDown(0, end)
    }
}

// Shared by every row stated over the same terms. Negated coefficients are materialized lazily.
internal class ExactOrderedTerms private constructor(
    val columns: IntArray,
    val coefficients: List<BigFraction>,
    private val hash: Int,
) {
    @Volatile
    private var cachedNegated: ExactOrderedTerms? = null

    constructor(columns: IntArray, coefficients: List<BigFraction>) :
        this(columns, coefficients, computeHash(columns, coefficients))

    constructor(terms: Map<Int, BigFraction>) : this(sortedRowTerms(terms, BigFraction::isZero))

    private constructor(sorted: Pair<IntArray, Array<BigFraction>>) :
        this(sorted.first, sorted.second.asList())

    val size: Int get() = columns.size

    fun isEmpty(): Boolean = columns.isEmpty()

    fun isNotEmpty(): Boolean = columns.isNotEmpty()

    fun columnAt(index: Int): Int = columns[index]

    fun coefficientAt(index: Int): BigFraction = coefficients[index]

    inline fun forEach(action: (column: Int, coefficient: BigFraction) -> Unit) {
        for (index in columns.indices) action(columns[index], coefficients[index])
    }

    fun row(bound: BigFraction, strict: Boolean): ExactRationalInequality =
        ExactRationalInequality(columns, coefficients, bound, strict)

    fun negatedRow(bound: BigFraction, strict: Boolean): ExactRationalInequality =
        ExactRationalInequality(columns, negated().coefficients, bound, strict)

    fun negated(): ExactOrderedTerms {
        if (columns.isEmpty()) return EMPTY
        cachedNegated?.let { return it }
        val negated = ExactOrderedTerms(columns, Array(coefficients.size) { coefficients[it].fastNegated() }.asList())
        cachedNegated = negated
        return negated
    }

    fun withAppended(column: Int, coefficient: BigFraction): ExactOrderedTerms {
        require(columns.isEmpty() || column > columns.last()) {
            "appended column $column must exceed existing columns"
        }
        val nextColumns = columns.copyOf(columns.size + 1)
        nextColumns[columns.size] = column
        val nextCoefficients = Array(coefficients.size + 1) { index ->
            if (index < coefficients.size) coefficients[index] else coefficient
        }
        return ExactOrderedTerms(nextColumns, nextCoefficients.asList())
    }

    fun toMap(): Map<Int, BigFraction> {
        if (columns.isEmpty()) return emptyMap()
        val out = LinkedHashMap<Int, BigFraction>(columns.size * 2)
        for (index in columns.indices) out[columns[index]] = coefficients[index]
        return out
    }

    override fun hashCode(): Int = hash

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is ExactOrderedTerms || hash != other.hash) return false
        if (!columns.contentEquals(other.columns)) return false
        for (index in coefficients.indices) {
            if (coefficients[index] != other.coefficients[index]) return false
        }
        return true
    }

    companion object {
        val EMPTY = ExactOrderedTerms(EMPTY_INT_ARRAY, emptyList(), 1)

        private fun computeHash(columns: IntArray, coefficients: List<BigFraction>): Int {
            var result = 1
            for (index in columns.indices) {
                result = result * 31 + columns[index]
                result = result * 31 + coefficients[index].hashCode()
            }
            return result
        }
    }
}

private val EMPTY_INT_ARRAY = IntArray(0)

private fun Long.asFraction(): BigFraction = when (this) {
    0L -> BigFraction.ZERO
    1L -> BigFraction.ONE
    -1L -> BigFraction.MINUS_ONE
    else -> BigFraction.ofLong(this)
}

private fun BigFraction.fastNegated(): BigFraction = when {
    this === BigFraction.ONE -> BigFraction.MINUS_ONE
    this === BigFraction.MINUS_ONE -> BigFraction.ONE
    else -> negated()
}

internal fun exactRow(
    terms: Map<Int, BigFraction>,
    bound: BigFraction,
    strict: Boolean = false,
): ExactRationalInequality {
    val (columns, coefficients) = sortedRowTerms(terms, BigFraction::isZero)
    return ExactRationalInequality(columns, coefficients.asList(), bound, strict)
}

internal fun exactColumnLower(column: Int, bound: BigFraction): ExactRationalInequality =
    exactRow(mapOf(column to BigFraction.MINUS_ONE), bound.negated())

internal fun exactColumnUpper(column: Int, bound: BigFraction): ExactRationalInequality =
    exactRow(mapOf(column to BigFraction.ONE), bound)

internal fun BigInt.asFraction(): BigFraction = when {
    isZero() -> BigFraction.ZERO
    magnitudeBitLength() == 1 -> if (signum() > 0) BigFraction.ONE else BigFraction.MINUS_ONE
    else -> BigFraction.of(this, BIG_ONE)
}

// Every finite double is exactly a fraction.
internal fun Double.asFraction(): BigFraction = requireNotNull(BigFraction.ofDouble(this))

internal fun MutableMap<Int, BigFraction>.add(column: Int, value: BigFraction) {
    val sum = (this[column] ?: BigFraction.ZERO) + value
    if (sum.isZero) remove(column) else this[column] = sum
}
