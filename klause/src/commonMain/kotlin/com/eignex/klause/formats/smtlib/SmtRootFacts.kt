package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.SmtArrayNode
import com.eignex.klause.theory.smt.SmtDatatypeNode
import com.eignex.klause.theory.smt.SmtDatatypePosition
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

// What the recorded statements say about the values of terms in every model. The value of a term is a key that equal
// terms share: the literals of a Boolean or a word, the node of an array or of a constructor term, and the linear form
// of any other term.
internal class SmtRootFacts(
    private val session: SmtTermSession,
    private val recorder: ProblemRecorder,
    private val control: ExecutionControl,
) {
    private data class Form(val terms: Map<Int, BigFraction>, val constant: BigFraction)

    // An unconditional integer equality row that decomposes a linear expression by a quotient and bounded remainder.
    private class Division(
        val row: ProblemRecorder.Row,
        val quotient: Int,
        val remainder: Int,
        val lower: BigInt,
        val upper: BigInt,
    )

    // A dividend up to a multiple of [divisor], which fixes both its remainder and the difference between quotients.
    private data class DivisionKey(val terms: Map<Int, BigInt>, val offset: BigInt, val divisor: BigInt)

    private class DivisionTarget(
        val quotient: Int,
        val remainder: Int,
        val shift: BigInt,
        val lower: BigInt,
        val upper: BigInt,
    )

    private class IntegerBounds(val lower: Map<Int, BigInt>, val upper: Map<Int, BigInt>)

    private class DivisionBounds(
        val declaredLower: Map<Int, BigInt>,
        val declaredUpper: Map<Int, BigInt>,
        val lower: Map<Int, BigInt>,
        val upper: Map<Int, BigInt>,
    )

    // Precomputed quotient candidates sharing one coefficient magnitude inside a single equality row.
    private class QuotientBucket(val first: Int, sign: Int) {
        var count: Int = 1
        var posColumn: Int = if (sign > 0) first else -1
        var posCount: Int = if (sign > 0) 1 else 0
        var negColumn: Int = if (sign < 0) first else -1
        var negCount: Int = if (sign < 0) 1 else 0

        fun add(column: Int, sign: Int) {
            count++
            if (sign > 0) {
                posColumn = column
                posCount++
            } else {
                negColumn = column
                negCount++
            }
        }

        fun uniqueWithSign(sign: Int): Int? = when {
            sign > 0 && posCount == 1 -> posColumn
            sign < 0 && negCount == 1 -> negColumn
            else -> null
        }
    }

    // Per-row index of columns with `|coeff| >= 2`, allowing O(1) quotient matching per bounded unit-coeff column.
    private class RowQuotientIndex(
        val byMagnitude: Map<BigInt, QuotientBucket>,
        val largestColumn: Int,
        val largestMagnitude: BigInt,
        val secondMagnitude: BigInt,
    )

    // The literal a variable equals, and the column a column equals, up to a root that has no entry.
    private val literalParents = MutableIntIntMap()
    private val columnParents = MutableIntIntMap()
    private val columnValues = MutableIntObjectMap<BigFraction>()

    // Division rows gathered once from the recorded rows, and column differences already stated back to the recorder.
    private var divisions: List<Division>? = null
    private val statedDifferences = HashMap<Pair<Int, Int>, BigFraction>()

    // Forms that are nowhere zero, arrays that differ, and the distinct groups of each column.
    private val nonzero = HashSet<Form>()
    private val differentArrays = HashSet<Pair<Any, Any>>()

    // Pairs of literals of which one has a different truth, by each pair of the set.
    private val differentLiterals = HashMap<Long, MutableList<Set<Long>>>()
    private val groups = HashMap<Any, MutableList<Int>>()

    init {
        recorder.forEachEqualLiterals(::equateLiterals)
        recorder.forEachRow { row, guard, relation, _ ->
            if (guard == Lit.NONE && relation == LinearOp.EQ) equateZero(formOf(row))
        }
    }

    fun valueOf(term: SmtTerm): Any = when (term.sort) {
        SmtTermSort.Bool -> listOf(rootOf(session.boolLiteralOf(term)))
        is SmtTermSort.BitVector -> wordOf(session.bvLiterals(term))
        is SmtTermSort.Array -> session.recordedArrays.nodeOf(term).resolved()
        else -> session.recordedDatatypes.nodeOrNull(term)?.resolved()
            ?: session.recordedForm(term).let { formOf(it.columns, it.coefficients, it.constant) }
    }

    // The truth of a Boolean that is the same in every model, or null for any other.
    fun truthOf(term: SmtTerm): Boolean? = truthOf(session.boolLiteralOf(term))

    fun truthOf(literal: Int): Boolean? = when (rootOf(literal)) {
        session.trueLiteral -> true
        session.falseLiteral -> false
        else -> null
    }

    // The number that a term of a number sort is in every model, or null when that is open.
    fun numberOf(term: SmtTerm): BigFraction? =
        (valueOf(term) as? Form)?.takeIf { it.terms.isEmpty() }?.constant

    // Whether numbers alone make `row relation bound` hold or fail, or null when a column of it is open.
    fun truthOf(row: ProblemRecorder.Row, relation: LinearOp, strict: Boolean): Boolean? {
        val form = formOf(row)
        if (form.terms.isNotEmpty()) return null
        val sign = form.constant.signum()
        return when (relation) {
            LinearOp.LE -> if (strict) sign < 0 else sign <= 0
            LinearOp.EQ -> sign == 0
            LinearOp.GE -> if (strict) sign > 0 else sign >= 0
            LinearOp.NE -> sign != 0
        }
    }

    // Learns the numbers that follow from others by rows and products, and those of integers between equal bounds.
    fun equateNumbers() {
        do {
            var changed = false
            recorder.forEachRow { row, guard, relation, _ ->
                if (guard == Lit.NONE && relation == LinearOp.EQ && equateZero(formOf(row))) changed = true
            }
            recorder.forEachProduct { left, right, result ->
                if (equateProduct(columnForm(left), columnForm(right), result)) changed = true
            }
            if (equateBounds()) changed = true
            if (equateDivisions()) changed = true
        } while (changed && !session.isRootUnsat())
    }

    // Deduces equal quotients and remainders when two bounded-remainder decompositions share a dividend modulo their
    // divisor, and fixes both when a dividend folds to an integer constant.
    fun equateDivisions(): Boolean {
        val rows = divisions ?: collectDivisions().also { divisions = it }
        if (rows.isEmpty() || session.isRootUnsat()) return false
        val seen = HashMap<DivisionKey, DivisionTarget>()
        var changed = false
        for (division in rows) {
            if (session.isRootUnsat()) return true
            control.polynomialSourceCheckpoint(1)
            if (equateDivision(division, seen)) changed = true
        }
        return changed
    }

    private fun equateDivision(division: Division, seen: HashMap<DivisionKey, DivisionTarget>): Boolean {
        val form = formOf(division.row)
        val q = columnRoot(division.quotient)
        val r = columnRoot(division.remainder)
        if (columnValues[q] != null && columnValues[r] != null) return false
        val rCoeff = form.terms[r]
        val qCoeff = form.terms[q]
        if (rCoeff == null || qCoeff == null) {
            if (form.terms.isEmpty() && !form.constant.isZero) {
                session.assertRootClause(emptyList())
                return true
            }
            return equateZero(form)
        }
        if (!isIntegerForm(form) || rCoeff.num.abs() != BIG_ONE) return false
        val s = rCoeff.num
        val d = s * qCoeff.num
        val absD = d.abs()
        if (absD < BIG_TWO || division.upper - division.lower >= absD) return false
        val negate = s.signum() > 0
        val dividendTerms = HashMap<Int, BigInt>(form.terms.size)
        for ((column, coefficient) in form.terms) {
            control.polynomialSourceCheckpoint(1)
            if (column == q || column == r) continue
            dividendTerms[column] = if (negate) -coefficient.num else coefficient.num
        }
        val constant = if (negate) -form.constant.num else form.constant.num
        if (dividendTerms.isEmpty()) return equateConstantDivision(division, q, r, constant, d)
        val offset = euclideanMod(constant, absD)
        val shift = (constant - offset) / d
        val key = DivisionKey(dividendTerms, offset, d)
        val first = seen[key]
        if (first == null) {
            seen[key] = DivisionTarget(q, r, shift, division.lower, division.upper)
            return false
        }
        if (first.upper - division.lower >= absD || division.upper - first.lower >= absD) return false
        val mergedRemainder = equateColumnDifference(r, first.remainder, BIG_ZERO)
        if (session.isRootUnsat()) return true
        val mergedQuotient = equateColumnDifference(q, first.quotient, shift - first.shift)
        return mergedRemainder || mergedQuotient
    }

    private fun equateConstantDivision(
        division: Division,
        q: Int,
        r: Int,
        dividend: BigInt,
        divisor: BigInt,
    ): Boolean {
        val rem = division.lower + euclideanMod(dividend - division.lower, divisor.abs())
        if (rem > division.upper) {
            session.assertRootClause(emptyList())
            return true
        }
        val quot = (dividend - rem) / divisor
        val fixedRemainder = equateColumnConstant(r, rem)
        if (session.isRootUnsat()) return true
        val fixedQuotient = equateColumnConstant(q, quot)
        return fixedRemainder || fixedQuotient
    }

    private fun collectDivisions(): List<Division> {
        val declared = recorder.integerBounds()
        val declLower = HashMap<Int, BigInt>()
        val declUpper = HashMap<Int, BigInt>()
        for (id in 0 until declared.size) {
            val column = columnRoot(Term.ofIntVar(id))
            declared.lowerAsBigInteger(id)?.let { least ->
                declLower[column] = declLower[column]?.let { maxOf(it, least) } ?: least
            }
            declared.upperAsBigInteger(id)?.let { greatest ->
                declUpper[column] = declUpper[column]?.let { minOf(it, greatest) } ?: greatest
            }
        }
        val candidateRows = ArrayList<ProblemRecorder.Row>()
        val tight = collectIntegerBounds(declared) { row -> candidateRows.add(row) }
        if (candidateRows.isEmpty() || tight.lower.isEmpty() || tight.upper.isEmpty()) return emptyList()
        val bounds = DivisionBounds(declLower, declUpper, tight.lower, tight.upper)
        val found = ArrayList<Division>()
        for (row in candidateRows) {
            control.polynomialSourceCheckpoint(1)
            val form = formOf(row)
            if (form.terms.size < 2 || !isIntegerForm(form)) continue
            extractDivisions(row, form, bounds, found)
            if (session.isRootUnsat()) return emptyList()
        }
        return found
    }

    private fun extractDivisions(
        row: ProblemRecorder.Row,
        form: Form,
        bounds: DivisionBounds,
        out: MutableList<Division>,
    ) {
        val quotients = indexRowQuotients(form) ?: return
        var single: Division? = null
        var singleCount = 0
        var adjacent: Division? = null
        var adjacentCount = 0
        for ((column, coefficient) in form.terms) {
            control.polynomialSourceCheckpoint(1)
            if (coefficient.num.abs() != BIG_ONE) continue
            val lo = bounds.lower[column] ?: continue
            val hi = bounds.upper[column] ?: continue
            if (lo > hi) {
                session.assertRootClause(emptyList())
                return
            }
            val quotient = matchQuotientColumn(column, coefficient.num.signum(), bounds, form, quotients) ?: continue
            val candidate = Division(row, quotient, column, lo, hi)
            singleCount++
            if (single == null) single = candidate
            if (Term.intVar(column) == Term.intVar(quotient) + 1) {
                adjacentCount++
                adjacent = candidate
            }
        }
        val chosen = when {
            adjacentCount == 1 -> adjacent
            singleCount == 1 -> single
            else -> null
        }
        if (chosen != null) out.add(chosen)
    }

    private fun indexRowQuotients(form: Form): RowQuotientIndex? {
        var byMagnitude: HashMap<BigInt, QuotientBucket>? = null
        var largestColumn = -1
        var largestMagnitude = BIG_ZERO
        var secondMagnitude = BIG_ZERO
        for ((column, coefficient) in form.terms) {
            control.polynomialSourceCheckpoint(1)
            val mag = coefficient.num.abs()
            if (mag < BIG_TWO) continue
            val map = byMagnitude ?: HashMap<BigInt, QuotientBucket>().also { byMagnitude = it }
            val sign = coefficient.num.signum()
            val bucket = map[mag]
            if (bucket == null) map[mag] = QuotientBucket(column, sign) else bucket.add(column, sign)
            if (mag > largestMagnitude) {
                secondMagnitude = largestMagnitude
                largestMagnitude = mag
                largestColumn = column
            } else if (mag > secondMagnitude) {
                secondMagnitude = mag
            }
        }
        return byMagnitude?.let { RowQuotientIndex(it, largestColumn, largestMagnitude, secondMagnitude) }
    }

    private fun matchQuotientColumn(
        remainder: Int,
        remainderSign: Int,
        bounds: DivisionBounds,
        form: Form,
        quotients: RowQuotientIndex,
    ): Int? {
        val lo = bounds.lower.getValue(remainder)
        val hi = bounds.upper.getValue(remainder)
        val exactDivisor = when {
            bounds.declaredLower[remainder] == BIG_ZERO ->
                bounds.declaredUpper[remainder]?.takeIf { it >= BIG_ONE }?.plus(BIG_ONE)
            lo >= BIG_ZERO && hi >= BIG_ONE -> hi + BIG_ONE
            else -> null
        }
        if (exactDivisor != null) {
            val bucket = quotients.byMagnitude[exactDivisor]
            if (bucket != null) {
                val matched = matchBucket(remainder, remainderSign, exactDivisor, form, bucket)
                if (matched != null) return matched
            }
        }
        val span = hi - lo
        return if (span < quotients.largestMagnitude && span >= quotients.secondMagnitude) {
            quotients.largestColumn
        } else {
            null
        }
    }

    private fun matchBucket(
        remainder: Int,
        remainderSign: Int,
        divisor: BigInt,
        form: Form,
        bucket: QuotientBucket,
    ): Int? {
        if (bucket.count == 1) return bucket.first
        val expectedId = Term.intVar(remainder) - 1
        if (expectedId >= 0) {
            val adjacent = Term.ofIntVar(expectedId)
            if (form.terms[adjacent]?.num?.abs() == divisor) return adjacent
        }
        return bucket.uniqueWithSign(remainderSign)
    }

    private fun isIntegerForm(form: Form): Boolean {
        if (!form.constant.isInteger) return false
        for ((column, coefficient) in form.terms) {
            control.polynomialSourceCheckpoint(1)
            if (!Term.isInt(column) || !coefficient.isInteger) return false
        }
        return true
    }

    private fun equateColumnDifference(left: Int, right: Int, difference: BigInt): Boolean {
        val diffForm = subtract(columnForm(left), columnForm(right))
        val form = Form(diffForm.terms, diffForm.constant - BigFraction.ofInteger(difference))
        if (form.terms.isEmpty()) {
            if (!form.constant.isZero) {
                session.assertRootClause(emptyList())
                return true
            }
            return false
        }
        val columns = form.terms.keys.toList()
        if (columns.size == 1) {
            val column = columns[0]
            val value = (form.constant * form.terms.getValue(column).reciprocal()).negated()
            recorder.row(Lit.NONE, intArrayOf(column), listOf(BigFraction.ONE), LinearOp.EQ, value)
            columnValues.put(column, value)
            return true
        }
        val first = minOf(columns[0], columns[1])
        val second = maxOf(columns[0], columns[1])
        val coeffFirst = form.terms.getValue(first)
        val coeffSecond = form.terms.getValue(second)
        val delta = (form.constant * coeffFirst.reciprocal()).negated()
        val key = first to second
        val previous = statedDifferences[key]
        if (previous != null) {
            if (previous != delta) {
                session.assertRootClause(emptyList())
                return true
            }
        } else {
            statedDifferences[key] = delta
            recorder.row(
                Lit.NONE,
                intArrayOf(first, second),
                listOf(coeffFirst, coeffSecond),
                LinearOp.EQ,
                form.constant.negated(),
            )
        }
        return equateZero(form)
    }

    private fun equateColumnConstant(column: Int, value: BigInt): Boolean {
        val target = BigFraction.ofInteger(value)
        val root = columnRoot(column)
        val existing = columnValues[root]
        if (existing != null) {
            if (existing != target) {
                session.assertRootClause(emptyList())
                return true
            }
            return false
        }
        recorder.row(Lit.NONE, intArrayOf(root), listOf(BigFraction.ONE), LinearOp.EQ, target)
        columnValues.put(root, target)
        return true
    }

    private fun euclideanMod(value: BigInt, modulus: BigInt): BigInt {
        val rem = value.remainderOf(modulus)
        return if (rem.signum() < 0) rem + modulus else rem
    }

    private fun equateProduct(left: Form, right: Form, result: Int): Boolean {
        val (number, other) = when {
            left.terms.isEmpty() -> left.constant to right
            right.terms.isEmpty() -> right.constant to left
            else -> return false
        }
        val terms = HashMap<Int, BigFraction>()
        for ((column, coefficient) in other.terms) terms.addTerm(column, coefficient * number)
        return equateZero(subtract(columnForm(result), Form(terms, other.constant * number)))
    }

    private fun equateBounds(): Boolean {
        val bounds = collectIntegerBounds(recorder.integerBounds())
        var changed = false
        for ((column, least) in bounds.lower) {
            if (least != bounds.upper[column]) continue
            columnValues.put(column, BigFraction.ofInteger(least))
            changed = true
        }
        return changed
    }

    private fun collectIntegerBounds(
        declared: IntBounds,
        onEqualityRow: ((ProblemRecorder.Row) -> Unit)? = null,
    ): IntegerBounds {
        val lower = HashMap<Int, BigInt>()
        val upper = HashMap<Int, BigInt>()
        fun bound(column: Int, least: BigInt?, greatest: BigInt?) {
            if (least != null) lower[column] = lower[column]?.let { maxOf(it, least) } ?: least
            if (greatest != null) upper[column] = upper[column]?.let { minOf(it, greatest) } ?: greatest
        }
        for (id in 0 until declared.size) {
            val column = columnRoot(Term.ofIntVar(id))
            if (columnValues[column] == null) {
                bound(column, declared.lowerAsBigInteger(id), declared.upperAsBigInteger(id))
            }
        }
        recorder.forEachRow { row, guard, relation, strict ->
            if (guard != Lit.NONE) return@forEachRow
            if (relation == LinearOp.EQ) {
                if (onEqualityRow != null && row.columns.size >= 2) onEqualityRow(row)
                return@forEachRow
            }
            val form = formOf(row)
            val column = form.terms.keys.singleOrNull()
            val isBound = relation == LinearOp.LE || relation == LinearOp.GE
            if (!isBound || column == null || !Term.isInt(column)) return@forEachRow
            val coefficient = form.terms.getValue(column)
            val limit = (form.constant * coefficient.reciprocal()).negated()
            val slack = if (strict && limit.isInteger) BIG_ONE else BIG_ZERO
            if ((relation == LinearOp.LE) == (coefficient.signum() > 0)) {
                bound(column, null, limit.floorInteger() - slack)
            } else {
                bound(column, limit.ceilInteger() + slack, null)
            }
        }
        return IntegerBounds(lower, upper)
    }

    fun isConstant(value: Any): Boolean = when (value) {
        is Form -> value.terms.isEmpty()
        is SmtArrayNode -> false
        is SmtDatatypeNode -> value.isGround
        else -> (value as List<*>).all { it == session.trueLiteral || it == session.falseLiteral }
    }

    // Learns that two terms other than arrays and constructor terms are equal.
    fun equate(left: SmtTerm, right: SmtTerm) {
        val first = valueOf(left)
        val second = valueOf(right)
        if (first is Form) {
            equateZero(subtract(first, second as Form))
        } else {
            val literals = second as List<*>
            for ((index, literal) in (first as List<*>).withIndex()) {
                equateLiterals(literal as Int, literals[index] as Int)
            }
        }
    }

    // Reads the statements that keep two terms apart. The equalities have to be known by then.
    fun noteDifferences() {
        recorder.forEachRow { row, guard, relation, strict ->
            if (guard == Lit.NONE && (relation == LinearOp.NE || strict)) nonzero += scaled(formOf(row))
        }
        session.forEachComparedWords { left, right, equal ->
            val isRefuted = session.resolveRootLiteral(equal) == session.falseLiteral
            if (isRefuted) noteDifferentWords(wordOf(left), wordOf(right))
        }
        for (equality in session.recordedArrays.equalities) {
            if (truthOf(equality.truth) == false) {
                differentArrays += equality.left.resolved() to equality.right.resolved()
            }
        }
        for ((group, columns) in recorder.distinctGroups.withIndex()) {
            for (column in columns) {
                control.polynomialSourceCheckpoint(1)
                groups.getOrPut(columnForm(column)) { ArrayList() } += group
            }
        }
        var nextGroup = recorder.distinctGroups.size
        for (operands in recorder.affineDistinctGroups) {
            val group = nextGroup++
            for (operand in operands) {
                control.polynomialSourceCheckpoint(operand.size.toLong() + 1L)
                groups.getOrPut(formOf(operand.references, operand.coefficients, operand.constant)) {
                    ArrayList()
                } += group
            }
        }
    }

    // Whether two values of one sort differ in every model.
    fun differ(left: Any, right: Any): Boolean {
        if (left is Form) {
            val difference = subtract(left, right as Form)
            if (difference.terms.isEmpty()) return !difference.constant.isZero
            return scaled(difference) in nonzero || groups[left].orEmpty().any { it in groups[right].orEmpty() }
        }
        if (left is SmtArrayNode) return left to right in differentArrays || right to left in differentArrays
        if (left is SmtDatatypeNode) {
            return numbersDiffer(left, right as SmtDatatypeNode) || contentsDiffer(left, right)
        }
        return wordsDiffer(left as List<*>, right as List<*>)
    }

    // Whether two nodes have different constructors, or the same with a field that differs.
    fun contentsDiffer(left: SmtDatatypeNode, right: SmtDatatypeNode): Boolean {
        val pending = arrayListOf(left to right)
        val seen = HashSet<Pair<SmtDatatypeNode, SmtDatatypeNode>>()
        while (pending.isNotEmpty()) {
            control.polynomialSourceCheckpoint(1)
            val pair = pending.removeAt(pending.lastIndex)
            val (first, second) = pair
            if (first === second || !seen.add(pair)) continue
            if (seen.size > 1 && numbersDiffer(first, second)) return true
            val constructor = first.constructor
            if (constructor < 0 || second.constructor < 0) continue
            if (constructor != second.constructor) return true
            for (index in first.layout.constructors[constructor].fields.indices) {
                val position = SmtDatatypePosition(constructor, index)
                val firstField = valueOf(first.fields[position] ?: continue)
                val secondField = valueOf(second.fields[position] ?: continue)
                if (firstField is SmtDatatypeNode) pending += firstField to secondField as SmtDatatypeNode
                else if (differ(firstField, secondField)) return true
            }
        }
        return false
    }

    private fun numbersDiffer(left: SmtDatatypeNode, right: SmtDatatypeNode): Boolean {
        val first = left.number ?: return false
        val second = right.number ?: return false
        return differ(valueOf(first), valueOf(second))
    }

    private fun noteDifferentWords(left: List<Int>, right: List<Int>) {
        val pairs = left.indices.filter { left[it] != right[it] }.mapTo(HashSet()) { pairOf(left[it], right[it]) }
        for (pair in pairs) differentLiterals.getOrPut(pair) { ArrayList() }.add(pairs)
    }

    // Words also differ when all the literals that make two known words differ stand against each other in them, as in
    // extensions of the two and in words that hold them as a part.
    private fun wordsDiffer(left: List<*>, right: List<*>): Boolean {
        if (left.indices.any { left[it] == Lit.negate(right[it] as Int) }) return true
        if (differentLiterals.isEmpty()) return false
        if (left.indices.none { pairOf(left[it] as Int, right[it] as Int) in differentLiterals }) return false
        val pairs = left.indices.mapTo(HashSet()) { pairOf(left[it] as Int, right[it] as Int) }
        return pairs.any { pair -> differentLiterals[pair].orEmpty().any { pairs.containsAll(it) } }
    }

    // One number for `left != right` and for each way to write it.
    private fun pairOf(left: Int, right: Int): Long {
        var first = minOf(left, right)
        var second = maxOf(left, right)
        if (!Lit.isPositive(first)) {
            first = Lit.negate(first)
            second = Lit.negate(second)
        }
        return (first.toLong() shl Int.SIZE_BITS) or second.toLong()
    }

    // The values that are one of [elements] in every model: those, and any that a clause compares with nothing else.
    fun listedValues(elements: Map<SmtTermSort, Map<Any, SmtTerm>>): MutableSet<Any> {
        val listed = elements.values.flatMapTo(HashSet<Any>()) { it.keys }
        val comparisons = MutableIntObjectMap<Pair<Any, Any>>()
        recorder.forEachRow { row, guard, relation, _ ->
            val isComparison = guard != Lit.NONE && relation == LinearOp.EQ && row.columns.size == 2 &&
                row.bound.isZero && row.coefficients[0] == row.coefficients[1].negated()
            if (isComparison) comparisons.put(guard, columnForm(row.columns[0]) to columnForm(row.columns[1]))
        }
        val ofElements = HashSet(listed)
        recorder.forEachClause { clause ->
            val first = comparisons[clause[0]] ?: return@forEachClause
            for (value in listOf(first.first, first.second)) {
                val chosen = clause.all { literal ->
                    val sides = comparisons[literal] ?: return@all false
                    (sides.first == value && sides.second in ofElements) ||
                        (sides.second == value && sides.first in ofElements)
                }
                if (chosen) listed += value
            }
        }
        return listed
    }

    private fun wordOf(literals: IntArray): List<Int> = List(literals.size) { rootOf(literals[it]) }

    private fun rootOf(literal: Int): Int {
        var root = session.resolveRootLiteral(literal)
        while (true) {
            val parent = literalParents.getOrDefault(Lit.variable(root), Lit.NONE)
            if (parent == Lit.NONE) break
            root = session.resolveRootLiteral(if (Lit.isPositive(root)) parent else Lit.negate(parent))
        }
        val variable = Lit.variable(literal)
        if (Lit.variable(root) != variable) {
            literalParents.put(variable, if (Lit.isPositive(literal)) root else Lit.negate(root))
        }
        return root
    }

    private fun equateLiterals(left: Int, right: Int) {
        control.polynomialSourceCheckpoint(1)
        val first = rootOf(left)
        val second = rootOf(right)
        if (Lit.variable(first) == Lit.variable(second)) return
        // The constant stays a root.
        val (child, parent) = if (first == session.trueLiteral || first == session.falseLiteral) second to first
        else first to second
        literalParents.put(Lit.variable(child), if (Lit.isPositive(child)) parent else Lit.negate(parent))
    }

    private fun columnRoot(column: Int): Int {
        var root = column
        while (true) root = columnParents.getOrDefault(root, -1).takeIf { it >= 0 } ?: break
        if (root != column) columnParents.put(column, root)
        return root
    }

    // Learns from a form that is zero in every model that one column is a constant or that two are equal, and answers
    // whether it did.
    private fun equateZero(form: Form): Boolean {
        control.polynomialSourceCheckpoint(1)
        val columns = form.terms.keys.toList()
        if (columns.size == 1) {
            columnValues.put(columns[0], (form.constant * form.terms.getValue(columns[0]).reciprocal()).negated())
            return true
        }
        val isEquality = columns.size == 2 && form.constant.isZero &&
            form.terms.getValue(columns[0]) == form.terms.getValue(columns[1]).negated()
        if (isEquality) columnParents.put(columns[0], columns[1])
        return isEquality
    }

    private fun columnForm(column: Int): Form = formOf(intArrayOf(column), listOf(BigFraction.ONE), BigFraction.ZERO)

    private fun formOf(row: ProblemRecorder.Row): Form = formOf(row.columns, row.coefficients, row.bound.negated())

    private fun formOf(columns: IntArray, coefficients: List<BigFraction>, constant: BigFraction): Form {
        val terms = HashMap<Int, BigFraction>()
        var sum = constant
        for ((index, column) in columns.withIndex()) {
            val root = columnRoot(column)
            val value = columnValues[root]
            if (value == null) terms.addTerm(root, coefficients[index]) else sum += coefficients[index] * value
        }
        return Form(terms, sum)
    }

    private fun subtract(left: Form, right: Form): Form {
        val terms = HashMap(left.terms)
        for ((column, coefficient) in right.terms) terms.addTerm(column, coefficient.negated())
        return Form(terms, left.constant - right.constant)
    }

    // The form up to a factor, so that one form stands for all that are zero at the same points.
    private fun scaled(form: Form): Form {
        val first = form.terms.keys.minOrNull() ?: return form
        val scale = form.terms.getValue(first).reciprocal()
        return Form(form.terms.mapValues { (_, coefficient) -> coefficient * scale }, form.constant * scale)
    }

    private fun HashMap<Int, BigFraction>.addTerm(column: Int, coefficient: BigFraction) {
        val sum = (this[column] ?: BigFraction.ZERO) + coefficient
        if (sum.isZero) remove(column) else this[column] = sum
    }

    private companion object {
        val BIG_TWO: BigInt = bigIntOf(2L)
    }
}
