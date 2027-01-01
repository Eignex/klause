package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs

// Keeps what a lowering states as the factors of a problem: clauses, linear rows, distinct columns and products, over
// Booleans and integer and real columns that are each numbered in the order they were asked for. A clause of one
// literal fixes it, and later clauses are stated over what is still open. The clauses that fix literals stay, so the
// recorded factors have the models of all that was stated.
@InternalKlauseApi
class ProblemRecorder(
    private val control: ExecutionControl,
    private val maxClauses: Int = RECORDED_CLAUSE_LIMIT,
    private val maxClauseLiterals: Int = RECORDED_CLAUSE_LITERAL_LIMIT,
) {
    init {
        require(maxClauses >= 0) { "maxClauses must be non-negative" }
        require(maxClauseLiterals >= 0) { "maxClauseLiterals must be non-negative" }
    }

    // The size of each clause, then its literals. Wide words state tens of millions of clauses, and an object for each
    // takes several times the memory.
    private val clauses = IntArrayList()
    private var clauseCount = 0
    private var lastClause = 0

    // The truth value of each variable that a clause fixed.
    private var truths = ByteArray(0)

    // Each row as its number of terms, its guard and its body: the relation, the bound, and the column and coefficient
    // of each term. A bound and a coefficient are positions in [numbers].
    private val rows = IntArrayList()
    private val numbers = ArrayList<BigFraction>()
    private val numberPositions = HashMap<BigFraction, Int>()

    // The literal of each atom by its body.
    private val atoms = HashMap<List<Int>, Int>()

    // Tagged columns keep the numeric namespace of each operand and result.
    private val products = IntArrayList()
    private val productColumns = MutableLongIntMap()

    private val absEntries = IntArrayList()
    private val absColumns = MutableIntIntMap()

    // Two literals after each other that two clauses in a row made equal.
    private val equalLiterals = IntArrayList()

    private val distinctColumns = ArrayList<IntArray>()
    private val affineDistincts = ArrayList<List<AllDifferent.Operand>>()
    private val reifiedDistincts = ArrayList<ReifiedDistinct>()
    private val reifiedAffineDistincts = ArrayList<ReifiedAffineDistinct>()
    private val xors = ArrayList<Xor>()

    private val lowerBounds = LongArrayList()
    private val upperBounds = LongArrayList()
    private val openIntegers = IntArrayList()

    var variableCount = 0
        private set

    var hasEmptyIntBound = false
        private set

    var hasEmptyClause = false
        private set

    val integerCount: Int get() = lowerBounds.size

    var realCount = 0
        private set

    // The tagged integer columns of each group that takes different values in every model.
    val distinctGroups: List<IntArray> get() = distinctColumns

    // The exact affine operand groups that take pairwise distinct values in every model.
    val affineDistinctGroups: List<List<AllDifferent.Operand>> get() = affineDistincts

    // The positive literal of a new variable.
    fun allocate(): Int {
        control.polynomialSourceCheckpoint(1)
        if (variableCount > Lit.MAX_VARIABLE) {
            throw PolynomialSourceRepresentationDeclined("Boolean variables exceed representable count")
        }
        if (variableCount == truths.size) {
            truths = truths.copyOf(minOf(truths.size * 2L + 1L, Lit.MAX_BOOL_VARS.toLong()).toInt())
        }
        return Lit.make(variableCount++, true)
    }

    // A new integer column. It is open unless both of its bounds fit a machine word, and then rows state the bounds.
    fun integer(lower: BigInt? = null, upper: BigInt? = null): Int {
        control.polynomialSourceCheckpoint(1)
        val column = lowerBounds.size
        if (column > Term.MAX_COLUMN) {
            throw PolynomialSourceRepresentationDeclined("integer variables exceed representable count")
        }
        if (lower != null && upper != null && lower.fitsLong() && upper.fitsLong()) {
            lowerBounds.add(lower.toLongExact())
            upperBounds.add(upper.toLongExact())
            return column
        }
        lowerBounds.add(Long.MIN_VALUE)
        upperBounds.add(Long.MAX_VALUE)
        openIntegers.add(column)
        val terms = intArrayOf(Term.ofIntVar(column))
        val unit = listOf(BigFraction.ONE)
        if (lower != null) row(Lit.NONE, terms, unit, LinearOp.GE, BigFraction.ofInteger(lower))
        if (upper != null) row(Lit.NONE, terms, unit, LinearOp.LE, BigFraction.ofInteger(upper))
        return column
    }

    // Moves the bounds of a column that was asked for with two bounds within a machine word.
    fun setBounds(column: Int, lower: Long, upper: Long) {
        lowerBounds[column] = lower
        upperBounds[column] = upper
    }

    // A new real column without bounds.
    fun real(): Int {
        control.polynomialSourceCheckpoint(1)
        if (realCount > Term.MAX_COLUMN) {
            throw PolynomialSourceRepresentationDeclined("real variables exceed representable count")
        }
        return realCount++
    }

    // Products use tagged columns. The integer operand of a mixed product comes first, so the second
    // operand always has the result's numeric type.
    fun product(left: Int, right: Int): Int {
        val swap = if (Term.isReal(left) == Term.isReal(right)) {
            Term.payload(left) > Term.payload(right)
        } else Term.isReal(left)
        if (swap) return product(right, left)
        val key = binaryKey(left, right)
        val known = productColumns.getOrDefault(key, Lit.NONE)
        if (known != Lit.NONE) return known
        val result = newColumnLike(right)
        productColumns.put(key, result)
        products.addAll(intArrayOf(left, right, result))
        return result
    }

    // The tagged column of `|operand|`.
    fun abs(operand: Int): Int {
        val known = absColumns.getOrDefault(operand, Lit.NONE)
        if (known != Lit.NONE) return known
        val result = newColumnLike(operand)
        absColumns.put(operand, result)
        absEntries.addAll(intArrayOf(operand, result))
        return result
    }

    private fun newColumnLike(ref: Int): Int =
        if (Term.isReal(ref)) Term.ofRealVar(real()) else Term.ofIntVar(integer())

    // The literal that holds exactly when `Σ coefficients·columns relation bound` does, for distinct columns with
    // coefficients other than zero. Comparisons that differ by a factor, or that negate each other, share a variable.
    fun atom(
        columns: IntArray,
        coefficients: List<BigFraction>,
        relation: LinearOp,
        bound: BigFraction,
        strict: Boolean = false,
    ): Int {
        require(relation == LinearOp.LE || relation == LinearOp.EQ) { "an atom is an upper bound or an equality" }
        val order = columns.indices.sortedBy { columns[it] }
        val leading = coefficients[order[0]]
        val scale = leading.reciprocal()
        // A negative scale turns `≤` into `≥`, which is the negation of `<`.
        val mirrored = relation == LinearOp.LE && scale.signum() < 0
        val body = bodyOf(
            IntArray(order.size) { columns[order[it]] },
            order.map { coefficients[it] * scale },
            relation,
            bound * scale,
            strict != mirrored,
        )
        val literal = atoms.getOrPut(body.asList()) { allocate().also { record(it, body) } }
        return if (mirrored) Lit.negate(literal) else literal
    }

    // States the row, or with a [guard] other than [Lit.NONE] that the guard holds exactly when the row does.
    fun row(
        guard: Int,
        columns: IntArray,
        coefficients: List<BigFraction>,
        relation: LinearOp,
        bound: BigFraction,
        strict: Boolean = false,
    ) = record(guard, bodyOf(columns, coefficients, relation, bound, strict))

    // States that the tagged integer [columns] all take different values.
    fun distinct(columns: IntArray) {
        control.polynomialSourceCheckpoint(columns.size.toLong())
        distinctColumns.add(columns)
    }

    // States that exact affine [operands] all take pairwise distinct values.
    fun distinctAffine(operands: List<AllDifferent.Operand>) {
        control.polynomialSourceCheckpoint(operands.size.toLong())
        affineDistincts.add(operands)
    }

    // Reifies pairwise distinctness of exact affine [operands], returning the activator literal.
    fun reifiedAffineDistinct(operands: List<AllDifferent.Operand>): Int {
        require(operands.size >= 2) { "reified distinct needs at least two operands" }
        control.polynomialSourceCheckpoint(operands.size.toLong())
        val activatorLit = allocate()
        reifiedAffineDistincts.add(ReifiedAffineDistinct(operands, activatorLit))
        return activatorLit
    }

    // States a parity constraint over Boolean [literals].
    fun xor(literals: IntArray, targetParity: Int) {
        control.polynomialSourceCheckpoint(literals.size.toLong())
        xors.add(Xor(literals, targetParity))
    }

    // On the false branch two different positions must select the same value. The witness spans
    // the bounds of all the bounded integer columns that represent these words.
    fun reifiedDistinct(columns: IntArray): Int {
        require(columns.size >= 2) { "reified distinct needs at least two columns" }
        control.polynomialSourceCheckpoint(columns.size.toLong())
        val vars = IntArray(columns.size) { Term.intVar(columns[it]) }
        val dLit = allocate()
        val lastPos = bigIntOf(vars.lastIndex.toLong())
        val p = integer(BIG_ZERO, lastPos)
        val q = integer(BIG_ZERO, lastPos)
        val witness = integer(bigIntOf(vars.minOf { lowerBounds[it] }), bigIntOf(vars.maxOf { upperBounds[it] }))
        reifiedDistincts.add(ReifiedDistinct(vars, dLit, p, q, witness))
        return dLit
    }

    // The constant [literal] was fixed to, where [one] is the true literal, or [literal] itself.
    fun resolve(literal: Int, one: Int): Int = when (truth(literal)) {
        OPEN -> literal
        TRUE -> one
        else -> Lit.negate(one)
    }

    // Answers false when the clauses before this one refute it.
    fun add(literals: IntArray): Boolean {
        control.polynomialSourceCheckpoint(1)
        val open = countOpen(literals.size) { literals[it] }
        if (open < 0) return true
        if (open == 0) return false
        val clauseLiterals = (clauses.size - clauseCount).toLong()
        if (clauses.size.toLong() + open + 1L > Int.MAX_VALUE) {
            throw PolynomialSourceRepresentationDeclined("recorded clauses exceed representable size")
        }
        if (clauseCount >= maxClauses || clauseLiterals + open > maxClauseLiterals.toLong()) {
            throw RecordedClauseLimitExceeded("recorded clauses exceed eager lowering limit")
        }
        val start = clauses.size
        clauses.add(open)
        if (open == literals.size) {
            clauses.addAll(literals)
        } else {
            for (literal in literals) if (truth(literal) == OPEN) clauses.add(literal)
        }
        if (open == 1) fix(clauses.last())
        if (open == 2) {
            val a = clauses[start + 1]
            val b = clauses[start + 2]
            if (followsConverse(a, b)) equalLiterals.addAll(intArrayOf(a, Lit.negate(b)))
        }
        lastClause = start
        clauseCount++
        return true
    }

    // A satisfied clause needs no recording, while a clause with zero open literals is a conflict.
    private inline fun countOpen(size: Int, literalAt: (Int) -> Int): Int {
        var open = 0
        for (i in 0 until size) {
            when (truth(literalAt(i))) {
                TRUE -> return -1
                OPEN -> open++
            }
        }
        return open
    }

    private fun fix(literal: Int) {
        truths[Lit.variable(literal)] = if (Lit.isPositive(literal)) TRUE else FALSE
    }

    fun integerBounds(boundCancellation: ExecutionControl = ExecutionControl.Never): IntBounds {
        val lo = lowerBounds.toLongArray()
        val hi = upperBounds.toLongArray()
        val openLo = openIntegerBits()
        val openHi = openIntegerBits()
        if (lo.isNotEmpty() && !boundCancellation()) {
            tightenIntegerBounds(lo, hi, openLo, openHi, boundCancellation)
        }
        return IntBounds.fromModelBounds(
            lo, hi, openLo?.takeIf { it.cardinality() > 0 }, openHi?.takeIf { it.cardinality() > 0 },
        )
    }

    private fun tightenIntegerBounds(
        lo: LongArray,
        hi: LongArray,
        openLo: Bits?,
        openHi: Bits?,
        boundCancellation: ExecutionControl,
    ) {
        hasEmptyIntBound = false
        val productResults = BooleanArray(integerCount)
        for (i in 2 until products.size step 3) {
            if (Term.isInt(products[i])) productResults[Term.intVar(products[i])] = true
        }
        val bounds = IntBounds.Tightening(lo, hi, openLo, openHi)
        fun tightenLower(col: Int, value: Long) {
            if (openHi?.get(col) != true && value > hi[col]) hasEmptyIntBound = true else bounds.atLeast(col, value)
        }
        fun tightenUpper(col: Int, value: Long) {
            if (openLo?.get(col) != true && value < lo[col]) hasEmptyIntBound = true else bounds.atMost(col, value)
        }
        fun singleIntBounds(
            coeff: BigFraction,
            relation: LinearOp,
            rhsBound: BigFraction,
            strict: Boolean,
        ): Pair<Long?, Long?> {
            val rhs = rhsBound * coeff.reciprocal()
            val effectiveOp = if (coeff.signum() < 0) relation.mirrored() else relation
            val upper = if (effectiveOp == LinearOp.LE || effectiveOp == LinearOp.EQ) {
                val bound = if (strict) rhs.ceilInteger() - BIG_ONE else rhs.floorInteger()
                if (bound.fitsLong()) bound.toLongExact() else null
            } else null
            val lower = if (effectiveOp == LinearOp.GE || effectiveOp == LinearOp.EQ) {
                val bound = if (strict) rhs.floorInteger() + BIG_ONE else rhs.ceilInteger()
                if (bound.fitsLong()) bound.toLongExact() else null
            } else null
            return lower to upper
        }
        val guardedBounds = HashMap<Int, Triple<Int, Long?, Long?>>()
        var cancelled = false
        forEachRow { row, guard, relation, strict ->
            if (cancelled) return@forEachRow
            if (boundCancellation()) {
                cancelled = true
                return@forEachRow
            }
            if (row.columns.size != 1 || !Term.isInt(row.columns[0])) return@forEachRow
            val c = row.coefficients[0]
            if (c.isZero) return@forEachRow
            val col = Term.intVar(row.columns[0])
            if (productResults[col]) return@forEachRow
            if (guard == Lit.NONE) {
                if (relation == LinearOp.NE) return@forEachRow
                val (lower, upper) = singleIntBounds(c, relation, row.bound, strict)
                if (upper != null) tightenUpper(col, upper)
                if (lower != null) tightenLower(col, lower)
            } else {
                fun recordGuarded(lit: Int, op: LinearOp, isStrict: Boolean) {
                    if (op == LinearOp.NE) return
                    val (lower, upper) = singleIntBounds(c, op, row.bound, isStrict)
                    if (lower != null || upper != null) guardedBounds[lit] = Triple(col, lower, upper)
                }
                recordGuarded(guard, relation, strict)
                val negated = relation.complemented()
                recordGuarded(Lit.negate(guard), negated, (negated == LinearOp.LE || negated == LinearOp.GE) && !strict)
            }
        }
        if (cancelled) return
        if (guardedBounds.isNotEmpty()) {
            forEachClause { lits ->
                if (cancelled) return@forEachClause
                if (boundCancellation()) {
                    cancelled = true
                    return@forEachClause
                }
                if (lits.size < 2) return@forEachClause
                val first = guardedBounds[lits[0]] ?: return@forEachClause
                val col = first.first
                var minLo = first.second
                var maxHi = first.third
                for (i in 1 until lits.size) {
                    val (entryCol, entryLo, entryHi) = guardedBounds[lits[i]] ?: return@forEachClause
                    if (entryCol != col) return@forEachClause
                    minLo = if (minLo != null && entryLo != null) minOf(minLo, entryLo) else null
                    maxHi = if (maxHi != null && entryHi != null) maxOf(maxHi, entryHi) else null
                    if (minLo == null && maxHi == null) return@forEachClause
                }
                if (minLo != null) tightenLower(col, minLo)
                if (maxHi != null) tightenUpper(col, maxHi)
            }
            if (cancelled) return
        }
        fun finite(col: Int): Boolean = openLo?.get(col) != true && openHi?.get(col) != true && lo[col] <= hi[col]
        for (start in 0 until absEntries.size step 2) {
            if (boundCancellation()) return
            if (Term.isReal(absEntries[start])) continue
            val operand = Term.intVar(absEntries[start])
            val result = Term.intVar(absEntries[start + 1])
            tightenLower(result, 0L)
            if (!finite(operand) || lo[operand] == Long.MIN_VALUE) continue
            val opLo = lo[operand]
            val opHi = hi[operand]
            val absLo = when {
                opLo > 0L -> opLo
                opHi < 0L -> -opHi
                else -> 0L
            }
            val absHi = maxOf(abs(opLo), abs(opHi))
            tightenLower(result, absLo)
            tightenUpper(result, absHi)
        }
        for (start in 0 until products.size step 3) {
            if (boundCancellation()) return
            if (Term.isReal(products[start + 2])) continue
            val left = Term.intVar(products[start])
            val right = Term.intVar(products[start + 1])
            val result = Term.intVar(products[start + 2])
            if (!finite(left) || !finite(right)) continue
            val range = productBounds(lo[left], hi[left], lo[right], hi[right]) ?: continue
            if (range.first != Long.MIN_VALUE) {
                tightenLower(result, range.first)
                tightenUpper(result, range.last)
            }
        }
    }

    // Propagates any unit clauses fixed after earlier clauses were recorded, simplifying or dropping clauses that
    // are already satisfied by fixed literals so decoupled components stay independent.
    fun propagateUnits() {
        hasEmptyClause = false
        while (true) {
            var fixedNew = false
            val nextClauses = IntArrayList(clauses.size)
            var nextCount = 0
            eachClause { start, size ->
                control.polynomialSourceCheckpoint(1)
                val open = countOpen(size) { clauses[start + it] }
                if (open == 0) {
                    hasEmptyClause = true
                    return
                }
                // Unit clauses must survive even when their own assignment satisfies them.
                if (open < 0 && size != 1) return@eachClause
                nextClauses.add(if (size == 1) 1 else open)
                for (i in start until start + size) {
                    val lit = clauses[i]
                    if (size == 1 || open == size || truth(lit) == OPEN) nextClauses.add(lit)
                }
                if (open == 1) {
                    fix(nextClauses.last())
                    fixedNew = true
                }
                nextCount++
            }
            clauses.clear()
            clauses.addAll(nextClauses)
            clauseCount = nextCount
            if (!fixedNew) break
        }
    }

    // Drops the leading fixed-true Boolean variable (var 0) and its unit clause when no other recorded statement
    // references it, shifting all remaining Boolean variable indices down by 1.
    fun stripLeadingTrue(): Boolean {
        if (variableCount <= 0 || clauseCount <= 0 || truths[0] != TRUE) return false
        if (clauses.size < 2 || clauses[0] != 1 || clauses[1] != Lit.make(0, true)) return false
        eachClause(from = 2) { start, size ->
            for (i in start until start + size) if (Lit.variable(clauses[i]) == 0) return false
        }
        eachRow { start ->
            val guard = rows[start + 1]
            if (guard != Lit.NONE && Lit.variable(guard) == 0) return false
        }
        for (xor in xors) {
            for (lit in xor.literals) if (Lit.variable(lit) == 0) return false
        }
        for (entry in reifiedDistincts) {
            if (Lit.variable(entry.activatorLit) == 0) return false
        }
        for (entry in reifiedAffineDistincts) {
            if (Lit.variable(entry.activatorLit) == 0) return false
        }
        var dst = 0
        eachClause(from = 2) { start, size ->
            clauses[dst++] = size
            for (i in start until start + size) clauses[dst++] = clauses[i] - 2
        }
        clauses.truncateTo(dst)
        clauseCount--
        eachRow { start ->
            val guard = rows[start + 1]
            if (guard != Lit.NONE) rows[start + 1] = guard - 2
        }
        for (i in xors.indices) {
            val xor = xors[i]
            xors[i] = Xor(IntArray(xor.literals.size) { xor.literals[it] - 2 }, xor.targetParity)
        }
        for (entry in reifiedDistincts) entry.activatorLit -= 2
        for (entry in reifiedAffineDistincts) entry.activatorLit -= 2
        for (v in 0 until variableCount - 1) truths[v] = truths[v + 1]
        truths[variableCount - 1] = OPEN
        variableCount--
        atoms.clear()
        return true
    }

    // Pairs of literals that are equal in every model because an equality of theirs was stated.
    fun forEachEqualLiterals(action: (left: Int, right: Int) -> Unit) {
        for (index in 0 until equalLiterals.size step 2) action(equalLiterals[index], equalLiterals[index + 1])
    }

    fun forEachClause(action: (literals: IntArray) -> Unit) {
        eachClause { start, size ->
            control.polynomialSourceCheckpoint(1)
            action(IntArray(size) { clauses[start + it] })
        }
    }

    private inline fun eachClause(from: Int = 0, action: (start: Int, size: Int) -> Unit) {
        var next = from
        while (next < clauses.size) {
            val size = clauses[next]
            action(next + 1, size)
            next += size + 1
        }
    }

    // The products as the tagged columns of both operands and of the result.
    fun forEachProduct(action: (left: Int, right: Int, result: Int) -> Unit) {
        for (start in 0 until products.size step 3) {
            control.polynomialSourceCheckpoint(1)
            action(products[start], products[start + 1], products[start + 2])
        }
    }

    // The recorded clauses in the order they were stated, then the rows, the distinct columns and the products. A row
    // whose sides need literals of their own allocates them here, so [variableCount] is final only afterwards.
    fun factors(): Array<Factor> {
        val arithmetic = ArrayList<Factor>()
        forEachRow { row, guard, relation, strict -> addRow(row, guard, relation, strict, arithmetic) }
        addDistinctTo(arithmetic)
        addReifiedDistinctsTo(arithmetic)
        forEachProduct { left, right, result ->
            arithmetic += when {
                Term.isInt(result) -> Product(Term.intVar(left), Term.intVar(right), Term.intVar(result))
                Term.isInt(left) -> Product.mixed(Term.intVar(left), Term.realVar(right), Term.realVar(result))
                else -> Product.real(Term.realVar(left), Term.realVar(right), Term.realVar(result))
            }
        }
        for (i in 0 until absEntries.size step 2) {
            control.polynomialSourceCheckpoint(1)
            val a = absEntries[i]
            val b = absEntries[i + 1]
            arithmetic += if (Term.isReal(a)) {
                Abs.real(Term.realVar(a), Term.realVar(b))
            } else Abs(Term.intVar(a), Term.intVar(b))
        }
        arithmetic.addAll(xors)
        val factors = arrayOfNulls<Factor>(clauseCount + arithmetic.size)
        var size = 0
        forEachClause { factors[size++] = Clause(it) }
        for (factor in arithmetic) {
            control.polynomialSourceCheckpoint(1)
            factors[size++] = factor
        }
        return factors.requireNoNulls()
    }

    // Lets go of the clauses and the rows, which a caller that still reads the terms over them has no use for.
    fun release() {
        for (statements in listOf(clauses, rows, equalLiterals, absEntries)) {
            statements.clear()
            statements.trim()
        }
        truths = ByteArray(0)
        clauseCount = 0
        atoms.clear()
        absColumns.clear()
        affineDistincts.clear()
        reifiedDistincts.clear()
        reifiedAffineDistincts.clear()
        xors.clear()
    }

    private inline fun eachRow(action: (start: Int) -> Unit) {
        var next = 0
        while (next < rows.size) {
            action(next)
            next += ROW_HEADER + 2 * rows[next]
        }
    }

    // The rows with the guard that decides them, or [Lit.NONE] for one that holds in every model. A guard that is fixed
    // leaves the row, or its negation, without a guard. The routes that prove bounds read those.
    fun forEachRow(action: (row: Row, guard: Int, relation: LinearOp, strict: Boolean) -> Unit) {
        eachRow { next ->
            val size = rows[next]
            control.polynomialSourceCheckpoint(size.toLong())
            val terms = next + ROW_HEADER
            val row = Row(
                IntArray(size) { rows[terms + 2 * it] },
                List(size) { numbers[rows[terms + 2 * it + 1]] },
                numbers[rows[next + 3]],
            )
            val guard = rows[next + 1]
            val relation = LinearOp.entries[rows[next + 2] shr 1]
            val strict = (rows[next + 2] and 1) == 1
            val truth = if (guard == Lit.NONE) TRUE else truth(guard)
            if (truth == OPEN) {
                action(row, guard, relation, strict)
                return@eachRow
            }
            val stated = if (truth == TRUE) relation else relation.complemented()
            val ordered = stated == LinearOp.LE || stated == LinearOp.GE
            action(row, Lit.NONE, stated, ordered && strict != (truth == FALSE))
        }
    }

    private fun addRow(row: Row, guard: Int, relation: LinearOp, strict: Boolean, factors: MutableList<Factor>) {
        if (guard != Lit.NONE && relation == LinearOp.EQ && row.excludesBySide) {
            val (atMost, atLeast) = addSides(row, factors)
            factors += Clause(intArrayOf(Lit.negate(guard), atMost))
            factors += Clause(intArrayOf(Lit.negate(guard), atLeast))
            factors += Clause(intArrayOf(Lit.negate(atMost), Lit.negate(atLeast), guard))
        } else if (guard == Lit.NONE && relation == LinearOp.NE && row.hasRealColumn) {
            val (atMost, atLeast) = addSides(row, factors)
            factors += Clause(intArrayOf(Lit.negate(atMost), Lit.negate(atLeast)))
        } else {
            factors += row.factor(relation, strict, guard)
        }
    }

    private fun addDistinctTo(factors: MutableList<Factor>) {
        for (columns in distinctColumns) {
            control.polynomialSourceCheckpoint(columns.size.toLong())
            factors += AllDifferent(IntArray(columns.size) { Term.intVar(columns[it]) })
        }
        for (operands in affineDistincts) {
            control.polynomialSourceCheckpoint(operands.size.toLong())
            factors += AllDifferent(operands)
        }
    }

    private fun addReifiedDistinctsTo(factors: MutableList<Factor>) {
        for (entry in reifiedDistincts) {
            control.polynomialSourceCheckpoint(entry.vars.size.toLong())
            val guard = entry.activatorLit
            val state = truth(guard)
            if (state == TRUE) {
                factors += AllDifferent(entry.vars)
                continue
            }
            if (state == OPEN) factors += AllDifferent(entry.vars, presents = IntArray(entry.vars.size) { guard })
            val cells = LongArray(entry.vars.size) { entry.vars[it].toLong() }
            val p = entry.p
            val q = entry.q
            factors += Element(p, entry.witness, cells, arrIsVars = true, indexOffset = 0)
            factors += Element(q, entry.witness, cells, arrIsVars = true, indexOffset = 0)
            factors += Linear(intArrayOf(1, -1), intArrayOf(p, q), LinearOp.LE, if (state == FALSE) -1 else 0)
            if (state == OPEN) factors += Linear.reified(guard, intArrayOf(1, -1), intArrayOf(q, p), LinearOp.LE, 0)
        }
        for (entry in reifiedAffineDistincts) {
            control.polynomialSourceCheckpoint(entry.operands.size.toLong())
            factors += if (truth(entry.activatorLit) == TRUE) {
                AllDifferent(entry.operands)
            } else {
                AllDifferent(entry.operands, Lit.variable(entry.activatorLit))
            }
        }
    }

    private fun addSides(row: Row, factors: MutableList<Factor>): Pair<Int, Int> {
        val atMost = allocate()
        val atLeast = allocate()
        factors += row.factor(LinearOp.LE, strict = false, guard = atMost)
        factors += row.factor(LinearOp.GE, strict = false, guard = atLeast)
        return atMost to atLeast
    }

    private fun bodyOf(
        columns: IntArray,
        coefficients: List<BigFraction>,
        relation: LinearOp,
        bound: BigFraction,
        strict: Boolean,
    ): IntArray {
        control.polynomialSourceCheckpoint(columns.size.toLong())
        val body = IntArray(2 + 2 * columns.size)
        body[0] = (relation.ordinal shl 1) or (if (strict) 1 else 0)
        body[1] = positionOf(bound)
        for (index in columns.indices) {
            body[2 + 2 * index] = columns[index]
            body[3 + 2 * index] = positionOf(coefficients[index])
        }
        return body
    }

    private fun record(guard: Int, body: IntArray) {
        rows.add((body.size - 2) / 2)
        rows.add(guard)
        rows.addAll(body)
    }

    private fun positionOf(number: BigFraction): Int = numberPositions.getOrPut(number) {
        numbers.add(number)
        numbers.lastIndex
    }

    private fun openIntegerBits(): Bits? {
        if (openIntegers.size == 0) return null
        val open = Bits(lowerBounds.size)
        for (index in 0 until openIntegers.size) open.set(openIntegers[index])
        return open
    }

    private fun followsConverse(a: Int, b: Int): Boolean {
        if (clauseCount == 0 || clauses[lastClause] != 2) return false
        val first = Lit.negate(clauses[lastClause + 1])
        val second = Lit.negate(clauses[lastClause + 2])
        return (a == first && b == second) || (a == second && b == first)
    }

    private fun truth(literal: Int): Byte {
        val truth = truths[Lit.variable(literal)]
        return if (Lit.isPositive(literal)) truth else (-truth).toByte()
    }

    @InternalKlauseApi
    class Row(val columns: IntArray, val coefficients: List<BigFraction>, val bound: BigFraction) {
        val hasRealColumn: Boolean get() = columns.any(Term::isReal)

        // Whether a guarded disequality has to name the side it lies on. A real one is an open set in two parts, and
        // the graph of a difference has an edge for each side but none for `≠`.
        val excludesBySide: Boolean
            get() = hasRealColumn ||
                (columns.size == 2 && coefficients[0] == coefficients[1].negated())

        fun factor(relation: LinearOp, strict: Boolean, guard: Int): Linear = Linear.exact(
            columns, coefficients, relation, bound, strict,
            if (guard == Lit.NONE) Linear.Reification.NONE else Linear.Reification.EQUIVALENT, guard,
        )
    }

    private class ReifiedDistinct(
        val vars: IntArray,
        var activatorLit: Int,
        val p: Int,
        val q: Int,
        val witness: Int,
    )

    private class ReifiedAffineDistinct(
        val operands: List<AllDifferent.Operand>,
        var activatorLit: Int,
    )

    private companion object {
        const val OPEN: Byte = 0
        const val TRUE: Byte = 1
        const val FALSE: Byte = -1
        const val ROW_HEADER = 4
    }
}
