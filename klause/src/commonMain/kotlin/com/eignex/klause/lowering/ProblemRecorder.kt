package com.eignex.klause.lowering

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
internal class ProblemRecorder(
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

    // The operands and the result of each product, then whether they are real.
    private val products = IntArrayList()
    private val productColumns = MutableLongIntMap()

    // The operand, result, and real flag of each recorded absolute value.
    private val absEntries = IntArrayList()
    private val absColumns = MutableLongIntMap()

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

    // The column of the product of two columns, either both integer or both real.
    fun product(left: Int, right: Int, real: Boolean): Int {
        val first = minOf(left, right)
        val second = maxOf(left, right)
        val kind = if (real) PRODUCT_REAL else PRODUCT_INT
        val key = (first.toLong() shl Int.SIZE_BITS) or (second.toLong() shl 2) or kind.toLong()
        val known = productColumns.getOrDefault(key, -1)
        if (known >= 0) return known
        val result = if (real) real() else integer()
        productColumns.put(key, result)
        products.addAll(intArrayOf(first, second, result, kind))
        return result
    }

    // The real column of the product of an integer column and a real column.
    fun mixedProduct(intColumn: Int, realColumn: Int): Int {
        val key = (intColumn.toLong() shl Int.SIZE_BITS) or (realColumn.toLong() shl 2) or PRODUCT_MIXED.toLong()
        val known = productColumns.getOrDefault(key, -1)
        if (known >= 0) return known
        val result = real()
        productColumns.put(key, result)
        products.addAll(intArrayOf(intColumn, realColumn, result, PRODUCT_MIXED))
        return result
    }

    // The column of `|operand|`, either integer or real.
    fun abs(operand: Int, real: Boolean): Int {
        val kind = if (real) 1 else 0
        val key = (operand.toLong() shl 1) or kind.toLong()
        val known = absColumns.getOrDefault(key, -1)
        if (known >= 0) return known
        val result = if (real) real() else integer()
        absColumns.put(key, result)
        absEntries.addAll(intArrayOf(operand, result, kind))
        return result
    }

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

    // Reifies pairwise distinctness of [columns] over `[domainMin, domainMin + domainSize - 1]`, returning the
    // positive literal equivalent to `all_different(columns)` while witnessing equal indices on the false branch.
    fun reifiedDistinct(columns: IntArray, domainMin: Long, domainSize: Int): Int {
        require(columns.size >= 2) { "reified distinct needs at least two columns" }
        require(domainSize > 0) { "reified distinct domain must be non-empty" }
        control.polynomialSourceCheckpoint(columns.size.toLong())
        val vars = IntArray(columns.size) { Term.intVar(columns[it]) }
        val dLit = allocate()
        val lastPos = (vars.size - 1).toLong()
        val p = integer(BIG_ZERO, bigIntOf(lastPos))
        val q = integer(BIG_ZERO, bigIntOf(lastPos))
        val witness = integer(bigIntOf(domainMin), bigIntOf(domainMin + (domainSize - 1).toLong()))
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
        var open = 0
        for (literal in literals) {
            val truth = truth(literal)
            if (truth == TRUE) return true
            if (truth == OPEN) open++
        }
        if (open == 0) return false
        val clauseLiterals = (clauses.size - clauseCount).toLong()
        if (clauses.size.toLong() + open + 1L > Int.MAX_VALUE) {
            throw PolynomialSourceRepresentationDeclined("recorded clauses exceed representable size")
        }
        if (clauseCount >= maxClauses || clauseLiterals + open > maxClauseLiterals.toLong()) {
            throw RecordedClauseLimitExceeded("recorded clauses exceed eager lowering limit")
        }
        val kept = if (open == literals.size) literals else openLiterals(literals, open)
        if (open == 1) truths[Lit.variable(kept[0])] = if (Lit.isPositive(kept[0])) TRUE else FALSE
        if (open == 2 && followsConverse(kept)) equalLiterals.addAll(intArrayOf(kept[0], Lit.negate(kept[1])))
        lastClause = clauses.size
        clauses.add(kept.size)
        clauses.addAll(kept)
        clauseCount++
        return true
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
        for (start in 0 until products.size step PRODUCT_SIZE) {
            if (products[start + 3] == PRODUCT_INT) productResults[products[start + 2]] = true
        }
        fun tightenLower(col: Int, value: Long) {
            if (openHi?.get(col) != true && value > hi[col]) {
                hasEmptyIntBound = true
                return
            }
            if (openLo?.get(col) == true) {
                lo[col] = value
                openLo.clear(col)
            } else if (value > lo[col]) {
                lo[col] = value
            }
        }
        fun tightenUpper(col: Int, value: Long) {
            if (openLo?.get(col) != true && value < lo[col]) {
                hasEmptyIntBound = true
                return
            }
            if (openHi?.get(col) == true) {
                hi[col] = value
                openHi.clear(col)
            } else if (value < hi[col]) {
                hi[col] = value
            }
        }
        fun singleIntBounds(
            coeff: BigFraction,
            relation: LinearOp,
            rhsBound: BigFraction,
            strict: Boolean,
        ): Pair<Long?, Long?> {
            val rhs = rhsBound * coeff.reciprocal()
            val effectiveOp = if (coeff.signum() < 0) {
                when (relation) {
                    LinearOp.LE -> LinearOp.GE
                    LinearOp.GE -> LinearOp.LE
                    else -> relation
                }
            } else relation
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
                if (relation != LinearOp.NE) {
                    val (lower, upper) = singleIntBounds(c, relation, row.bound, strict)
                    if (lower != null || upper != null) guardedBounds[guard] = Triple(col, lower, upper)
                }
                val negated = relation.complemented()
                if (negated != LinearOp.NE) {
                    val ordered = negated == LinearOp.LE || negated == LinearOp.GE
                    val (lower, upper) = singleIntBounds(c, negated, row.bound, ordered && !strict)
                    if (lower != null || upper != null) guardedBounds[Lit.negate(guard)] = Triple(col, lower, upper)
                }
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
        for (start in 0 until absEntries.size step ABS_SIZE) {
            if (boundCancellation()) return
            if (absEntries[start + 2] != 0) continue
            val operand = absEntries[start]
            val result = absEntries[start + 1]
            tightenLower(result, 0L)
            if (openLo?.get(operand) == true || openHi?.get(operand) == true) continue
            val opLo = lo[operand]
            val opHi = hi[operand]
            if (opLo > opHi || opLo == Long.MIN_VALUE) continue
            val absLo = when {
                opLo > 0L -> opLo
                opHi < 0L -> -opHi
                else -> 0L
            }
            val absHi = maxOf(abs(opLo), abs(opHi))
            tightenLower(result, absLo)
            tightenUpper(result, absHi)
        }
        for (start in 0 until products.size step PRODUCT_SIZE) {
            if (boundCancellation()) return
            if (products[start + 3] != PRODUCT_INT) continue
            val left = products[start]
            val right = products[start + 1]
            val result = products[start + 2]
            if (openLo?.get(left) == true || openHi?.get(left) == true ||
                openLo?.get(right) == true || openHi?.get(right) == true
            ) continue
            if (lo[left] > hi[left] || lo[right] > hi[right]) continue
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
            var pos = 0
            while (pos < clauses.size) {
                control.polynomialSourceCheckpoint(1)
                val len = clauses[pos]
                if (len == 1) {
                    val lit = clauses[pos + 1]
                    val state = truth(lit)
                    if (state == FALSE) {
                        hasEmptyClause = true
                        return
                    }
                    if (state == OPEN) {
                        truths[Lit.variable(lit)] = if (Lit.isPositive(lit)) TRUE else FALSE
                        fixedNew = true
                    }
                    nextClauses.add(1)
                    nextClauses.add(lit)
                    nextCount++
                    pos += 2
                    continue
                }
                var satisfied = false
                var openCount = 0
                var lastOpen = Lit.NONE
                for (i in 0 until len) {
                    val lit = clauses[pos + 1 + i]
                    when (truth(lit)) {
                        TRUE -> {
                            satisfied = true
                            break
                        }
                        OPEN -> {
                            openCount++
                            lastOpen = lit
                        }
                    }
                }
                if (!satisfied) {
                    when (openCount) {
                        0 -> {
                            hasEmptyClause = true
                            return
                        }
                        1 -> {
                            truths[Lit.variable(lastOpen)] = if (Lit.isPositive(lastOpen)) TRUE else FALSE
                            fixedNew = true
                            nextClauses.add(1)
                            nextClauses.add(lastOpen)
                            nextCount++
                        }
                        else -> {
                            nextClauses.add(openCount)
                            for (i in 0 until len) {
                                val lit = clauses[pos + 1 + i]
                                if (truth(lit) == OPEN) nextClauses.add(lit)
                            }
                            nextCount++
                        }
                    }
                }
                pos += 1 + len
            }
            clauses.clear()
            for (i in 0 until nextClauses.size) clauses.add(nextClauses[i])
            clauseCount = nextCount
            if (!fixedNew) break
        }
    }

    // Drops the leading fixed-true Boolean variable (var 0) and its unit clause when no other recorded statement
    // references it, shifting all remaining Boolean variable indices down by 1.
    fun stripLeadingTrue(): Boolean {
        if (variableCount <= 0 || clauseCount <= 0 || truths[0] != TRUE) return false
        if (clauses.size < 2 || clauses[0] != 1 || clauses[1] != Lit.make(0, true)) return false
        var pos = 2
        while (pos < clauses.size) {
            val len = clauses[pos]
            for (i in 0 until len) if (Lit.variable(clauses[pos + 1 + i]) == 0) return false
            pos += 1 + len
        }
        var rpos = 0
        while (rpos < rows.size) {
            val guard = rows[rpos + 1]
            if (guard != Lit.NONE && Lit.variable(guard) == 0) return false
            rpos += ROW_HEADER + 2 * rows[rpos]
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
        val shiftedClauses = IntArrayList(maxOf(0, clauses.size - 2))
        pos = 2
        while (pos < clauses.size) {
            val len = clauses[pos]
            shiftedClauses.add(len)
            for (i in 0 until len) shiftedClauses.add(clauses[pos + 1 + i] - 2)
            pos += 1 + len
        }
        clauses.clear()
        for (i in 0 until shiftedClauses.size) clauses.add(shiftedClauses[i])
        clauseCount--
        rpos = 0
        while (rpos < rows.size) {
            val guard = rows[rpos + 1]
            if (guard != Lit.NONE) rows[rpos + 1] = guard - 2
            rpos += ROW_HEADER + 2 * rows[rpos]
        }
        for (i in xors.indices) {
            val xor = xors[i]
            xors[i] = Xor(IntArray(xor.literals.size) { xor.literals[it] - 2 }, xor.targetParity)
        }
        for (i in reifiedDistincts.indices) {
            val entry = reifiedDistincts[i]
            reifiedDistincts[i] = ReifiedDistinct(entry.vars, entry.activatorLit - 2, entry.p, entry.q, entry.witness)
        }
        for (i in reifiedAffineDistincts.indices) {
            val entry = reifiedAffineDistincts[i]
            reifiedAffineDistincts[i] = ReifiedAffineDistinct(entry.operands, entry.activatorLit - 2)
        }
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
        var next = 0
        while (next < clauses.size) {
            control.polynomialSourceCheckpoint(1)
            val start = next + 1
            next = start + clauses[next]
            action(IntArray(next - start) { clauses[start + it] })
        }
    }

    // The products as the tagged columns of both operands and of the result.
    fun forEachProduct(action: (left: Int, right: Int, result: Int) -> Unit) {
        for (start in 0 until products.size step PRODUCT_SIZE) {
            control.polynomialSourceCheckpoint(1)
            val left = products[start]
            val right = products[start + 1]
            val result = products[start + 2]
            when (products[start + 3]) {
                PRODUCT_REAL -> action(Term.ofRealVar(left), Term.ofRealVar(right), Term.ofRealVar(result))
                PRODUCT_MIXED -> action(Term.ofIntVar(left), Term.ofRealVar(right), Term.ofRealVar(result))
                else -> action(Term.ofIntVar(left), Term.ofIntVar(right), Term.ofIntVar(result))
            }
        }
    }

    // The recorded clauses in the order they were stated, then the rows, the distinct columns and the products. A row
    // whose sides need literals of their own allocates them here, so [variableCount] is final only afterwards.
    fun factors(): Array<Factor> {
        val arithmetic = ArrayList<Factor>()
        forEachRow { row, guard, relation, strict -> addRow(row, guard, relation, strict, arithmetic) }
        addDistinctTo(arithmetic)
        addReifiedDistinctsTo(arithmetic)
        addProductsTo(arithmetic)
        addAbsTo(arithmetic)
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

    // The rows with the guard that decides them, or [Lit.NONE] for one that holds in every model. A guard that is fixed
    // leaves the row, or its negation, without a guard. The routes that prove bounds read those.
    fun forEachRow(action: (row: Row, guard: Int, relation: LinearOp, strict: Boolean) -> Unit) {
        var next = 0
        while (next < rows.size) {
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
            next = terms + 2 * size
            val truth = if (guard == Lit.NONE) TRUE else truth(guard)
            if (truth == OPEN) {
                action(row, guard, relation, strict)
                continue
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
            val cells = LongArray(entry.vars.size) { entry.vars[it].toLong() }
            when (truth(entry.activatorLit)) {
                TRUE -> factors += AllDifferent(entry.vars)
                FALSE -> {
                    factors += Element(entry.p, entry.witness, cells, arrIsVars = true, indexOffset = 0)
                    factors += Element(entry.q, entry.witness, cells, arrIsVars = true, indexOffset = 0)
                    factors += Linear(intArrayOf(1, -1), intArrayOf(entry.p, entry.q), LinearOp.LE, -1)
                }
                else -> {
                    factors += AllDifferent(entry.vars, presents = IntArray(entry.vars.size) { entry.activatorLit })
                    factors += Element(entry.p, entry.witness, cells, arrIsVars = true, indexOffset = 0)
                    factors += Element(entry.q, entry.witness, cells, arrIsVars = true, indexOffset = 0)
                    factors += Linear(intArrayOf(1, -1), intArrayOf(entry.p, entry.q), LinearOp.LE, 0)
                    factors += Linear.reified(
                        entry.activatorLit,
                        intArrayOf(1, -1),
                        intArrayOf(entry.q, entry.p),
                        LinearOp.LE,
                        0,
                    )
                }
            }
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

    private fun addProductsTo(factors: MutableList<Factor>) {
        for (start in 0 until products.size step PRODUCT_SIZE) {
            control.polynomialSourceCheckpoint(1)
            val left = products[start]
            val right = products[start + 1]
            val result = products[start + 2]
            factors += when (products[start + 3]) {
                PRODUCT_REAL -> Product.real(left, right, result)
                PRODUCT_MIXED -> Product.mixed(left, right, result)
                else -> Product(left, right, result)
            }
        }
    }

    private fun addAbsTo(factors: MutableList<Factor>) {
        for (start in 0 until absEntries.size step ABS_SIZE) {
            control.polynomialSourceCheckpoint(1)
            val operand = absEntries[start]
            val result = absEntries[start + 1]
            factors += if (absEntries[start + 2] != 0) Abs.real(operand, result) else Abs(operand, result)
        }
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

    // Whether the last clause holds the negations of both [literals], so that together they state an equality.
    private fun followsConverse(literals: IntArray): Boolean {
        if (clauseCount == 0 || clauses[lastClause] != 2) return false
        val first = Lit.negate(clauses[lastClause + 1])
        val second = Lit.negate(clauses[lastClause + 2])
        return (literals[0] == first && literals[1] == second) || (literals[0] == second && literals[1] == first)
    }

    private fun openLiterals(literals: IntArray, count: Int): IntArray {
        val open = IntArray(count)
        var size = 0
        for (literal in literals) if (truth(literal) == OPEN) open[size++] = literal
        return open
    }

    private fun truth(literal: Int): Byte {
        val truth = truths[Lit.variable(literal)]
        return if (Lit.isPositive(literal)) truth else (-truth).toByte()
    }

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
        val activatorLit: Int,
        val p: Int,
        val q: Int,
        val witness: Int,
    )

    private class ReifiedAffineDistinct(
        val operands: List<AllDifferent.Operand>,
        val activatorLit: Int,
    )

    private companion object {
        const val OPEN: Byte = 0
        const val TRUE: Byte = 1
        const val FALSE: Byte = -1
        const val ROW_HEADER = 4
        const val PRODUCT_SIZE = 4
        const val ABS_SIZE = 3
        const val PRODUCT_INT = 0
        const val PRODUCT_REAL = 1
        const val PRODUCT_MIXED = 2
    }
}
