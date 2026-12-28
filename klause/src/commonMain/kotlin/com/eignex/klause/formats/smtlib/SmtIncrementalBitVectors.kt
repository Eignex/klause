package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.BitVectorGates
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.theory.smt.IncrementalBitVectorOpComponent
import com.eignex.klause.theory.smt.LazyBvOpKind
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.theory.smt.SmtTuning
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

/**
 * Bit-blasting helper driving [BitVectorCircuit] directly over an [SmtTermSession]'s Boolean
 * literals for [SmtLibIncrementalBackend].
 */
internal class SmtIncrementalBitVectors(
    private val termSession: SmtTermSession,
    private val poll: () -> Unit,
    private val bail: () -> Nothing,
    private val gateCacheLimit: Int = MAX_BV_GATE_CACHE_ENTRIES,
    private val eagerClauseBudget: Long = SmtTuning.EAGER_BV_CLAUSE_BUDGET,
) {
    private data class IteKey(val condition: Int, val whenTrue: Int, val whenFalse: Int)
    private data class WordOpKey(val operator: String, val operands: List<List<Int>>)
    private data class WordIteKey(val condition: Int, val whenTrue: List<Int>, val whenFalse: List<Int>)

    // Two-generation bounded caches keep total entries <= gateCacheLimit while continuing to
    // deduplicate recent subcircuits after the first generation fills.
    private class BoundedLongIntCache(maxEntries: Int) {
        private val genLimit = maxOf(1, maxEntries / 2)
        private var current = MutableLongIntMap()
        private var previous = MutableLongIntMap()

        fun getOrDefault(key: Long, defaultValue: Int): Int {
            val hit = current.getOrDefault(key, MISSING_GATE)
            if (hit != MISSING_GATE) return hit
            val prevHit = previous.getOrDefault(key, MISSING_GATE)
            return if (prevHit != MISSING_GATE) prevHit else defaultValue
        }

        fun put(key: Long, value: Int) {
            if (current.size >= genLimit) {
                val recycled = previous
                recycled.clear()
                previous = current
                current = recycled
            }
            current.put(key, value)
        }

        fun clear() {
            current.clear()
            previous.clear()
        }
    }

    private class BoundedObjectCache<K, V>(maxEntries: Int) {
        private val genLimit = maxOf(1, maxEntries / 2)
        private var current = HashMap<K, V>()
        private var previous = HashMap<K, V>()

        operator fun get(key: K): V? = current[key] ?: previous[key]

        operator fun set(key: K, value: V) {
            if (current.size >= genLimit) {
                val recycled = previous
                recycled.clear()
                previous = current
                current = recycled
            }
            current[key] = value
        }

        fun clear() {
            current.clear()
            previous.clear()
        }
    }

    private val andCache = BoundedLongIntCache(gateCacheLimit)
    private val orCache = BoundedLongIntCache(gateCacheLimit)
    private val xorCache = BoundedLongIntCache(gateCacheLimit)
    private val iteCache = BoundedObjectCache<IteKey, Int>(gateCacheLimit)
    private val wordOpCache = BoundedObjectCache<WordOpKey, SmtTerm>(gateCacheLimit)
    private val wordIteCache = BoundedObjectCache<WordIteKey, SmtTerm>(gateCacheLimit)
    private val divRemCache = BoundedObjectCache<Pair<List<Int>, List<Int>>, Pair<List<Int>, List<Int>>>(gateCacheLimit)
    private val bitToIntCache = MutableIntObjectMap<SmtTerm>()

    private fun resolve(lit: Int): Int = termSession.resolveRootLiteral(lit)

    private fun resolvedBits(term: SmtTerm): List<Int> {
        val raw = termSession.bvLiterals(term)
        return List(raw.size) { resolve(raw[it]) }
    }

    private fun canEagerlyBlast(estimatedClauses: Long): Boolean {
        if (estimatedClauses <= 0L) return true
        return termSession.permanentClauseCount + estimatedClauses <= eagerClauseBudget
    }

    private val gates = object : BitVectorGates<Int> {
        override val zero: Int get() = termSession.falseLiteral
        override val one: Int get() = termSession.trueLiteral

        override fun step() {
            poll()
        }

        override fun not(value: Int): Int {
            poll()
            return resolve(value) xor 1
        }

        override fun and(left: Int, right: Int): Int {
            poll()
            if (termSession.isRootUnsat()) return zero
            val l = resolve(left)
            val r = resolve(right)
            val z = zero
            val o = one
            return when {
                l == z || r == z || l == (r xor 1) -> z
                l == o -> r
                r == o || l == r -> l
                else -> cachedBinary(andCache, l, r, termSession::gateAndLit)
            }
        }

        override fun or(left: Int, right: Int): Int {
            poll()
            if (termSession.isRootUnsat()) return zero
            val l = resolve(left)
            val r = resolve(right)
            val z = zero
            val o = one
            return when {
                l == o || r == o || l == (r xor 1) -> o
                l == z -> r
                r == z || l == r -> l
                else -> cachedBinary(orCache, l, r, termSession::gateOrLit)
            }
        }

        override fun xor(left: Int, right: Int): Int {
            poll()
            if (termSession.isRootUnsat()) return zero
            val l = resolve(left)
            val r = resolve(right)
            val z = zero
            val o = one
            return when {
                l == r -> z
                l == (r xor 1) -> o
                l == z -> r
                r == z -> l
                l == o -> r xor 1
                r == o -> l xor 1
                else -> {
                    val posA = l and 1.inv()
                    val posB = r and 1.inv()
                    val flip = (l xor r) and 1
                    cachedBinary(xorCache, posA, posB, termSession::gateXorLit) xor flip
                }
            }
        }

        override fun ite(condition: Int, yes: Int, no: Int): Int {
            poll()
            if (termSession.isRootUnsat()) return zero
            val c = resolve(condition)
            val y = resolve(yes)
            val n = resolve(no)
            val z = zero
            val o = one
            return when {
                c == o -> y
                c == z -> n
                y == n -> y
                y == o && n == z -> c
                y == z && n == o -> c xor 1
                y == o -> or(c, n)
                y == z -> and(c xor 1, n)
                n == o -> or(c xor 1, y)
                n == z -> and(c, y)
                else -> {
                    val key = if ((c and 1) == 1) {
                        IteKey(c xor 1, n, y)
                    } else {
                        IteKey(c, y, n)
                    }
                    iteCache[key]?.let { return it }
                    val gate = termSession.gateIteLit(key.condition, key.whenTrue, key.whenFalse)
                    iteCache[key] = gate
                    gate
                }
            }
        }
    }

    private val circuit = BitVectorCircuit(gates)

    fun reset() {
        andCache.clear()
        orCache.clear()
        xorCache.clear()
        iteCache.clear()
        wordOpCache.clear()
        wordIteCache.clear()
        divRemCache.clear()
        bitToIntCache.clear()
    }

    fun ite(condition: SmtTerm, whenTrue: SmtTerm, whenFalse: SmtTerm): SmtTerm {
        if (whenTrue.id == whenFalse.id) return whenTrue
        val c = resolve(termSession.boolLiteralOf(condition))
        if (c == gates.one) return whenTrue
        if (c == gates.zero) return whenFalse
        val tBits = resolvedBits(whenTrue)
        val eBits = resolvedBits(whenFalse)
        val key = if ((c and 1) == 1) WordIteKey(c xor 1, eBits, tBits) else WordIteKey(c, tBits, eBits)
        wordIteCache[key]?.let { cached ->
            poll()
            return cached
        }
        val z = gates.zero
        val o = gates.one
        var gateBits = 0
        for (i in key.whenTrue.indices) {
            val y = key.whenTrue[i]
            val n = key.whenFalse[i]
            if (y != n && !(y == o && n == z) && !(y == z && n == o)) gateBits++
        }
        val outBits = if (gateBits == 0 || canEagerlyBlast(gateBits.toLong() * ITE_GATE_CLAUSES)) {
            circuit.ite(key.condition, key.whenTrue, key.whenFalse)
        } else {
            registerLazyWordIte(key.condition, key.whenTrue, key.whenFalse)
        }
        val result = bvTerm(outBits)
        wordIteCache[key] = result
        return result
    }

    fun parseBinaryLiteral(text: String): SmtTerm {
        val digits = text.drop(2)
        if (digits.isEmpty()) bail()
        for (i in digits.indices) {
            poll()
            val ch = digits[i]
            if (ch != '0' && ch != '1') bail()
        }
        checkWidth(digits.length.toLong())
        return termSession.bvConst(digits)
    }

    fun parseHexLiteral(text: String): SmtTerm {
        val digits = text.drop(2)
        if (digits.isEmpty() || digits.any { it !in '0'..'9' && it !in 'a'..'f' && it !in 'A'..'F' }) bail()
        val width = checkWidth(digits.length.toLong() * HEX_BITS)
        val chars = CharArray(width)
        var pos = 0
        for (ch in digits) {
            poll()
            val nibble = ch.digitToInt(HEX_RADIX)
            for (bit in HEX_BITS - 1 downTo 0) {
                chars[pos++] = if ((nibble and (1 shl bit)) != 0) '1' else '0'
            }
        }
        return termSession.bvConst(chars.concatToString())
    }

    fun parseIndexedLiteral(numeral: String, widthText: String): SmtTerm {
        if (!numeral.startsWith("bv")) bail()
        val digits = numeral.drop(2)
        if (digits.isEmpty() || digits.any { it !in '0'..'9' }) bail()
        val width = parsePositiveWidth(widthText)
        var value = parseBigInt(digits)
        if (value.magnitudeBitLength() > width) bail()
        val two = bigIntOf(2L)
        val chars = CharArray(width)
        for (i in width - 1 downTo 0) {
            poll()
            chars[i] = if (value % two == BIG_ZERO) '0' else '1'
            value /= two
        }
        return termSession.bvConst(chars.concatToString())
    }

    fun parseSortWidth(widthText: String): Int = parsePositiveWidth(widthText)

    fun applyOperator(operator: String, args: List<SmtTerm>): SmtTerm {
        if (operator in TO_INT_OPS) {
            if (args.size != 1 || args[0].sort !is SmtTermSort.BitVector) bail()
            return bvToInt(termSession.bvLiterals(args[0]), signed = operator == "sbv_to_int")
        }
        if (args.isEmpty()) bail()
        for (arg in args) {
            if (arg.sort !is SmtTermSort.BitVector) bail()
        }
        val unary = operator in UNARY_OPS
        val associative = operator in ASSOCIATIVE_OPS
        when {
            unary -> if (args.size != 1) bail()
            associative -> if (args.size < 2) bail()
            else -> if (args.size != 2) bail()
        }
        val operands = args.map(::resolvedBits)
        val left = operands[0]
        val right = operands.getOrNull(1) ?: left
        if (operator != "concat" && operands.any { it.size != left.size }) bail()
        val cacheKey = WordOpKey(operator, canonicalOperands(operator, operands))
        wordOpCache[cacheKey]?.let { cached ->
            poll()
            return cached
        }
        val term = applyPredicateOperator(operator, left, right)
            ?: applyWordOperator(operator, operands, left, right)
        wordOpCache[cacheKey] = term
        return term
    }

    private fun applyWordOperator(
        operator: String,
        operands: List<List<Int>>,
        left: List<Int>,
        right: List<Int>,
    ): SmtTerm = when (operator) {
        "concat" -> {
            checkWidth(left.size.toLong() + right.size.toLong())
            bvTerm(circuit.concat(left, right))
        }
        "bvnot" -> bvTerm(circuit.not(left))
        "bvneg" -> bvTerm(negateBits(left))
        "bvand" -> bvTerm(operands.reduce(::andBits))
        "bvor" -> bvTerm(operands.reduce(::orBits))
        "bvxor" -> bvTerm(operands.reduce(::xorBits))
        "bvnand" -> bvTerm(circuit.not(andBits(left, right)))
        "bvnor" -> bvTerm(circuit.not(orBits(left, right)))
        "bvxnor" -> bvTerm(circuit.not(xorBits(left, right)))
        "bvadd" -> bvTerm(operands.reduce(::addBits))
        "bvsub" -> bvTerm(subtractBits(left, right))
        "bvmul" -> bvTerm(operands.reduce(::multiplyBits))
        "bvudiv" -> bvTerm(divModBits(LazyBvOpKind.UDIV, left, right))
        "bvurem" -> bvTerm(divModBits(LazyBvOpKind.UREM, left, right))
        "bvsdiv" -> bvTerm(divModBits(LazyBvOpKind.SDIV, left, right))
        "bvsrem" -> bvTerm(divModBits(LazyBvOpKind.SREM, left, right))
        "bvsmod" -> bvTerm(divModBits(LazyBvOpKind.SMOD, left, right))
        "bvshl" -> bvTerm(shiftBits(LazyBvOpKind.SHL, left, right))
        "bvlshr" -> bvTerm(shiftBits(LazyBvOpKind.LSHR, left, right))
        "bvashr" -> bvTerm(shiftBits(LazyBvOpKind.ASHR, left, right))
        "bvcomp" -> bvTerm(listOf(compBit(left, right)))
        "bvredor" -> bvTerm(listOf(redorBit(left)))
        "bvredand" -> bvTerm(listOf(redandBit(left)))
        else -> bail()
    }

    private fun applyPredicateOperator(operator: String, left: List<Int>, right: List<Int>): SmtTerm? {
        val lit = when (operator) {
            "bvult" -> lessBit(LazyBvOpKind.ULT, left, right)
            "bvule" -> gates.not(lessBit(LazyBvOpKind.ULT, right, left))
            "bvugt" -> lessBit(LazyBvOpKind.ULT, right, left)
            "bvuge" -> gates.not(lessBit(LazyBvOpKind.ULT, left, right))
            "bvslt" -> lessBit(LazyBvOpKind.SLT, left, right)
            "bvsle" -> gates.not(lessBit(LazyBvOpKind.SLT, right, left))
            "bvsgt" -> lessBit(LazyBvOpKind.SLT, right, left)
            "bvsge" -> gates.not(lessBit(LazyBvOpKind.SLT, left, right))
            "bvnego" -> negateOverflowBit(left)
            "bvuaddo" -> binaryOverflowBit(LazyBvOpKind.UADDO, left, right, circuit::unsignedAddOverflow)
            "bvsaddo" -> binaryOverflowBit(LazyBvOpKind.SADDO, left, right, circuit::signedAddOverflow)
            "bvusubo" -> lessBit(LazyBvOpKind.ULT, left, right)
            "bvssubo" -> binaryOverflowBit(LazyBvOpKind.SSUBO, left, right, circuit::signedSubtractOverflow)
            "bvsdivo" -> signedDivOverflowBit(left, right)
            "bvumulo" -> mulOverflowBit(LazyBvOpKind.UMULO, left, right)
            "bvsmulo" -> mulOverflowBit(LazyBvOpKind.SMULO, left, right)
            else -> return null
        }
        return termSession.boolTermOf(lit)
    }

    fun applyIndexedOperator(operator: String, rawIndices: List<String>, args: List<SmtTerm>): SmtTerm {
        if (args.size != 1) bail()
        if (operator == "int_to_bv" || operator == "int2bv") {
            if (rawIndices.size != 1 || args[0].sort != SmtTermSort.Int) bail()
            val width = parsePositiveWidth(rawIndices[0])
            val bv = termSession.declareConst(".bv.i2bv", SmtTermSort.BitVector(width))
            val quotient = termSession.declareConst(".bv.i2bv.q", SmtTermSort.Int)
            val bvInt = bvToInt(termSession.bvLiterals(bv), signed = false)
            val modulus = BIG_ONE shl width
            val rhs = termSession.add(listOf(bvInt, termSession.mul(modulus, quotient)))
            termSession.assertPermanent(termSession.eq(args[0], rhs))
            return bv
        }
        val bvSort = args[0].sort as? SmtTermSort.BitVector ?: bail()
        val bits = resolvedBits(args[0])
        return when (operator) {
            "extract" -> {
                if (rawIndices.size != 2) bail()
                val high = parseNonNegativeIndex(rawIndices[0])
                val low = parseNonNegativeIndex(rawIndices[1])
                if (high >= bvSort.width || low > high) bail()
                bvTerm(circuit.extract(bits, high, low))
            }
            "zero_extend", "sign_extend" -> {
                if (rawIndices.size != 1) bail()
                val amount = parseNonNegativeIndex(rawIndices[0])
                checkWidth(bvSort.width.toLong() + amount.toLong())
                bvTerm(circuit.extend(bits, amount, signed = operator == "sign_extend"))
            }
            "repeat" -> {
                if (rawIndices.size != 1) bail()
                val count = parseNonNegativeIndex(rawIndices[0])
                if (count <= 0) bail()
                checkWidth(bvSort.width.toLong() * count.toLong())
                bvTerm(circuit.repeat(bits, count))
            }
            "rotate_left", "rotate_right" -> {
                if (rawIndices.size != 1) bail()
                val text = rawIndices[0]
                if (text.isEmpty() || text.any { it !in '0'..'9' }) bail()
                val distance = (parseBigInt(text) % bigIntOf(bvSort.width.toLong())).toLongExact().toInt()
                bvTerm(circuit.rotate(bits, distance, right = operator == "rotate_right"))
            }
            else -> bail()
        }
    }

    private fun bvToInt(bits: IntArray, signed: Boolean): SmtTerm {
        val zeroLit = termSession.falseLiteral
        val oneLit = termSession.trueLiteral
        var constSum = BIG_ZERO
        val summands = ArrayList<SmtTerm>()
        for (i in bits.indices) {
            poll()
            val bit = resolve(bits[i])
            if (bit == zeroLit) continue
            val weight = if (signed && i == bits.lastIndex) -(BIG_ONE shl i) else (BIG_ONE shl i)
            if (bit == oneLit) {
                constSum += weight
            } else {
                val bitInt = bitToIntCache[bit] ?: termSession.ite(
                    termSession.boolTermOf(bit),
                    termSession.intConst(BIG_ONE),
                    termSession.intConst(BIG_ZERO),
                ).also { bitToIntCache.put(bit, it) }
                summands.add(termSession.mul(weight, bitInt))
            }
        }
        if (summands.isEmpty()) return termSession.intConst(constSum)
        if (constSum != BIG_ZERO) summands.add(termSession.intConst(constSum))
        return if (summands.size == 1) summands[0] else termSession.add(summands)
    }

    private fun unsignedDivRemCached(left: List<Int>, right: List<Int>): Pair<List<Int>, List<Int>> {
        val key = left to right
        divRemCache[key]?.let { return it }
        val result = circuit.unsignedDivRem(left, right)
        divRemCache[key] = result
        return result
    }

    private fun andBits(left: List<Int>, right: List<Int>): List<Int> {
        if (left == right) return left
        val nonTrivial = countNonTrivialPairBits(left, right)
        if (nonTrivial == 0 || canEagerlyBlast(nonTrivial.toLong() * AND_OR_GATE_CLAUSES)) {
            return circuit.and(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.AND, left, right)
    }

    private fun orBits(left: List<Int>, right: List<Int>): List<Int> {
        if (left == right) return left
        val nonTrivial = countNonTrivialPairBits(left, right)
        if (nonTrivial == 0 || canEagerlyBlast(nonTrivial.toLong() * AND_OR_GATE_CLAUSES)) {
            return circuit.or(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.OR, left, right)
    }

    private fun xorBits(left: List<Int>, right: List<Int>): List<Int> {
        if (left == right) return List(left.size) { gates.zero }
        val nonTrivial = countNonTrivialPairBits(left, right)
        if (nonTrivial == 0 || canEagerlyBlast(nonTrivial.toLong() * XOR_GATE_CLAUSES)) {
            return circuit.xor(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.XOR, left, right)
    }

    private fun addBits(left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val sum = IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.ADD, constLeft, constRight, width)
            return bigIntToConstBits(sum, width)
        }
        if (constLeft == BIG_ZERO) return right
        if (constRight == BIG_ZERO) return left
        if (canEagerlyBlast(width.toLong() * ADD_CLAUSES_PER_BIT)) {
            return circuit.add(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.ADD, left, right)
    }

    private fun subtractBits(left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        if (left == right) return List(width) { gates.zero }
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val diff = IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SUB, constLeft, constRight, width)
            return bigIntToConstBits(diff, width)
        }
        if (constRight == BIG_ZERO) return left
        if (constLeft == BIG_ZERO) return negateBits(right)
        if (canEagerlyBlast(width.toLong() * ADD_CLAUSES_PER_BIT)) {
            return circuit.subtract(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.SUB, left, right)
    }

    private fun negateBits(value: List<Int>): List<Int> {
        val width = value.size
        val constVal = constantValueOrNull(value)
        if (constVal != null) {
            val negated = IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.NEG, constVal, BIG_ZERO, width)
            return bigIntToConstBits(negated, width)
        }
        if (canEagerlyBlast(width.toLong() * NEG_CLAUSES_PER_BIT)) {
            return circuit.negate(value)
        }
        return registerLazyUnaryOp(LazyBvOpKind.NEG, value)
    }

    private fun shiftBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        val constRight = constantValueOrNull(right)
        if (constRight != null) {
            return shiftByConstant(kind, left, constRight)
        }
        val z = gates.zero
        if (kind != LazyBvOpKind.ASHR && countNonZeroBits(left) == 0) return List(width) { z }
        if (kind == LazyBvOpKind.ASHR && left.all { it == left.last() }) return left

        val activeDataBits = if (kind == LazyBvOpKind.ASHR && left.last() != z) width else countNonZeroBits(left)
        val activeStages = countActiveShiftStages(right, width)
        val gateProduct = activeDataBits.toLong() * activeStages.toLong()
        val estClauses = gateProduct * ITE_GATE_CLAUSES
        if (gateProduct <= SmtTuning.EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT.toLong() && canEagerlyBlast(estClauses)) {
            return when (kind) {
                LazyBvOpKind.SHL -> circuit.shiftLeft(left, right)
                LazyBvOpKind.LSHR -> circuit.logicalShiftRight(left, right)
                LazyBvOpKind.ASHR -> circuit.arithmeticShiftRight(left, right)
                else -> bail()
            }
        }
        return registerLazyWordOp(kind, left, right)
    }

    private fun shiftByConstant(kind: LazyBvOpKind, left: List<Int>, shift: BigInt): List<Int> {
        val width = left.size
        val fill = if (kind == LazyBvOpKind.ASHR) left.last() else gates.zero
        if (shift >= bigIntOf(width.toLong())) return List(width) { fill }
        val dist = shift.toLongExact().toInt()
        if (dist == 0) return left
        return when (kind) {
            LazyBvOpKind.SHL -> List(width) { i -> if (i < dist) gates.zero else left[i - dist] }
            LazyBvOpKind.LSHR -> List(width) { i -> if (i + dist < width) left[i + dist] else gates.zero }
            LazyBvOpKind.ASHR -> List(width) { i -> if (i + dist < width) left[i + dist] else fill }
            else -> bail()
        }
    }

    private fun countActiveShiftStages(amount: List<Int>, width: Int): Int {
        val z = gates.zero
        var stages = 0
        var distance = 1
        var index = 0
        while (index < amount.size && distance < width) {
            if (amount[index] != z) stages++
            index++
            distance = minOf(width.toLong(), distance.toLong() * 2L).toInt()
        }
        for (i in index until amount.size) {
            if (amount[i] != z) {
                stages++
                break
            }
        }
        return stages
    }

    private fun compBit(left: List<Int>, right: List<Int>): Int {
        if (left == right) return gates.one
        val z = gates.zero
        val o = gates.one
        var nonTrivial = 0
        var diffCount = 0
        for (i in left.indices) {
            val a = left[i]
            val b = right[i]
            if (a == b) continue
            if (a == (b xor 1)) return z
            diffCount++
            if (a != z && a != o && b != z && b != o) nonTrivial++
        }
        val estClauses = nonTrivial.toLong() * XOR_GATE_CLAUSES + diffCount.toLong() * AND_OR_GATE_CLAUSES
        if (diffCount <= 1 || canEagerlyBlast(estClauses)) {
            return circuit.equal(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.COMP, left, right)[0]
    }

    private fun redorBit(value: List<Int>): Int {
        val z = gates.zero
        val o = gates.one
        var nonZero = 0
        var single = z
        for (bit in value) {
            if (bit == o) return o
            if (bit != z) {
                nonZero++
                single = bit
            }
        }
        if (nonZero <= 1) return single
        if (canEagerlyBlast((nonZero - 1).toLong() * AND_OR_GATE_CLAUSES)) {
            return value.fold(z, gates::or)
        }
        return registerLazyUnaryOp(LazyBvOpKind.REDOR, value)[0]
    }

    private fun redandBit(value: List<Int>): Int {
        val z = gates.zero
        val o = gates.one
        var nonOne = 0
        var single = o
        for (bit in value) {
            if (bit == z) return z
            if (bit != o) {
                nonOne++
                single = bit
            }
        }
        if (nonOne <= 1) return single
        if (canEagerlyBlast((nonOne - 1).toLong() * AND_OR_GATE_CLAUSES)) {
            return value.fold(o, gates::and)
        }
        return registerLazyUnaryOp(LazyBvOpKind.REDAND, value)[0]
    }

    private fun lessBit(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): Int {
        if (left == right) return gates.zero
        val width = left.size
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val res = IncrementalBitVectorOpComponent.evaluateExact(kind, constLeft, constRight, width)
            return if (res == BIG_ONE) gates.one else gates.zero
        }
        if (canEagerlyBlast(width.toLong() * LESS_CLAUSES_PER_BIT)) {
            return if (kind == LazyBvOpKind.ULT) circuit.unsignedLess(left, right) else circuit.signedLess(left, right)
        }
        return registerLazyWordOp(kind, left, right)[0]
    }

    private fun negateOverflowBit(value: List<Int>): Int {
        val width = value.size
        val constVal = constantValueOrNull(value)
        if (constVal != null) {
            val res = IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.NEGO, constVal, BIG_ZERO, width)
            return if (res == BIG_ONE) gates.one else gates.zero
        }
        if (canEagerlyBlast(width.toLong() * AND_OR_GATE_CLAUSES)) {
            return circuit.negateOverflow(value)
        }
        return registerLazyUnaryOp(LazyBvOpKind.NEGO, value)[0]
    }

    private fun binaryOverflowBit(
        kind: LazyBvOpKind,
        left: List<Int>,
        right: List<Int>,
        eager: (List<Int>, List<Int>) -> Int,
    ): Int {
        val width = left.size
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val res = IncrementalBitVectorOpComponent.evaluateExact(kind, constLeft, constRight, width)
            return if (res == BIG_ONE) gates.one else gates.zero
        }
        if (canEagerlyBlast(width.toLong() * ADD_CLAUSES_PER_BIT)) {
            return eager(left, right)
        }
        return registerLazyWordOp(kind, left, right)[0]
    }

    private fun signedDivOverflowBit(left: List<Int>, right: List<Int>): Int {
        val width = left.size
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val res = IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIVO, constLeft, constRight, width)
            return if (res == BIG_ONE) gates.one else gates.zero
        }
        if (canEagerlyBlast(width.toLong() * COMP_CLAUSES_PER_BIT)) {
            return circuit.signedDivideOverflow(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.SDIVO, left, right)[0]
    }

    private fun multiplyBits(left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val product = IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.MUL, constLeft, constRight, width)
            return bigIntToConstBits(product, width)
        }
        if (constLeft != null) return multiplyByConstant(right, constLeft)
        if (constRight != null) return multiplyByConstant(left, constRight)
        val leftNonZero = countNonZeroBits(left)
        val rightNonZero = countNonZeroBits(right)
        if (leftNonZero == 0 || rightNonZero == 0) return List(width) { gates.zero }
        val bitProduct = leftNonZero.toLong() * rightNonZero.toLong()
        if (bitProduct <= SmtTuning.EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT.toLong() &&
            canEagerlyBlast(bitProduct * ADD_CLAUSES_PER_BIT)
        ) {
            return circuit.multiply(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.MUL, left, right)
    }

    private fun multiplyByConstant(variable: List<Int>, constant: BigInt): List<Int> {
        val width = variable.size
        val z = gates.zero
        if (constant == BIG_ZERO) return List(width) { z }
        if (constant == BIG_ONE) return variable
        val modulus = BIG_ONE shl width
        val negConst = modulus - constant
        if (negConst == BIG_ONE) return negateBits(variable)
        val posPow2 = exactPowerOfTwoIndex(constant, width)
        if (posPow2 >= 0) return shiftLeftConst(variable, posPow2)
        val negPow2 = exactPowerOfTwoIndex(negConst, width)
        if (negPow2 >= 0) return negateBits(shiftLeftConst(variable, negPow2))
        val nonZeroVar = countNonZeroBits(variable)
        if (nonZeroVar == 0) return List(width) { z }
        val posPop = popcount(constant, width)
        val negPop = popcount(negConst, width)
        val effectivePop = minOf(posPop, negPop + 1)
        val bitProduct = effectivePop.toLong() * nonZeroVar.toLong()
        if (bitProduct <= SmtTuning.EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT.toLong() &&
            canEagerlyBlast(bitProduct * ADD_CLAUSES_PER_BIT)
        ) {
            return if (negPop + 1 < posPop) {
                negateBits(circuit.multiply(variable, bigIntToConstBits(negConst, width)))
            } else {
                circuit.multiply(variable, bigIntToConstBits(constant, width))
            }
        }
        return registerLazyWordOp(LazyBvOpKind.MUL, variable, bigIntToConstBits(constant, width))
    }

    private fun divModBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val value = IncrementalBitVectorOpComponent.evaluateExact(kind, constLeft, constRight, width)
            return bigIntToConstBits(value, width)
        }
        if (constRight != null) {
            if (constRight == BIG_ZERO) {
                return when (kind) {
                    LazyBvOpKind.UDIV -> List(width) { gates.one }
                    LazyBvOpKind.UREM, LazyBvOpKind.SREM, LazyBvOpKind.SMOD -> left
                    LazyBvOpKind.SDIV -> circuit.ite(
                        left.last(),
                        bigIntToConstBits(BIG_ONE, width),
                        List(width) { gates.one },
                    )
                    else -> bail()
                }
            }
            if (constRight == BIG_ONE) {
                return when (kind) {
                    LazyBvOpKind.UDIV, LazyBvOpKind.SDIV -> left
                    LazyBvOpKind.UREM, LazyBvOpKind.SREM, LazyBvOpKind.SMOD -> List(width) { gates.zero }
                    else -> bail()
                }
            }
            if (kind == LazyBvOpKind.UDIV || kind == LazyBvOpKind.UREM) {
                val shift = exactPowerOfTwoIndex(constRight, width)
                if (shift >= 0) {
                    return if (kind == LazyBvOpKind.UDIV) {
                        List(width) { i -> if (i + shift < width) left[i + shift] else gates.zero }
                    } else {
                        List(width) { i -> if (i < shift) left[i] else gates.zero }
                    }
                }
            }
        }
        val leftNonZero = countNonZeroBits(left)
        val bitProduct = width.toLong() * width.toLong()
        val eager = (leftNonZero == 0 || bitProduct <= SmtTuning.EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT.toLong()) &&
            canEagerlyBlast(bitProduct * ADD_CLAUSES_PER_BIT)
        if (eager) {
            return when (kind) {
                LazyBvOpKind.UDIV -> unsignedDivRemCached(left, right).first
                LazyBvOpKind.UREM -> unsignedDivRemCached(left, right).second
                LazyBvOpKind.SDIV -> circuit.signedDivide(left, right)
                LazyBvOpKind.SREM -> circuit.signedRemainder(left, right)
                LazyBvOpKind.SMOD -> circuit.signedModulo(left, right)
                else -> bail()
            }
        }
        return registerLazyWordOp(kind, left, right)
    }

    private fun mulOverflowBit(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): Int {
        val width = left.size
        val constLeft = constantValueOrNull(left)
        val constRight = constantValueOrNull(right)
        if (constLeft != null && constRight != null) {
            val res = IncrementalBitVectorOpComponent.evaluateExact(kind, constLeft, constRight, width)
            return if (res == BIG_ONE) gates.one else gates.zero
        }
        val leftNonZero = countNonZeroBits(left)
        val rightNonZero = countNonZeroBits(right)
        if (leftNonZero == 0 || rightNonZero == 0) return gates.zero
        val weightedProduct = leftNonZero.toLong() * rightNonZero.toLong() * OVERFLOW_BLAST_WEIGHT
        val eager = weightedProduct <= SmtTuning.EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT.toLong() &&
            canEagerlyBlast(weightedProduct * ADD_CLAUSES_PER_BIT)
        if (eager) {
            return if (kind == LazyBvOpKind.UMULO) {
                circuit.unsignedMultiplyOverflow(left, right)
            } else {
                circuit.signedMultiplyOverflow(left, right)
            }
        }
        return registerLazyWordOp(kind, left, right)[0]
    }

    private fun registerLazyWordOp(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        if (termSession.isRootUnsat()) return List(if (kind.predicate) 1 else left.size) { gates.zero }
        val lhsArr = IntArray(left.size) { left[it] }
        val rhsArr = IntArray(right.size) { right[it] }
        val res = termSession.registerLazyBvOp(kind, lhsArr, rhsArr)
        return List(res.size) { res[it] }
    }

    private fun registerLazyUnaryOp(kind: LazyBvOpKind, operand: List<Int>): List<Int> {
        if (termSession.isRootUnsat()) return List(if (kind.predicate) 1 else operand.size) { gates.zero }
        val lhsArr = IntArray(operand.size) { operand[it] }
        val res = termSession.registerLazyBvOp(kind, lhsArr)
        return List(res.size) { res[it] }
    }

    private fun registerLazyWordIte(condition: Int, whenTrue: List<Int>, whenFalse: List<Int>): List<Int> {
        if (termSession.isRootUnsat()) return List(whenTrue.size) { gates.zero }
        val tArr = IntArray(whenTrue.size) { whenTrue[it] }
        val eArr = IntArray(whenFalse.size) { whenFalse[it] }
        val res = termSession.registerLazyBvOp(LazyBvOpKind.ITE, tArr, eArr, condLit = condition)
        return List(res.size) { res[it] }
    }

    private fun countNonTrivialPairBits(left: List<Int>, right: List<Int>): Int {
        val z = gates.zero
        val o = gates.one
        var count = 0
        for (i in left.indices) {
            val a = left[i]
            val b = right[i]
            if (a != z && a != o && b != z && b != o && a != b && a != (b xor 1)) count++
        }
        return count
    }

    private fun constantValueOrNull(bits: List<Int>): BigInt? {
        val z = gates.zero
        val o = gates.one
        var acc = BIG_ZERO
        for (i in bits.lastIndex downTo 0) {
            poll()
            val bit = bits[i]
            if (bit != z && bit != o) return null
            acc = (acc shl 1) + if (bit == o) BIG_ONE else BIG_ZERO
        }
        return acc
    }

    private fun bigIntToConstBits(value: BigInt, width: Int): List<Int> {
        val z = gates.zero
        val o = gates.one
        val two = bigIntOf(2L)
        var cur = value
        return List(width) {
            poll()
            val bit = if (cur % two != BIG_ZERO) o else z
            cur /= two
            bit
        }
    }

    private fun shiftLeftConst(bits: List<Int>, shift: Int): List<Int> {
        val z = gates.zero
        return List(bits.size) { i -> if (i < shift) z else bits[i - shift] }
    }

    private fun countNonZeroBits(bits: List<Int>): Int {
        val z = gates.zero
        var count = 0
        for (i in bits.indices) if (bits[i] != z) count++
        return count
    }

    private fun exactPowerOfTwoIndex(value: BigInt, width: Int): Int {
        var cur = value
        var found = -1
        val two = bigIntOf(2L)
        for (i in 0 until width) {
            if (cur == BIG_ZERO) break
            if ((cur % two) != BIG_ZERO) {
                if (found >= 0) return -1
                found = i
            }
            cur = cur shr 1
        }
        return found
    }

    private fun popcount(value: BigInt, width: Int): Int {
        var cur = value
        var count = 0
        val two = bigIntOf(2L)
        for (i in 0 until width) {
            if (cur == BIG_ZERO) break
            if ((cur % two) != BIG_ZERO) count++
            cur = cur shr 1
        }
        return count
    }

    private fun bvTerm(bits: List<Int>): SmtTerm = termSession.bvFromLiterals(IntArray(bits.size) { bits[it] })

    private fun cachedBinary(
        cache: BoundedLongIntCache,
        left: Int,
        right: Int,
        build: (Int, Int) -> Int,
    ): Int {
        val lo = minOf(left, right)
        val hi = maxOf(left, right)
        val key = (lo.toLong() shl Int.SIZE_BITS) or (hi.toLong() and LOW_INT_MASK)
        val existing = cache.getOrDefault(key, MISSING_GATE)
        if (existing != MISSING_GATE) return existing
        val gate = build(lo, hi)
        cache.put(key, gate)
        return gate
    }

    private fun canonicalOperands(operator: String, operands: List<List<Int>>): List<List<Int>> {
        if (operands.size != 2 || operator !in COMMUTATIVE_BINARY_OPS) return operands
        return if (compareWords(operands[0], operands[1]) > 0) listOf(operands[1], operands[0]) else operands
    }

    private fun compareWords(left: List<Int>, right: List<Int>): Int {
        val sizeCompare = left.size.compareTo(right.size)
        if (sizeCompare != 0) return sizeCompare
        for (i in left.indices) {
            val cmp = left[i].compareTo(right[i])
            if (cmp != 0) return cmp
        }
        return 0
    }

    private fun parsePositiveWidth(text: String): Int {
        if (text.isEmpty() || text.any { it !in '0'..'9' } || text.all { it == '0' }) bail()
        val value = text.toLongOrNull()
            ?: throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
        return checkWidth(value)
    }

    private fun parseNonNegativeIndex(text: String): Int {
        if (text.isEmpty() || text.any { it !in '0'..'9' }) bail()
        return text.toIntOrNull()
            ?: throw PolynomialSourceRepresentationDeclined("bitvector index exceeds representable size")
    }

    private fun checkWidth(width: Long): Int {
        if (width <= 0L) bail()
        if (width > Int.MAX_VALUE.toLong()) {
            throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
        }
        return width.toInt()
    }

    companion object {
        private const val HEX_BITS = 4
        private const val HEX_RADIX = 16
        private const val LOW_INT_MASK = 0xFFFF_FFFFL
        private const val MISSING_GATE = -1
        private const val OVERFLOW_BLAST_WEIGHT = 4L
        private const val AND_OR_GATE_CLAUSES = 3L
        private const val XOR_GATE_CLAUSES = 4L
        private const val ITE_GATE_CLAUSES = 4L
        private const val COMP_CLAUSES_PER_BIT = 7L
        private const val LESS_CLAUSES_PER_BIT = 8L
        private const val NEG_CLAUSES_PER_BIT = 10L
        private const val ADD_CLAUSES_PER_BIT = 17L

        val OPERATORS = setOf(
            "concat",
            "bvnot", "bvneg", "bvnego", "bvredor", "bvredand",
            "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor",
            "bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod",
            "bvshl", "bvlshr", "bvashr", "bvcomp",
            "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
            "bvuaddo", "bvsaddo", "bvusubo", "bvssubo", "bvsdivo", "bvumulo", "bvsmulo",
            "ubv_to_int", "sbv_to_int", "bv2nat", "bv2int",
        )

        val INDEXED_OPERATORS = setOf(
            "extract", "zero_extend", "sign_extend", "repeat",
            "rotate_left", "rotate_right", "int_to_bv", "int2bv",
        )

        private val TO_INT_OPS = setOf("ubv_to_int", "sbv_to_int", "bv2nat", "bv2int")
        private val UNARY_OPS = setOf("bvnot", "bvneg", "bvnego", "bvredor", "bvredand")
        private val ASSOCIATIVE_OPS = setOf("bvand", "bvor", "bvxor", "bvadd", "bvmul")
        private val COMMUTATIVE_BINARY_OPS = setOf(
            "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor",
            "bvadd", "bvmul", "bvcomp", "bvuaddo", "bvsaddo", "bvumulo", "bvsmulo",
        )
    }
}
