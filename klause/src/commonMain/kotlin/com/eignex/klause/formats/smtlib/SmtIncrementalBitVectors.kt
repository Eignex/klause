package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.GenerationalCache
import com.eignex.klause.lowering.LiteralGates
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.theory.smt.IncrementalBitVectorOpComponent
import com.eignex.klause.theory.smt.LazyBvOpKind
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.theory.smt.SmtTuning
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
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

    private val iteCache = GenerationalCache<IteKey, Int>(gateCacheLimit)
    private val wordOpCache = GenerationalCache<WordOpKey, SmtTerm>(gateCacheLimit)
    private val wordIteCache = GenerationalCache<WordIteKey, SmtTerm>(gateCacheLimit)
    private val divRemCache = GenerationalCache<Pair<List<Int>, List<Int>>, Pair<List<Int>, List<Int>>>(gateCacheLimit)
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

    private val gates = object : LiteralGates(termSession.gateClauses, gateCacheLimit) {
        override val one: Int get() = termSession.trueLiteral
        override val refuted: Boolean get() = termSession.isRootUnsat()

        override fun step() = poll()

        override fun resolve(literal: Int): Int = termSession.resolveRootLiteral(literal)

        override fun iteGate(condition: Int, yes: Int, no: Int): Int {
            val key = if ((condition and 1) == 1) IteKey(condition xor 1, no, yes) else IteKey(condition, yes, no)
            iteCache[key]?.let { return it }
            val gate = clauses.ite(key.condition, key.whenTrue, key.whenFalse)
            iteCache[key] = gate
            return gate
        }

        override fun clear() {
            super.clear()
            iteCache.clear()
        }
    }

    private val circuit = BitVectorCircuit(gates)

    fun reset() {
        gates.clear()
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
        val words = smtBitVectorMagnitudeWords(digits, width, poll) ?: bail()
        val chars = CharArray(width)
        for (bit in 0 until width) {
            poll()
            chars[width - 1 - bit] = if (smtBitVectorWordBit(words, bit)) '1' else '0'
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
        val leftConst = isConstantBits(left)
        val rightConst = isConstantBits(right)
        if (leftConst && rightConst) {
            val sum = IncrementalBitVectorOpComponent.evaluateExact(
                LazyBvOpKind.ADD,
                constantBitsToBigInt(left),
                constantBitsToBigInt(right),
                width,
            )
            return bigIntToConstBits(sum, width)
        }
        if (leftConst && isZeroBits(left)) return right
        if (rightConst && isZeroBits(right)) return left
        if (canEagerlyBlast(width.toLong() * ADD_CLAUSES_PER_BIT)) {
            return circuit.add(left, right)
        }
        return registerLazyWordOp(LazyBvOpKind.ADD, left, right)
    }

    private fun subtractBits(left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        if (left == right) return List(width) { gates.zero }
        val leftConst = isConstantBits(left)
        val rightConst = isConstantBits(right)
        if (leftConst && rightConst) {
            val diff = IncrementalBitVectorOpComponent.evaluateExact(
                LazyBvOpKind.SUB,
                constantBitsToBigInt(left),
                constantBitsToBigInt(right),
                width,
            )
            return bigIntToConstBits(diff, width)
        }
        if (rightConst && isZeroBits(right)) return left
        if (leftConst && isZeroBits(left)) return negateBits(right)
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
        if (isConstantBits(right)) {
            return shiftByConstantBits(kind, left, right)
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

    private fun shiftByConstantBits(kind: LazyBvOpKind, left: List<Int>, shiftBits: List<Int>): List<Int> {
        val width = left.size
        val fill = if (kind == LazyBvOpKind.ASHR) left.last() else gates.zero
        val o = gates.one
        var dist = 0L
        val widthLong = width.toLong()
        for (i in shiftBits.indices) {
            poll()
            if (shiftBits[i] == o) {
                if (i >= Int.SIZE_BITS - 1) return List(width) { fill }
                dist += 1L shl i
                if (dist >= widthLong) return List(width) { fill }
            }
        }
        val shift = dist.toInt()
        if (shift == 0) return left
        return when (kind) {
            LazyBvOpKind.SHL -> List(width) { i -> if (i < shift) gates.zero else left[i - shift] }
            LazyBvOpKind.LSHR -> List(width) { i -> if (i + shift < width) left[i + shift] else gates.zero }
            LazyBvOpKind.ASHR -> List(width) { i -> if (i + shift < width) left[i + shift] else fill }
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
        val leftConst = isConstantBits(left)
        val rightConst = isConstantBits(right)
        if (leftConst && rightConst) {
            val product = IncrementalBitVectorOpComponent.evaluateExact(
                LazyBvOpKind.MUL,
                constantBitsToBigInt(left),
                constantBitsToBigInt(right),
                width,
            )
            return bigIntToConstBits(product, width)
        }
        if (leftConst) return multiplyByConstant(right, left)
        if (rightConst) return multiplyByConstant(left, right)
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

    private fun multiplyByConstant(variable: List<Int>, constBits: List<Int>): List<Int> {
        val width = variable.size
        val z = gates.zero
        val packed = constantPopAndLsb(constBits)
        val posPop = (packed ushr Int.SIZE_BITS).toInt()
        val lsb = packed.toInt()
        if (posPop == 0) return List(width) { z }
        if (posPop == 1) {
            return if (lsb == 0) variable else shiftLeftConst(variable, lsb)
        }
        // Two's-complement negation of a non-zero width-bit constant flips every bit strictly above lsb.
        val negPop = width - lsb - posPop + 1
        if (negPop == 1) {
            return if (lsb == 0) negateBits(variable) else negateBits(shiftLeftConst(variable, lsb))
        }
        val nonZeroVar = countNonZeroBits(variable)
        if (nonZeroVar == 0) return List(width) { z }
        val effectivePop = minOf(posPop, negPop + 1)
        val bitProduct = effectivePop.toLong() * nonZeroVar.toLong()
        if (bitProduct <= SmtTuning.EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT.toLong() &&
            canEagerlyBlast(bitProduct * ADD_CLAUSES_PER_BIT)
        ) {
            return if (negPop + 1 < posPop) {
                negateBits(circuit.multiply(variable, negatedConstBits(constBits, lsb)))
            } else {
                circuit.multiply(variable, constBits)
            }
        }
        return registerLazyWordOp(LazyBvOpKind.MUL, variable, constBits)
    }

    private fun divModBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        val leftConst = isConstantBits(left)
        val rightConst = isConstantBits(right)
        if (leftConst && rightConst) {
            val value = IncrementalBitVectorOpComponent.evaluateExact(
                kind,
                constantBitsToBigInt(left),
                constantBitsToBigInt(right),
                width,
            )
            return bigIntToConstBits(value, width)
        }
        if (rightConst) {
            val packed = constantPopAndLsb(right)
            val pop = (packed ushr Int.SIZE_BITS).toInt()
            val lsb = packed.toInt()
            if (pop == 0) {
                return when (kind) {
                    LazyBvOpKind.UDIV -> List(width) { gates.one }
                    LazyBvOpKind.UREM, LazyBvOpKind.SREM, LazyBvOpKind.SMOD -> left
                    LazyBvOpKind.SDIV -> circuit.ite(
                        left.last(),
                        List(width) { i -> if (i == 0) gates.one else gates.zero },
                        List(width) { gates.one },
                    )
                    else -> bail()
                }
            }
            if (pop == 1 && lsb == 0) {
                return when (kind) {
                    LazyBvOpKind.UDIV, LazyBvOpKind.SDIV -> left
                    LazyBvOpKind.UREM, LazyBvOpKind.SREM, LazyBvOpKind.SMOD -> List(width) { gates.zero }
                    else -> bail()
                }
            }
            if (pop == 1 && (kind == LazyBvOpKind.UDIV || kind == LazyBvOpKind.UREM)) {
                return if (kind == LazyBvOpKind.UDIV) {
                    List(width) { i -> if (i + lsb < width) left[i + lsb] else gates.zero }
                } else {
                    List(width) { i -> if (i < lsb) left[i] else gates.zero }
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

    private fun isConstantBits(bits: List<Int>): Boolean {
        val z = gates.zero
        val o = gates.one
        for (i in bits.indices) {
            poll()
            val bit = bits[i]
            if (bit != z && bit != o) return false
        }
        return true
    }

    private fun isZeroBits(bits: List<Int>): Boolean {
        val z = gates.zero
        for (i in bits.indices) {
            poll()
            if (bits[i] != z) return false
        }
        return true
    }

    private fun constantValueOrNull(bits: List<Int>): BigInt? {
        if (!isConstantBits(bits)) return null
        return constantBitsToBigInt(bits)
    }

    private fun constantBitsToBigInt(bits: List<Int>): BigInt {
        val o = gates.one
        val width = bits.size
        val words = LongArray((width + BV_WORD_MASK) ushr BV_WORD_SHIFT)
        var topWord = -1
        for (i in 0 until width) {
            poll()
            if (bits[i] == o) {
                val w = i ushr BV_WORD_SHIFT
                words[w] = words[w] or (1L shl (i and BV_WORD_MASK))
                topWord = w
            }
        }
        if (topWord < 0) return BIG_ZERO
        return packBigIntMagnitudeWords(words, topWord + 1, poll)
    }

    private fun bigIntToConstBits(value: BigInt, width: Int): List<Int> {
        val z = gates.zero
        val o = gates.one
        val words = unpackBigIntMagnitudeWords(value, poll)
        return List(width) { bit ->
            poll()
            if (smtBitVectorWordBit(words, bit)) o else z
        }
    }

    private fun constantPopAndLsb(bits: List<Int>): Long {
        val o = gates.one
        var pop = 0
        var lsb = -1
        for (i in bits.indices) {
            poll()
            if (bits[i] == o) {
                if (lsb < 0) lsb = i
                pop++
            }
        }
        return (pop.toLong() shl Int.SIZE_BITS) or (lsb.toLong() and LOW_WORD_MASK)
    }

    private fun negatedConstBits(constBits: List<Int>, lsb: Int): List<Int> {
        val z = gates.zero
        val o = gates.one
        return List(constBits.size) { i ->
            poll()
            when {
                i < lsb -> z
                i == lsb -> o
                else -> if (constBits[i] == o) z else o
            }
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

    private fun bvTerm(bits: List<Int>): SmtTerm = termSession.bvFromLiterals(IntArray(bits.size) { bits[it] })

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
        private const val LOW_WORD_MASK = 0xFFFF_FFFFL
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
