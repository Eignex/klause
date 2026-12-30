package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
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
import com.eignex.klause.theory.smt.bitsOf
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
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
    private data class IntToBvKey(val integerKey: Any, val width: Int)

    // Word cache keys can also contain ordinary circuit lists, so equality and hashing follow List.
    private class LiteralWord(val literals: IntArray) : AbstractList<Int>(), RandomAccess {
        override val size: Int get() = literals.size
        override fun get(index: Int): Int = literals[index]
        override fun hashCode(): Int = literals.contentHashCode()
        override fun equals(other: Any?): Boolean =
            if (other is LiteralWord) literals.contentEquals(other.literals) else super.equals(other)
    }

    private fun List<Int>.wordLiterals(): IntArray = if (this is LiteralWord) literals else toIntArray()

    private val iteCache = GenerationalCache<IteKey, Int>(gateCacheLimit)
    private val wordOpCache = GenerationalCache<WordOpKey, SmtTerm>(gateCacheLimit)
    private val wordIteCache = GenerationalCache<WordIteKey, SmtTerm>(gateCacheLimit)
    private val concatCache = GenerationalCache<List<Int>, SmtTerm>(gateCacheLimit)
    private val divRemCache = GenerationalCache<Pair<List<Int>, List<Int>>, Pair<List<Int>, List<Int>>>(gateCacheLimit)
    private val bitToIntCache = MutableIntObjectMap<SmtTerm>()
    private val intToBvFrames = arrayListOf(HashMap<IntToBvKey, SmtTerm>())

    // The word and the constant that a sum was built from.
    private val offsets = HashMap<List<Int>, Pair<List<Int>, List<Int>>>()

    private fun resolve(lit: Int): Int = termSession.resolveRootLiteral(lit)

    private fun resolvedBits(term: SmtTerm): List<Int> {
        val raw = termSession.bvLiterals(term)
        return LiteralWord(IntArray(raw.size) { resolve(raw[it]) })
    }

    private fun canEagerlyBlast(estimatedClauses: Long): Boolean {
        if (termSession.recordsClauses || estimatedClauses <= 0L) return true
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

    fun onPush(count: Int) {
        repeat(count) { intToBvFrames.add(HashMap()) }
    }

    fun onPop(count: Int) {
        repeat(count) {
            if (intToBvFrames.size > 1) intToBvFrames.removeAt(intToBvFrames.lastIndex)
        }
    }

    fun reset() {
        gates.clear()
        wordOpCache.clear()
        wordIteCache.clear()
        concatCache.clear()
        divRemCache.clear()
        bitToIntCache.clear()
        intToBvFrames.clear()
        intToBvFrames.add(HashMap())
        offsets.clear()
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
        val outBits = if (gateBits == 0 || canEagerlyBlast(gateBits * LazyBvOpKind.ITE.clausesPerCell)) {
            circuit.ite(key.condition, key.whenTrue, key.whenFalse)
        } else {
            registerLazyWordOp(LazyBvOpKind.ITE, key.whenTrue, key.whenFalse, key.condition)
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
        checkWidth(digits.length.toLong() * HEX_BITS)
        return termSession.bvConst(smtHexadecimalBits(digits, poll))
    }

    fun parseIndexedLiteral(numeral: String, widthText: String): SmtTerm {
        if (!numeral.startsWith("bv")) bail()
        val digits = numeral.drop(2)
        if (digits.isEmpty() || digits.any { it !in '0'..'9' }) bail()
        val bits = smtBitVectorNumeralBits(digits, parsePositiveWidth(widthText), poll) ?: bail()
        return termSession.bvConst(bits)
    }

    fun parseSortWidth(widthText: String): Int = parsePositiveWidth(widthText)

    fun applyOperator(operator: String, args: List<SmtTerm>): SmtTerm {
        if (operator in SMT_WORD_TO_INT_OPERATORS) {
            if (args.size != 1 || args[0].sort !is SmtTermSort.BitVector) bail()
            return bvToInt(args[0], signed = operator == "sbv_to_int")
        }
        if (operator == "concat") {
            if (args.size < 2) bail()
            return concat(args)
        }
        val word = SMT_WORD_OPERATORS[operator] ?: bail()
        for (arg in args) {
            if (arg.sort !is SmtTermSort.BitVector) bail()
        }
        if (!word.admits(args.size)) bail()
        val operands = args.map(::resolvedBits)
        if (operands.any { it.size != operands[0].size }) bail()
        val key = WordOpKey(operator, canonicalWords(word.commutative, operands) { a, b -> a.compareTo(b) })
        wordOpCache[key]?.let { cached ->
            poll()
            return cached
        }
        val bits = word.build(operands, circuit::not, ::wordBits)
        val term = if (word.predicate) termSession.boolTermOf(bits[0]) else bvTerm(bits)
        wordOpCache[key] = term
        return term
    }

    // Concatenates MSB-first bit-vector [args] via shared slices without copying prefixes.
    fun concat(args: List<SmtTerm>): SmtTerm {
        if (args.size < 2) bail()
        var totalWidth = 0L
        val ids = ArrayList<Int>(args.size)
        for (arg in args) {
            poll()
            val sort = arg.sort as? SmtTermSort.BitVector ?: bail()
            totalWidth += sort.width.toLong()
            checkWidth(totalWidth)
            ids.add(arg.id)
        }
        concatCache[ids]?.let { cached ->
            poll()
            return cached
        }
        val term = termSession.bvConcat(args)
        concatCache[ids] = term
        return term
    }

    // The truth of an equality between two words, which every occurrence of the pair shares.
    fun equal(left: SmtTerm, right: SmtTerm): SmtTerm {
        if (left.id == right.id || termSession.bothHaveCcNodes(left, right)) return termSession.eq(left, right)
        val operands = listOf(resolvedBits(left), resolvedBits(right))
        val key = WordOpKey("=", canonicalWords(commutative = true, operands) { a, b -> a.compareTo(b) })
        wordOpCache[key]?.let { cached ->
            poll()
            return cached
        }
        return termSession.eq(left, right).also { wordOpCache[key] = it }
    }

    private fun wordBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> = when (kind) {
        LazyBvOpKind.AND, LazyBvOpKind.OR, LazyBvOpKind.XOR -> bitwiseBits(kind, left, right)
        LazyBvOpKind.ADD -> addBits(left, right)
        LazyBvOpKind.SUB -> subtractBits(left, right)
        LazyBvOpKind.MUL -> multiplyBits(left, right)
        LazyBvOpKind.UDIV, LazyBvOpKind.UREM,
        LazyBvOpKind.SDIV, LazyBvOpKind.SREM, LazyBvOpKind.SMOD,
        -> divModBits(kind, left, right)
        LazyBvOpKind.SHL, LazyBvOpKind.LSHR, LazyBvOpKind.ASHR -> shiftBits(kind, left, right)
        LazyBvOpKind.COMP -> compBits(left, right)
        LazyBvOpKind.REDOR, LazyBvOpKind.REDAND -> reductionBits(kind, left)
        LazyBvOpKind.UMULO, LazyBvOpKind.SMULO -> mulOverflowBits(kind, left, right)
        LazyBvOpKind.ULT, LazyBvOpKind.SLT ->
            if (left == right) listOf(gates.zero) else linearBits(kind, left, right)
        LazyBvOpKind.NEG, LazyBvOpKind.NEGO, LazyBvOpKind.UADDO, LazyBvOpKind.SADDO,
        LazyBvOpKind.SSUBO, LazyBvOpKind.SDIVO,
        -> linearBits(kind, left, right)
        LazyBvOpKind.ITE -> bail()
    }

    fun applyIndexedOperator(operator: String, rawIndices: List<String>, args: List<SmtTerm>): SmtTerm {
        if (args.size != 1) bail()
        if (operator == "int_to_bv" || operator == "int2bv") {
            if (rawIndices.size != 1 || args[0].sort != SmtTermSort.Int) bail()
            return intToBv(args[0], parsePositiveWidth(rawIndices[0]))
        }
        val sort = args[0].sort as? SmtTermSort.BitVector ?: bail()
        if (operator == "extract") {
            if (rawIndices.size != 2) bail()
            val high = parseNonNegativeIndex(rawIndices[0])
            val low = parseNonNegativeIndex(rawIndices[1])
            if (high >= sort.width || low > high) bail()
            poll()
            return termSession.bvExtract(args[0], high, low)
        }
        val bits = resolvedBits(args[0])
        return bvTerm(circuit.applyIndexed(operator, rawIndices, bits, { checkWidth(it) }, { bail() }))
    }

    // Reuses the word, quotient and bit-to-integer channels for repeated conversions of the same integer and width.
    private fun intToBv(integer: SmtTerm, width: Int): SmtTerm {
        termSession.constantRationalOrNull(integer)?.let { rational ->
            if (rational.isInteger) return constantIntToBv(rational.num, width)
        }
        val key = IntToBvKey(termSession.linearKey(integer), width)
        for (i in intToBvFrames.lastIndex downTo 0) {
            intToBvFrames[i][key]?.let { cached ->
                poll()
                return cached
            }
        }
        val bv = termSession.declareConst(".bv.i2bv", SmtTermSort.BitVector(width))
        val quotient = termSession.declareConst(".bv.i2bv.q", SmtTermSort.Int)
        val bvInt = bvToInt(bv, signed = false)
        val modulus = BIG_ONE shl width
        val rhs = termSession.add(listOf(bvInt, termSession.mul(modulus, quotient)))
        termSession.assertPermanentLinearRelation(integer, LinearOp.EQ, rhs)
        intToBvFrames.last()[key] = bv
        return bv
    }

    // Exact two's-complement modulo 2^[width] without allocating a 2^[width] modulus or full upfront array.
    private fun constantIntToBv(value: BigInt, width: Int): SmtTerm {
        val z = gates.zero
        val o = gates.one
        val bits = IntArrayList()
        when {
            value == BIG_ZERO -> {
                for (i in 0 until width) {
                    poll()
                    bits.add(z)
                }
            }
            value > BIG_ZERO -> {
                val words = unpackBigIntMagnitudeWords(value, poll)
                for (i in 0 until width) {
                    poll()
                    bits.add(if (smtBitVectorWordBit(words, i)) o else z)
                }
            }
            else -> {
                val words = unpackBigIntMagnitudeWords(-value, poll)
                var seenOne = false
                for (i in 0 until width) {
                    poll()
                    val bit = smtBitVectorWordBit(words, i)
                    bits.add(
                        when {
                            !seenOne && !bit -> z
                            !seenOne -> {
                                seenOne = true
                                o
                            }
                            else -> if (bit) z else o
                        },
                    )
                }
            }
        }
        return termSession.bvFromLiterals(bits.toIntArray())
    }

    private fun parseNonNegativeIndex(text: String): Int {
        if (text.isEmpty() || text.any { it !in '0'..'9' }) bail()
        return text.toIntOrNull()
            ?: throw PolynomialSourceRepresentationDeclined("bitvector index exceeds representable size")
    }

    // The integer a word stands for: [constant], and beside it the weight of each open bit that holds.
    class WordInteger(val constant: BigInt, val bits: List<Int>, val weights: List<BigInt>)

    fun integerValue(word: SmtTerm, signed: Boolean): WordInteger {
        val literals = termSession.bvLiterals(word)
        var constant = BIG_ZERO
        val bits = ArrayList<Int>()
        val weights = ArrayList<BigInt>()
        for (i in literals.indices) {
            poll()
            val bit = resolve(literals[i])
            if (bit == termSession.falseLiteral) continue
            val weight = if (signed && i == literals.lastIndex) -(BIG_ONE shl i) else (BIG_ONE shl i)
            if (bit == termSession.trueLiteral) {
                constant += weight
            } else {
                bits.add(bit)
                weights.add(weight)
            }
        }
        return WordInteger(constant, bits, weights)
    }

    private fun bvToInt(word: SmtTerm, signed: Boolean): SmtTerm {
        val value = integerValue(word, signed)
        val summands = ArrayList<SmtTerm>()
        for (i in value.bits.indices) {
            val bit = value.bits[i]
            val bitInt = bitToIntCache[bit] ?: termSession.ite(
                termSession.boolTermOf(bit),
                termSession.intConst(BIG_ONE),
                termSession.intConst(BIG_ZERO),
            ).also { bitToIntCache.put(bit, it) }
            summands.add(termSession.mul(value.weights[i], bitInt))
        }
        if (summands.isEmpty()) return termSession.intConst(value.constant)
        if (value.constant != BIG_ZERO) summands.add(termSession.intConst(value.constant))
        return if (summands.size == 1) summands[0] else termSession.add(summands)
    }

    private fun unsignedDivRemCached(left: List<Int>, right: List<Int>): Pair<List<Int>, List<Int>> {
        val key = left to right
        divRemCache[key]?.let { return it }
        val result = circuit.unsignedDivRem(left, right)
        divRemCache[key] = result
        return result
    }

    private fun circuitOrDeferred(kind: LazyBvOpKind, left: List<Int>, right: List<Int>, eager: Boolean): List<Int> =
        when {
            !eager -> registerLazyWordOp(kind, left, right)
            kind == LazyBvOpKind.UDIV -> unsignedDivRemCached(left, right).first
            kind == LazyBvOpKind.UREM -> unsignedDivRemCached(left, right).second
            else -> circuit.bitsOf(kind, left, right)
        }

    // Whether a circuit whose cells grow with the product of two bit counts is small enough to build at once.
    private fun fitsEagerProduct(cells: Long, clausesPerCell: Long): Boolean = termSession.recordsClauses ||
        (cells <= SmtTuning.EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT.toLong() && canEagerlyBlast(cells * clausesPerCell))

    // The bits of a kind over two constant words, or null when an operand is not constant.
    private fun foldedBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int>? {
        if (!isConstantBits(left) || !isConstantBits(right)) return null
        val width = left.size
        val value = IncrementalBitVectorOpComponent.evaluateExact(
            kind,
            constantBitsToBigInt(left),
            constantBitsToBigInt(right),
            width,
        )
        if (kind.predicate) return listOf(if (value == BIG_ONE) gates.one else gates.zero)
        return bigIntToConstBits(value, width)
    }

    // A kind whose circuit has one cell per bit and no cheaper form for a single constant operand.
    private fun linearBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        return foldedBits(kind, left, right)
            ?: circuitOrDeferred(kind, left, right, canEagerlyBlast(width.toLong() * kind.clausesPerCell))
    }

    private fun negateBits(value: List<Int>): List<Int> = linearBits(LazyBvOpKind.NEG, value, emptyList())

    private fun bitwiseBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        if (left == right) return if (kind == LazyBvOpKind.XOR) List(left.size) { gates.zero } else left
        val nonTrivial = countNonTrivialPairBits(left, right)
        return circuitOrDeferred(kind, left, right, canEagerlyBlast(nonTrivial.toLong() * kind.clausesPerCell))
    }

    private fun addBits(left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        foldedBits(LazyBvOpKind.ADD, left, right)?.let { return it }
        if (isZeroBits(left)) return right
        if (isZeroBits(right)) return left
        if (termSession.recordedArrays.nodes.isNotEmpty()) {
            if (isConstantBits(right)) return offsetBits(left, right)
            if (isConstantBits(left)) return offsetBits(right, left)
        }
        val eager = canEagerlyBlast(width.toLong() * LazyBvOpKind.ADD.clausesPerCell)
        return circuitOrDeferred(LazyBvOpKind.ADD, left, right, eager)
    }

    private fun subtractBits(left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        if (left == right) return List(width) { gates.zero }
        foldedBits(LazyBvOpKind.SUB, left, right)?.let { return it }
        if (isZeroBits(right)) return left
        if (isZeroBits(left)) return negateBits(right)
        if (termSession.recordedArrays.nodes.isNotEmpty() && isConstantBits(right)) {
            return offsetBits(left, negateBits(right))
        }
        val eager = canEagerlyBlast(width.toLong() * LazyBvOpKind.SUB.clausesPerCell)
        return circuitOrDeferred(LazyBvOpKind.SUB, left, right, eager)
    }

    // An address as one word plus one constant. Two addresses at different constants from one word then have opposite
    // literals in the lowest bit where the constants differ, which tells the indices of an array apart.
    private fun offsetBits(word: List<Int>, constant: List<Int>): List<Int> {
        val (base, offset) = offsets[word] ?: (word to null)
        val total = if (offset == null) constant else addBits(offset, constant)
        if (isZeroBits(total)) return base
        val sum = circuitOrDeferred(LazyBvOpKind.ADD, base, total, eager = true)
        offsets[sum] = base to total
        return sum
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
        return circuitOrDeferred(kind, left, right, fitsEagerProduct(gateProduct, kind.clausesPerCell))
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
        return if (kind == LazyBvOpKind.SHL) shiftLeftConst(left, shift) else shiftRightConst(left, shift, fill)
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

    private fun compBits(left: List<Int>, right: List<Int>): List<Int> {
        if (left == right) return listOf(gates.one)
        val z = gates.zero
        val o = gates.one
        var nonTrivial = 0
        var diffCount = 0
        for (i in left.indices) {
            val a = left[i]
            val b = right[i]
            if (a == b) continue
            if (a == (b xor 1)) return listOf(z)
            diffCount++
            if (a != z && a != o && b != z && b != o) nonTrivial++
        }
        val estClauses = nonTrivial * SmtTuning.BV_XOR_CLAUSES + diffCount * SmtTuning.BV_AND_CLAUSES
        return circuitOrDeferred(LazyBvOpKind.COMP, left, right, diffCount <= 1 || canEagerlyBlast(estClauses))
    }

    private fun reductionBits(kind: LazyBvOpKind, value: List<Int>): List<Int> {
        val neutral = if (kind == LazyBvOpKind.REDOR) gates.zero else gates.one
        var open = 0
        var single = neutral
        for (bit in value) {
            if (bit == (neutral xor 1)) return listOf(bit)
            if (bit != neutral) {
                open++
                single = bit
            }
        }
        if (open <= 1) return listOf(single)
        return circuitOrDeferred(kind, value, emptyList(), canEagerlyBlast((open - 1) * kind.clausesPerCell))
    }

    private fun multiplyBits(left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        foldedBits(LazyBvOpKind.MUL, left, right)?.let { return it }
        if (isConstantBits(left)) return multiplyByConstant(right, left)
        if (isConstantBits(right)) return multiplyByConstant(left, right)
        val leftNonZero = countNonZeroBits(left)
        val rightNonZero = countNonZeroBits(right)
        if (leftNonZero == 0 || rightNonZero == 0) return List(width) { gates.zero }
        val eager = fitsEagerProduct(leftNonZero.toLong() * rightNonZero.toLong(), LazyBvOpKind.MUL.clausesPerCell)
        return circuitOrDeferred(LazyBvOpKind.MUL, left, right, eager)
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
        val eager = fitsEagerProduct(bitProduct, LazyBvOpKind.MUL.clausesPerCell)
        if (eager && negPop + 1 < posPop) {
            return negateBits(circuit.multiply(variable, negatedConstBits(constBits, lsb)))
        }
        return circuitOrDeferred(LazyBvOpKind.MUL, variable, constBits, eager)
    }

    private fun divModBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        val width = left.size
        foldedBits(kind, left, right)?.let { return it }
        if (isConstantBits(right)) {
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
                    shiftRightConst(left, lsb, gates.zero)
                } else {
                    List(width) { i -> if (i < lsb) left[i] else gates.zero }
                }
            }
        }
        val leftNonZero = countNonZeroBits(left)
        val bitProduct = width.toLong() * width.toLong()
        val eager = if (leftNonZero == 0) canEagerlyBlast(bitProduct * kind.clausesPerCell)
        else fitsEagerProduct(bitProduct, kind.clausesPerCell)
        return circuitOrDeferred(kind, left, right, eager)
    }

    private fun mulOverflowBits(kind: LazyBvOpKind, left: List<Int>, right: List<Int>): List<Int> {
        foldedBits(kind, left, right)?.let { return it }
        val leftNonZero = countNonZeroBits(left)
        val rightNonZero = countNonZeroBits(right)
        if (leftNonZero == 0 || rightNonZero == 0) return listOf(gates.zero)
        val weightedProduct = leftNonZero.toLong() * rightNonZero.toLong() * SmtTuning.BV_OVERFLOW_PRODUCT_WEIGHT
        return circuitOrDeferred(kind, left, right, fitsEagerProduct(weightedProduct, SmtTuning.BV_ADDER_CLAUSES))
    }

    private fun registerLazyWordOp(
        kind: LazyBvOpKind,
        left: List<Int>,
        right: List<Int>,
        condition: Int = -1,
    ): List<Int> {
        if (termSession.isRootUnsat()) return List(if (kind.predicate) 1 else left.size) { gates.zero }
        val result = termSession.registerLazyBvOp(kind, left.wordLiterals(), right.wordLiterals(), condition)
        return LiteralWord(result)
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

    private fun shiftRightConst(bits: List<Int>, shift: Int, fill: Int): List<Int> =
        List(bits.size) { i -> if (i + shift < bits.size) bits[i + shift] else fill }

    private fun countNonZeroBits(bits: List<Int>): Int {
        val z = gates.zero
        var count = 0
        for (i in bits.indices) if (bits[i] != z) count++
        return count
    }

    private fun bvTerm(bits: List<Int>): SmtTerm = termSession.bvFromLiterals(bits.wordLiterals())

    private fun parsePositiveWidth(text: String): Int {
        if (text.isEmpty() || text.any { it !in '0'..'9' } || text.all { it == '0' }) bail()
        val value = text.toLongOrNull()
            ?: throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
        return checkWidth(value)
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
        private const val LOW_WORD_MASK = 0xFFFF_FFFFL

        val INDEXED_OPERATORS = setOf(
            "extract", "zero_extend", "sign_extend", "repeat",
            "rotate_left", "rotate_right", "int_to_bv", "int2bv",
        )
    }
}
