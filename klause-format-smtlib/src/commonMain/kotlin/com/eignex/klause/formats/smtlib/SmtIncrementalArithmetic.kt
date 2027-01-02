package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.theory.smt.SmtDivision
import com.eignex.klause.theory.smt.SmtFunctionSymbol
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.powerBySquaring
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

/**
 * Nonlinear and extended arithmetic lowering helper for [SmtLibIncrementalBackend].
 *
 * Keeps linear arithmetic linear whenever operands fold to constants or root-fixed constants,
 * lowers `abs`, `to_int`, `is_int`, `(_ divisible k)`, and constant-divisor `div`/`mod` directly
 * to exact linear relations, and routes genuine nonlinear products and variable-divisor divisions
 * through [SmtTermSession.mulNonlinear] with total division-by-zero uninterpreted functions.
 */
internal class SmtIncrementalArithmetic(
    private val termSession: SmtTermSession,
    private val realFunctions: SmtRealFunctions,
    private val poll: () -> Unit,
    private val bail: () -> Nothing,
) {
    private class CacheFrame {
        val constDivMod = HashMap<Pair<Int, BigInt>, Pair<SmtTerm, SmtTerm>>()
        val varDivMod = HashMap<Long, Pair<SmtTerm, SmtTerm>>()
        val varRealDiv = HashMap<Long, SmtTerm>()
        val toInt = MutableIntObjectMap<SmtTerm>()
    }

    // An operator leaves its value at a zero divisor to a function of the dividend.
    private class ZeroDivision(val operator: String, val name: String, val sort: SmtTermSort) {
        var symbol: SmtFunctionSymbol? = null
    }

    private class IntegerDivision(val name: String) {
        var symbol: SmtFunctionSymbol? = null
    }

    // A power that a recording session gave a name, since nothing before it fixes its exponent.
    private class OpenPower(
        val operator: String,
        val base: SmtTerm,
        val exponent: SmtTerm,
        val result: SmtTerm,
    )

    private val openPowers = ArrayList<OpenPower>()

    // The result of each power that got a name, by its operator and its operands.
    private val namedPowers = HashMap<Triple<String, Int, Int>, SmtTerm>()
    val hasOpenPowers: Boolean get() = openPowers.isNotEmpty()

    // Whether a power is open that has no value without the value of its exponent.
    val needsExponents: Boolean get() = openPowers.any { it.operator != "**" }

    private val rootFixedConstants = MutableIntObjectMap<BigFraction>()
    private val frames = arrayListOf(CacheFrame())
    private val divByZero = ZeroDivision("div", ".div0", SmtTermSort.Int)
    private val modByZero = ZeroDivision("mod", ".mod0", SmtTermSort.Int)
    private val realDivByZero = ZeroDivision("/", ".rdiv0", SmtTermSort.Real)
    private val quotients = IntegerDivision(".idiv")
    private val remainders = IntegerDivision(".imod")
    private var nextAux = 0

    fun pushFrame() {
        frames.add(CacheFrame())
    }

    fun popFrame() {
        if (frames.size > 1) frames.removeAt(frames.lastIndex)
    }

    fun reset() {
        openPowers.clear()
        namedPowers.clear()
        rootFixedConstants.clear()
        frames.clear()
        pushFrame()
        divByZero.symbol = null
        modByZero.symbol = null
        realDivByZero.symbol = null
        quotients.symbol = null
        remainders.symbol = null
        nextAux = 0
    }

    fun recordRootEquality(lhs: SmtTerm, rhs: SmtTerm) {
        if (lhs.sort != SmtTermSort.Int && lhs.sort != SmtTermSort.Real) return
        // An equality with slack leaves its terms apart, so neither has the value of the other.
        if (lhs.sort == SmtTermSort.Real && termSession.relaxesReals) return
        val leftConst = resolveRootConstant(lhs)
        val rightConst = resolveRootConstant(rhs)
        if (leftConst == null && rightConst != null) {
            if (rootFixedConstants[lhs.id] == null) rootFixedConstants.put(lhs.id, rightConst)
        } else if (rightConst == null && leftConst != null) {
            if (rootFixedConstants[rhs.id] == null) rootFixedConstants.put(rhs.id, leftConst)
        }
    }

    fun resolveRootConstant(term: SmtTerm): BigFraction? =
        termSession.constantRationalOrNull(term) ?: rootFixedConstants[term.id]

    fun multiply(args: List<SmtTerm>, expectedSort: SmtTermSort?): SmtTerm {
        if (args.isEmpty()) bail()
        val isReal = expectedSort == SmtTermSort.Real || args.any { it.sort == SmtTermSort.Real }
        var constFactor = BigFraction.ONE
        val nonConst = ArrayList<SmtTerm>(args.size)
        for (raw in args) {
            poll()
            if (raw.sort != SmtTermSort.Int && raw.sort != SmtTermSort.Real) bail()
            val c = resolveRootConstant(raw)
            if (c != null) {
                constFactor *= c
            } else {
                val aligned = if (isReal && raw.sort == SmtTermSort.Int) termSession.toReal(raw) else raw
                nonConst.add(aligned)
            }
        }
        if (constFactor == BigFraction.ZERO) {
            return if (isReal) termSession.realConst(BigFraction.ZERO) else termSession.intConst(BIG_ZERO)
        }
        if (nonConst.isEmpty()) {
            return if (isReal) {
                termSession.realConst(constFactor)
            } else {
                if (!constFactor.isInteger) bail()
                termSession.intConst(constFactor.num)
            }
        }
        var acc = nonConst[0]
        for (i in 1 until nonConst.size) {
            poll()
            acc = termSession.mulNonlinear(acc, nonConst[i])
        }
        if (constFactor == BigFraction.ONE) return acc
        return if (isReal) {
            termSession.mul(constFactor, acc)
        } else {
            if (!constFactor.isInteger) bail()
            termSession.mul(constFactor.num, acc)
        }
    }

    fun divideReal(args: List<SmtTerm>): SmtTerm {
        if (args.size < 2) bail()
        var acc = ensureReal(args[0])
        for (i in 1 until args.size) {
            poll()
            acc = divideRealBinary(acc, ensureReal(args[i]))
        }
        return acc
    }

    private fun divideRealBinary(num: SmtTerm, den: SmtTerm): SmtTerm {
        val constDen = resolveRootConstant(den)
        if (constDen != null) {
            if (constDen == BigFraction.ZERO) return realDivByZero.of(num)
            val reciprocal = BigFraction.of(constDen.den, constDen.num)
            return termSession.mul(reciprocal, num)
        }
        val key = pairKey(num.id, den.id)
        frames.innermost { it.varRealDiv[key] }?.let { return it }
        val q = termSession.declareConst(".rdiv.${nextAux++}", SmtTermSort.Real)
        val prod = termSession.mulNonlinear(den, q)
        val zero = termSession.realConst(BigFraction.ZERO)
        val denZero = termSession.eq(den, zero)
        termSession.assertPermanent(termSession.or(listOf(denZero, termSession.eq(prod, num))))
        termSession.assertPermanent(
            termSession.or(listOf(termSession.not(denZero), termSession.eq(q, realDivByZero.of(num)))),
        )
        frames.last().varRealDiv[key] = q
        return q
    }

    fun intDiv(args: List<SmtTerm>): SmtTerm {
        if (args.size < 2) bail()
        var acc = args[0]
        if (acc.sort != SmtTermSort.Int) bail()
        for (i in 1 until args.size) {
            poll()
            val rhs = args[i]
            if (rhs.sort != SmtTermSort.Int) bail()
            acc = euclideanDivMod(acc, rhs).first
        }
        return acc
    }

    fun intMod(args: List<SmtTerm>): SmtTerm {
        if (args.size != 2) bail()
        if (args[0].sort != SmtTermSort.Int || args[1].sort != SmtTermSort.Int) bail()
        return euclideanDivMod(args[0], args[1]).second
    }

    fun divisible(divisorText: String, args: List<SmtTerm>): SmtTerm {
        if (args.size != 1 || args[0].sort != SmtTermSort.Int) bail()
        if (!isSmtNumeral(divisorText)) bail()
        val k = parseBigInt(divisorText)
        if (k <= BIG_ZERO) bail()
        if (k == BIG_ONE) return termSession.boolConst(true)
        val (_, rem) = euclideanDivMod(args[0], termSession.intConst(k))
        return termSession.eq(rem, termSession.intConst(BIG_ZERO))
    }

    fun abs(args: List<SmtTerm>, expectedSort: SmtTermSort?): SmtTerm {
        if (args.size != 1) bail()
        val x = args[0]
        if (x.sort != SmtTermSort.Int && x.sort != SmtTermSort.Real) bail()
        val isReal = x.sort == SmtTermSort.Real || expectedSort == SmtTermSort.Real
        val aligned = if (isReal && x.sort == SmtTermSort.Int) termSession.toReal(x) else x
        val c = resolveRootConstant(aligned)
        if (c != null) {
            val mag = c.abs()
            return if (isReal) termSession.realConst(mag) else termSession.intConst(mag.num)
        }
        if (termSession.recordsClauses) {
            return if (isReal && x.sort == SmtTermSort.Int) {
                termSession.toReal(termSession.recordedAbs(x))
            } else {
                termSession.recordedAbs(aligned)
            }
        }
        val zero = if (isReal) termSession.realConst(BigFraction.ZERO) else termSession.intConst(BIG_ZERO)
        return termSession.ite(termSession.lt(aligned, zero), termSession.neg(aligned), aligned)
    }

    fun toInt(args: List<SmtTerm>): SmtTerm {
        if (args.size != 1) bail()
        val x = args[0]
        if (x.sort == SmtTermSort.Int) return x
        if (x.sort != SmtTermSort.Real) bail()
        val c = resolveRootConstant(x)
        if (c != null) return termSession.intConst(c.floor().num)
        frames.innermost { it.toInt[x.id] }?.let { return it }
        val q = termSession.declareConst(".toint.${nextAux++}", SmtTermSort.Int)
        val qReal = termSession.toReal(q)
        val qPlus1 = termSession.add(listOf(qReal, termSession.realConst(BigFraction.ONE)))
        termSession.assertPermanentLinearRelation(qReal, LinearOp.LE, x)
        termSession.assertPermanentLinearRelation(x, LinearOp.LE, qPlus1, strict = true)
        frames.last().toInt.put(x.id, q)
        return q
    }

    fun isInt(args: List<SmtTerm>): SmtTerm {
        if (args.size != 1) bail()
        val x = args[0]
        if (x.sort == SmtTermSort.Int) return termSession.boolConst(true)
        if (x.sort != SmtTermSort.Real) bail()
        val c = resolveRootConstant(x)
        if (c != null) return termSession.boolConst(c.isInteger)
        return termSession.eq(x, termSession.toReal(toInt(args)))
    }

    fun power(operator: String, args: List<SmtTerm>, expectedSort: SmtTermSort?): SmtTerm {
        if (args.size != 2) bail()
        val base = args[0]
        if (base.sort != SmtTermSort.Int && base.sort != SmtTermSort.Real) bail()
        val isReal = base.sort == SmtTermSort.Real || expectedSort == SmtTermSort.Real
        val alignedBase = if (isReal && base.sort == SmtTermSort.Int) termSession.toReal(base) else base
        val exponent = resolveRootConstant(args[1])
        // Only the integer powers have a value at a negative exponent, and the caller converts it.
        if (exponent != null) return power(operator, if (exponent.signum() < 0) base else alignedBase, exponent)
        if (!termSession.recordsClauses) bail()
        // An integer power stays one where a real is expected, and the caller converts its result.
        val openBase = if (operator == "**") base else alignedBase
        return namedPowers.getOrPut(Triple(operator, openBase.id, args[1].id)) {
            termSession.declareConst(".power.${nextAux++}", openBase.sort).also {
                openPowers.add(OpenPower(operator, openBase, args[1], it))
            }
        }
    }

    // States the powers whose exponent has a value by [numberOf], and answers whether there was one.
    fun stateFixedPowers(numberOf: (SmtTerm) -> BigFraction?): Boolean {
        val open = openPowers.toList()
        openPowers.clear()
        for (waiting in open) {
            poll()
            // An exponent that the rows give a fraction refutes the script, so any statement of the power is right.
            val exponent = numberOf(waiting.exponent)?.takeIf { it.isInteger }
            if (exponent == null) {
                openPowers.add(waiting)
            } else {
                val value = power(waiting.operator, waiting.base, exponent)
                termSession.assertPermanentLinearRelation(waiting.result, LinearOp.EQ, value)
            }
        }
        return openPowers.size < open.size
    }

    // States every power that is left for any exponent.
    fun stateUnknownPowers() {
        val open = openPowers.toList()
        openPowers.clear()
        for (waiting in open) {
            poll()
            stateUnknownPower(waiting)
        }
    }

    // States an integer power by the cases of its definition. The size of the result is that of the exponential of the
    // exponent times the logarithm of the base, and its sign follows the parity of the exponent.
    private fun stateUnknownPower(power: OpenPower) {
        if (power.operator != "**") {
            smtUnsupported("'${power.operator}' needs an exponent with a fixed value, and the script leaves one open")
        }
        val base = power.base
        val exponent = power.exponent
        val result = power.result
        val zero = termSession.intConst(BIG_ZERO)
        val one = termSession.intConst(BIG_ONE)
        val minusOne = termSession.intConst(-BIG_ONE)
        val isPositivePower = termSession.gt(exponent, zero)
        val isOne = termSession.eq(base, one)
        val isMinusOne = termSession.eq(base, minusOne)
        fun state(conditions: List<SmtTerm>, conclusion: SmtTerm) =
            termSession.assertRootClause(conditions.map(termSession::not) + conclusion)
        state(listOf(termSession.eq(exponent, zero)), termSession.eq(result, one))
        state(listOf(isOne), termSession.eq(result, one))
        state(
            listOf(termSession.lt(exponent, zero), termSession.not(isOne), termSession.not(isMinusOne)),
            termSession.eq(result, zero),
        )
        state(listOf(isPositivePower, termSession.eq(base, zero)), termSession.eq(result, zero))

        val isNegative = termSession.lt(base, zero)
        val isNegated = if (isNever(isNegative)) {
            isNegative
        } else {
            val parity = euclideanDivMod(exponent, termSession.intConst(BIG_TWO)).second
            termSession.and(listOf(isNegative, termSession.eq(parity, one)))
        }
        state(listOf(isMinusOne, termSession.not(isNegated)), termSession.eq(result, one))
        state(listOf(isMinusOne, isNegated), termSession.eq(result, minusOne))

        val size = abs(listOf(base), SmtTermSort.Int)
        val isLarge = termSession.gt(size, one)
        if (isNever(isLarge)) return
        // The logarithm needs a positive argument whatever the base is.
        val magnitude = realFunctions.power(termSession.ite(isLarge, size, one), exponent)
        val realResult = termSession.toReal(result)
        state(
            listOf(isPositivePower, isLarge, termSession.not(isNegated)),
            termSession.eq(realResult, magnitude),
        )
        if (isNever(isNegated)) return
        state(listOf(isPositivePower, isLarge, isNegated), termSession.eq(realResult, termSession.neg(magnitude)))
    }

    private fun isNever(condition: SmtTerm): Boolean =
        termSession.resolveRootLiteral(termSession.boolLiteralOf(condition)) == termSession.falseLiteral

    private fun power(operator: String, alignedBase: SmtTerm, exact: BigFraction): SmtTerm {
        if (!exact.isInteger) bail()
        val exponent = exact.num
        if (exponent < BIG_ZERO) {
            if (operator != "**") {
                if (!termSession.recordsClauses) bail()
                smtUnsupported("'$operator' needs a nonnegative exponent, not $exponent")
            }
            val zero = termSession.intConst(BIG_ZERO)
            val one = termSession.intConst(BIG_ONE)
            val minusOne = termSession.intConst(-BIG_ONE)
            val negUnit = if (exponent.remainderOf(BIG_TWO).isZero()) one else minusOne
            return termSession.ite(
                termSession.eq(alignedBase, one),
                one,
                termSession.ite(termSession.eq(alignedBase, minusOne), negUnit, zero),
            )
        }
        val constant = resolveRootConstant(alignedBase)
        // A number of more than Int.MAX_VALUE bits has no representation.
        if (constant != null && bigIntOf(constant.maxBitLength() - 1L) * exponent >= bigIntOf(Int.MAX_VALUE)) {
            if (!termSession.recordsClauses) bail()
            throw PolynomialSourceRepresentationDeclined("a value of '$operator' exceeds representable size")
        }
        return raise(alignedBase, exponent)
    }

    private fun raise(base: SmtTerm, exponent: BigInt): SmtTerm {
        val isReal = base.sort == SmtTermSort.Real
        val one = if (isReal) termSession.realConst(BigFraction.ONE) else termSession.intConst(BIG_ONE)
        fun raised(count: Int): SmtTerm =
            powerBySquaring(base, one, count, poll) { a, b -> multiply(listOf(a, b), base.sort) }
        if (exponent <= bigIntOf(Int.MAX_VALUE)) return raised(exponent.toLongExact().toInt())
        // The largest power of two that an Int holds splits the exponent.
        val split = 1 shl (Int.SIZE_BITS - 2)
        val low = exponent.remainderOf(bigIntOf(split)).toLongExact().toInt()
        val high = raise(raised(split), exponent / bigIntOf(split))
        return multiply(listOf(high, raised(low)), base.sort)
    }

    fun recordOperationInterpretations(
        termModel: SmtTermModel,
        captured: MutableMap<String, SmtValue>,
        valueOfTerm: (SmtTerm, SmtSort) -> SmtValue,
    ) {
        for (operation in listOf(divByZero, modByZero, realDivByZero)) {
            val real = operation.sort == SmtTermSort.Real
            val sort: SmtSort = if (real) SmtSort.Real else SmtSort.Int
            val zeroValue: SmtValue = if (real) SmtValue.Real("0.0") else SmtValue.Integer("0")
            val apps = operation.symbol?.let(termModel::functionApplications).orEmpty()
            val entries = ArrayList<Pair<List<SmtValue>, SmtValue>>(apps.size)
            val seen = HashSet<SmtValue>()
            for ((argTerms, resTerm) in apps) {
                val argVal = valueOfTerm(argTerms.single(), sort)
                if (seen.add(argVal)) {
                    entries.add(listOf(argVal, zeroValue) to valueOfTerm(resTerm, sort))
                }
            }
            val defaultVal = entries.lastOrNull()?.second ?: zeroValue
            captured["@operation:${operation.operator}"] = SmtValue.Function(listOf(sort, sort), entries, defaultVal)
        }
    }

    private fun euclideanDivMod(a: SmtTerm, b: SmtTerm): Pair<SmtTerm, SmtTerm> {
        val constA = resolveRootConstant(a)
        val constB = resolveRootConstant(b)
        if (constB != null) {
            if (!constB.isInteger) bail()
            val d = constB.num
            if (d == BIG_ZERO) return divByZero.of(a) to modByZero.of(a)
            if (constA != null) {
                if (!constA.isInteger) bail()
                var r = constA.num.remainderOf(d)
                if (r < BIG_ZERO) r += d.abs()
                val q = (constA.num - r) / d
                return termSession.intConst(q) to termSession.intConst(r)
            }
            if (d == BIG_ONE) return a to termSession.intConst(BIG_ZERO)
            if (d == -BIG_ONE) return termSession.neg(a) to termSession.intConst(BIG_ZERO)
            val key = a.id to d
            frames.innermost { it.constDivMod[key] }?.let { return it }
            val q = termSession.declareConst(".idiv.${nextAux++}", SmtTermSort.Int)
            val r = termSession.declareBoundedIntConst(lower = BIG_ZERO, upper = d.abs() - BIG_ONE)
            val dqPlusR = termSession.add(listOf(termSession.mul(d, q), r))
            termSession.assertPermanentLinearRelation(a, LinearOp.EQ, dqPlusR)
            if (termSession.recordsClauses) termSession.recordedDivisions += SmtDivision(a, d, q, r)
            val pair = q to r
            frames.last().constDivMod[key] = pair
            return pair
        }

        val key = pairKey(a.id, b.id)
        frames.innermost { it.varDivMod[key] }?.let { return it }
        val q = quotients.of(a, b)
        val r = remainders.of(a, b)
        val prod = termSession.mulNonlinear(b, q)
        val zero = termSession.intConst(BIG_ZERO)
        val bZero = termSession.eq(b, zero)
        val bPos = termSession.gt(b, zero)
        val bNeg = termSession.lt(b, zero)
        val bqPlusR = termSession.add(listOf(prod, r))
        termSession.assertPermanent(termSession.or(listOf(bZero, termSession.eq(a, bqPlusR))))
        termSession.assertPermanent(termSession.or(listOf(bZero, termSession.ge(r, zero))))
        termSession.assertPermanent(termSession.or(listOf(termSession.not(bPos), termSession.lt(r, b))))
        termSession.assertPermanent(
            termSession.or(listOf(termSession.not(bNeg), termSession.lt(r, termSession.neg(b)))),
        )
        termSession.assertPermanent(
            termSession.or(listOf(termSession.not(bZero), termSession.eq(q, divByZero.of(a)))),
        )
        termSession.assertPermanent(
            termSession.or(listOf(termSession.not(bZero), termSession.eq(r, modByZero.of(a)))),
        )
        val pair = q to r
        frames.last().varDivMod[key] = pair
        return pair
    }

    private fun ZeroDivision.of(dividend: SmtTerm): SmtTerm {
        val function = symbol ?: termSession.declareFun(name, listOf(sort), sort).also { symbol = it }
        return termSession.apply(function, listOf(dividend))
    }

    // Divisions with equal operands have equal results. That follows from their definition only by nonlinear reasoning,
    // so a recording session, which states the congruence of its functions, takes them for functions.
    private fun IntegerDivision.of(dividend: SmtTerm, divisor: SmtTerm): SmtTerm {
        if (!termSession.recordsClauses) return termSession.declareConst("$name.${nextAux++}", SmtTermSort.Int)
        val function = symbol
            ?: termSession.declareFun(name, List(2) { SmtTermSort.Int }, SmtTermSort.Int).also { symbol = it }
        return termSession.apply(function, listOf(dividend, divisor))
    }

    private fun ensureReal(term: SmtTerm): SmtTerm = when (term.sort) {
        SmtTermSort.Real -> term
        SmtTermSort.Int -> termSession.toReal(term)
        else -> bail()
    }

    private fun pairKey(a: Int, b: Int): Long = (a.toLong() shl Int.SIZE_BITS) or (b.toLong() and LOW_INT_MASK)

    private companion object {
        val BIG_TWO: BigInt = bigIntOf(2L)
        const val LOW_INT_MASK = 0xFFFF_FFFFL
    }
}
