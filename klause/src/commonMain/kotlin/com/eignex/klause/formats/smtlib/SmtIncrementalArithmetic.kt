package com.eignex.klause.formats.smtlib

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
import com.eignex.util.numbers.remainderOf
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
    private val poll: () -> Unit,
    private val bail: () -> Nothing,
) {
    private class CacheFrame {
        val constDivMod = HashMap<Pair<Int, BigInt>, Pair<SmtTerm, SmtTerm>>()
        val varDivMod = HashMap<Long, Pair<SmtTerm, SmtTerm>>()
        val varRealDiv = HashMap<Long, SmtTerm>()
        val toInt = MutableIntObjectMap<SmtTerm>()
    }

    private val rootFixedConstants = MutableIntObjectMap<BigFraction>()
    private val frames = arrayListOf(CacheFrame())
    private var divByZeroSym: SmtFunctionSymbol? = null
    private var modByZeroSym: SmtFunctionSymbol? = null
    private var realDivByZeroSym: SmtFunctionSymbol? = null
    private var nextAux = 0

    fun onPush(count: Int) {
        repeat(count) { frames.add(CacheFrame()) }
    }

    fun onPop(count: Int) {
        repeat(count) {
            if (frames.size > 1) frames.removeAt(frames.lastIndex)
        }
    }

    fun reset() {
        rootFixedConstants.clear()
        frames.clear()
        frames.add(CacheFrame())
        divByZeroSym = null
        modByZeroSym = null
        realDivByZeroSym = null
        nextAux = 0
    }

    fun recordRootEquality(lhs: SmtTerm, rhs: SmtTerm) {
        if (lhs.sort != SmtTermSort.Int && lhs.sort != SmtTermSort.Real) return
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
        if (args.size < 2) bail()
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
            if (constDen == BigFraction.ZERO) return applyRealDivByZero(num)
            val reciprocal = BigFraction.of(constDen.den, constDen.num)
            return termSession.mul(reciprocal, num)
        }
        val key = pairKey(num.id, den.id)
        findVarRealDiv(key)?.let { return it }
        val q = termSession.declareConst(".rdiv.${nextAux++}", SmtTermSort.Real)
        val prod = termSession.mulNonlinear(den, q)
        val zero = termSession.realConst(BigFraction.ZERO)
        val denZero = termSession.eq(den, zero)
        termSession.assertPermanent(termSession.or(listOf(denZero, termSession.eq(prod, num))))
        termSession.assertPermanent(
            termSession.or(listOf(termSession.not(denZero), termSession.eq(q, applyRealDivByZero(num)))),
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
            val mag = if (c < BigFraction.ZERO) c.negated() else c
            return if (isReal) termSession.realConst(mag) else termSession.intConst(mag.num)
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
        findToInt(x.id)?.let { return it }
        val q = termSession.declareConst(".toint.${nextAux++}", SmtTermSort.Int)
        val qReal = termSession.toReal(q)
        val qPlus1 = termSession.add(listOf(qReal, termSession.realConst(BigFraction.ONE)))
        termSession.assertPermanent(termSession.le(qReal, x))
        termSession.assertPermanent(termSession.lt(x, qPlus1))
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
        val expConst = resolveRootConstant(args[1]) ?: bail()
        if (!expConst.isInteger) bail()
        val exponent = expConst.num
        val base = args[0]
        if (base.sort != SmtTermSort.Int && base.sort != SmtTermSort.Real) bail()
        val isReal = base.sort == SmtTermSort.Real || expectedSort == SmtTermSort.Real
        val alignedBase = if (isReal && base.sort == SmtTermSort.Int) termSession.toReal(base) else base
        if (exponent < BIG_ZERO) {
            if (operator != "**" || alignedBase.sort != SmtTermSort.Int) bail()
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
        if (exponent == BIG_ZERO) {
            return if (isReal) termSession.realConst(BigFraction.ONE) else termSession.intConst(BIG_ONE)
        }
        if (exponent == BIG_ONE) return alignedBase
        if (exponent > MAX_POWER_EXPONENT) bail()
        var e = exponent
        var curBase = alignedBase
        var acc: SmtTerm? = null
        while (e > BIG_ZERO) {
            poll()
            if (!e.remainderOf(BIG_TWO).isZero()) {
                acc = if (acc == null) curBase else multiply(listOf(acc, curBase), alignedBase.sort)
            }
            e /= BIG_TWO
            if (e > BIG_ZERO) {
                curBase = multiply(listOf(curBase, curBase), alignedBase.sort)
            }
        }
        return checkNotNull(acc)
    }

    fun recordOperationInterpretations(
        termModel: SmtTermModel,
        captured: MutableMap<String, SmtValue>,
        valueOfTerm: (SmtTerm, SmtSort) -> SmtValue,
    ) {
        recordDivByZeroInterpretation(
            symbol = divByZeroSym,
            key = "@operation:div",
            sort = SmtSort.Int,
            zeroValue = SmtValue.Integer("0"),
            termModel = termModel,
            captured = captured,
            valueOfTerm = valueOfTerm,
        )
        recordDivByZeroInterpretation(
            symbol = modByZeroSym,
            key = "@operation:mod",
            sort = SmtSort.Int,
            zeroValue = SmtValue.Integer("0"),
            termModel = termModel,
            captured = captured,
            valueOfTerm = valueOfTerm,
        )
        recordDivByZeroInterpretation(
            symbol = realDivByZeroSym,
            key = "@operation:/",
            sort = SmtSort.Real,
            zeroValue = SmtValue.Real("0.0"),
            termModel = termModel,
            captured = captured,
            valueOfTerm = valueOfTerm,
        )
    }

    private fun recordDivByZeroInterpretation(
        symbol: SmtFunctionSymbol?,
        key: String,
        sort: SmtSort,
        zeroValue: SmtValue,
        termModel: SmtTermModel,
        captured: MutableMap<String, SmtValue>,
        valueOfTerm: (SmtTerm, SmtSort) -> SmtValue,
    ) {
        val apps = symbol?.let(termModel::functionApplications).orEmpty()
        val entries = ArrayList<Pair<List<SmtValue>, SmtValue>>(apps.size)
        val seen = HashSet<SmtValue>()
        for ((argTerms, resTerm) in apps) {
            val argVal = valueOfTerm(argTerms.single(), sort)
            if (seen.add(argVal)) {
                entries.add(listOf(argVal, zeroValue) to valueOfTerm(resTerm, sort))
            }
        }
        val defaultVal = entries.lastOrNull()?.second ?: zeroValue
        captured[key] = SmtValue.Function(listOf(sort, sort), entries, defaultVal)
    }

    private fun euclideanDivMod(a: SmtTerm, b: SmtTerm): Pair<SmtTerm, SmtTerm> {
        val constA = resolveRootConstant(a)
        val constB = resolveRootConstant(b)
        if (constB != null) {
            if (!constB.isInteger) bail()
            val d = constB.num
            if (d == BIG_ZERO) return applyIntDivByZero(a) to applyIntModByZero(a)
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
            findConstDivMod(key)?.let { return it }
            val q = termSession.declareConst(".idiv.${nextAux++}", SmtTermSort.Int)
            val r = termSession.declareConst(".imod.${nextAux++}", SmtTermSort.Int)
            val zero = termSession.intConst(BIG_ZERO)
            val upper = termSession.intConst(d.abs() - BIG_ONE)
            val dqPlusR = termSession.add(listOf(termSession.mul(d, q), r))
            termSession.assertPermanent(termSession.eq(a, dqPlusR))
            termSession.assertPermanent(termSession.ge(r, zero))
            termSession.assertPermanent(termSession.le(r, upper))
            val pair = q to r
            frames.last().constDivMod[key] = pair
            return pair
        }

        val key = pairKey(a.id, b.id)
        findVarDivMod(key)?.let { return it }
        val q = termSession.declareConst(".idiv.${nextAux++}", SmtTermSort.Int)
        val r = termSession.declareConst(".imod.${nextAux++}", SmtTermSort.Int)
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
            termSession.or(listOf(termSession.not(bZero), termSession.eq(q, applyIntDivByZero(a)))),
        )
        termSession.assertPermanent(
            termSession.or(listOf(termSession.not(bZero), termSession.eq(r, applyIntModByZero(a)))),
        )
        val pair = q to r
        frames.last().varDivMod[key] = pair
        return pair
    }

    private fun applyIntDivByZero(a: SmtTerm): SmtTerm {
        val sym = divByZeroSym ?: termSession.declareFun(".div0", listOf(SmtTermSort.Int), SmtTermSort.Int).also {
            divByZeroSym = it
        }
        return termSession.apply(sym, listOf(a))
    }

    private fun applyIntModByZero(a: SmtTerm): SmtTerm {
        val sym = modByZeroSym ?: termSession.declareFun(".mod0", listOf(SmtTermSort.Int), SmtTermSort.Int).also {
            modByZeroSym = it
        }
        return termSession.apply(sym, listOf(a))
    }

    private fun applyRealDivByZero(a: SmtTerm): SmtTerm {
        val sym = realDivByZeroSym ?: termSession.declareFun(
            ".rdiv0",
            listOf(SmtTermSort.Real),
            SmtTermSort.Real,
        ).also { realDivByZeroSym = it }
        return termSession.apply(sym, listOf(a))
    }

    private fun ensureReal(term: SmtTerm): SmtTerm = when (term.sort) {
        SmtTermSort.Real -> term
        SmtTermSort.Int -> termSession.toReal(term)
        else -> bail()
    }

    private fun findConstDivMod(key: Pair<Int, BigInt>): Pair<SmtTerm, SmtTerm>? {
        for (i in frames.lastIndex downTo 0) frames[i].constDivMod[key]?.let { return it }
        return null
    }

    private fun findVarDivMod(key: Long): Pair<SmtTerm, SmtTerm>? {
        for (i in frames.lastIndex downTo 0) frames[i].varDivMod[key]?.let { return it }
        return null
    }

    private fun findVarRealDiv(key: Long): SmtTerm? {
        for (i in frames.lastIndex downTo 0) frames[i].varRealDiv[key]?.let { return it }
        return null
    }

    private fun findToInt(termId: Int): SmtTerm? {
        for (i in frames.lastIndex downTo 0) frames[i].toInt[termId]?.let { return it }
        return null
    }

    private fun pairKey(a: Int, b: Int): Long = (a.toLong() shl Int.SIZE_BITS) or (b.toLong() and LOW_INT_MASK)

    private companion object {
        val BIG_TWO: BigInt = bigIntOf(2L)

        // Larger constant exponents are delegated to snapshot polynomial lowering so exact
        // integer constant folding cannot blow up memory during incremental lowering.
        val MAX_POWER_EXPONENT: BigInt = bigIntOf(64L)
        const val LOW_INT_MASK = 0xFFFF_FFFFL
    }
}
