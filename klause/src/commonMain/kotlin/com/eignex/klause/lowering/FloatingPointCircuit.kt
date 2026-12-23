package com.eignex.klause.lowering

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl

/**
 * IEEE 754 floating-point circuit builder parameterized over any [BitVectorGates] backend.
 *
 * Packed `FloatingPoint(eb, sb)` values use `eb + sb` LSB-first bits:
 * - `[0, sb - 1)`: stored trailing significand (`sb - 1` bits)
 * - `[sb - 1, sb - 1 + eb)`: biased exponent (`eb` bits)
 * - `[eb + sb - 1]`: sign bit
 *
 * Every NaN value is canonicalized to `(sign = 0, exp = all-1s, sig = 10...0)` so structural
 * SMT-LIB equality (`=`) coincides with bit-vector equality across arrays, datatypes, and UF.
 *
 * Rounding modes use 3 LSB-first bits: `RNE=0`, `RNA=1`, `RTP=2`, `RTN=3`, `RTZ=4`.
 */
internal class FloatingPointCircuit<T>(
    private val bv: BitVectorCircuit<T>,
    private val gates: BitVectorGates<T>,
) {
    private val zero: T get() = gates.zero
    private val one: T get() = gates.one

    data class FpClassification<T>(
        val sign: T,
        val exp: List<T>,
        val sig: List<T>,
        val isExpZero: T,
        val isExpAllOne: T,
        val isSigZero: T,
        val isZero: T,
        val isSubnormal: T,
        val isNormal: T,
        val isInf: T,
        val isNaN: T,
        val isFinite: T,
        val isNegative: T,
        val isPositive: T,
    )

    private data class Unpacked<T>(
        val sign: T,
        val exp: List<T>,
        val sig: List<T>,
        val isNaN: T,
        val isInf: T,
        val isZero: T,
    )

    fun isValidRoundingMode(rm: List<T>): T {
        require(rm.size == 3)
        // Codes 0..4 are valid; 5, 6, 7 have rm[2] && (rm[1] || rm[0]).
        return gates.not(gates.and(rm[2], gates.or(rm[1], rm[0])))
    }

    fun roundingModeConst(mode: RoundingModeValue): List<T> =
        mode.toLsbBits().map { if (it) one else zero }

    fun canonicalNan(eb: Int, sb: Int): List<T> {
        val sig = List(sb - 1) { i -> if (i == sb - 2) one else zero }
        val exp = List(eb) { one }
        return sig + exp + listOf(zero)
    }

    fun zeroConst(eb: Int, sb: Int, negative: Boolean): List<T> =
        List(eb + sb - 1) { zero } + listOf(if (negative) one else zero)

    fun infConst(eb: Int, sb: Int, negative: Boolean): List<T> =
        List(sb - 1) { zero } + List(eb) { one } + listOf(if (negative) one else zero)

    fun maxNormalConst(eb: Int, sb: Int, negative: Boolean): List<T> =
        List(sb - 1) { one } +
            List(eb) { i -> if (i == 0) zero else one } +
            listOf(if (negative) one else zero)

    fun oneConst(eb: Int, sb: Int, negative: Boolean): List<T> {
        val bias = (BIG_ONE shl (eb - 1)) - BIG_ONE
        return List(sb - 1) { zero } + bigIntToBits(bias, eb) + listOf(if (negative) one else zero)
    }

    fun classify(eb: Int, sb: Int, bits: List<T>): FpClassification<T> {
        require(bits.size == eb + sb)
        val sig = bits.subList(0, sb - 1)
        val exp = bits.subList(sb - 1, sb - 1 + eb)
        val sign = bits[eb + sb - 1]
        val isExpZero = norAll(exp)
        val isExpAllOne = andAll(exp)
        val isSigZero = norAll(sig)
        val isZero = gates.and(isExpZero, isSigZero)
        val isSubnormal = gates.and(isExpZero, gates.not(isSigZero))
        val isNormal = gates.and(gates.not(isExpZero), gates.not(isExpAllOne))
        val isInf = gates.and(isExpAllOne, isSigZero)
        val isNaN = gates.and(isExpAllOne, gates.not(isSigZero))
        val isFinite = gates.not(isExpAllOne)
        val notNaN = gates.not(isNaN)
        val isNegative = gates.and(notNaN, sign)
        val isPositive = gates.and(notNaN, gates.not(sign))
        return FpClassification(
            sign = sign,
            exp = exp,
            sig = sig,
            isExpZero = isExpZero,
            isExpAllOne = isExpAllOne,
            isSigZero = isSigZero,
            isZero = isZero,
            isSubnormal = isSubnormal,
            isNormal = isNormal,
            isInf = isInf,
            isNaN = isNaN,
            isFinite = isFinite,
            isNegative = isNegative,
            isPositive = isPositive,
        )
    }

    fun canonicalizeNaN(eb: Int, sb: Int, bits: List<T>): List<T> {
        val c = classify(eb, sb, bits)
        return bv.ite(c.isNaN, canonicalNan(eb, sb), bits)
    }

    fun isValidCanonicalFp(eb: Int, sb: Int, bits: List<T>): T {
        val c = classify(eb, sb, bits)
        val isCanonicalNan = bv.equal(bits, canonicalNan(eb, sb))
        return gates.or(gates.not(c.isNaN), isCanonicalNan)
    }

    fun constructFp(signBit: T, expBits: List<T>, sigBits: List<T>): List<T> {
        val eb = expBits.size
        val sb = sigBits.size + 1
        return canonicalizeNaN(eb, sb, sigBits + expBits + listOf(signBit))
    }

    fun abs(eb: Int, sb: Int, x: List<T>): List<T> {
        val c = classify(eb, sb, x)
        val cleared = x.subList(0, eb + sb - 1) + listOf(zero)
        return bv.ite(c.isNaN, canonicalNan(eb, sb), cleared)
    }

    fun neg(eb: Int, sb: Int, x: List<T>): List<T> {
        val c = classify(eb, sb, x)
        val flipped = x.subList(0, eb + sb - 1) + listOf(gates.not(c.sign))
        return bv.ite(c.isNaN, canonicalNan(eb, sb), flipped)
    }

    fun fpEq(eb: Int, sb: Int, a: List<T>, b: List<T>): T {
        val ca = classify(eb, sb, a)
        val cb = classify(eb, sb, b)
        val neitherNaN = gates.and(gates.not(ca.isNaN), gates.not(cb.isNaN))
        val bothZero = gates.and(ca.isZero, cb.isZero)
        val exactSame = bv.equal(a, b)
        return gates.and(neitherNaN, gates.or(bothZero, exactSame))
    }

    fun fpLt(eb: Int, sb: Int, a: List<T>, b: List<T>): T {
        val ca = classify(eb, sb, a)
        val cb = classify(eb, sb, b)
        val neitherNaN = gates.and(gates.not(ca.isNaN), gates.not(cb.isNaN))
        val notBothZero = gates.not(gates.and(ca.isZero, cb.isZero))
        val magA = a.subList(0, eb + sb - 1)
        val magB = b.subList(0, eb + sb - 1)
        val sameSign = gates.not(gates.xor(ca.sign, cb.sign))
        val magLt = bv.unsignedLess(magA, magB)
        val magGt = bv.unsignedLess(magB, magA)
        val ordered = gates.ite(
            sameSign,
            gates.ite(ca.sign, magGt, magLt),
            ca.sign,
        )
        return gates.and(gates.and(neitherNaN, notBothZero), ordered)
    }

    fun fpLeq(eb: Int, sb: Int, a: List<T>, b: List<T>): T =
        gates.or(fpLt(eb, sb, a, b), fpEq(eb, sb, a, b))

    fun fpGt(eb: Int, sb: Int, a: List<T>, b: List<T>): T = fpLt(eb, sb, b, a)

    fun fpGeq(eb: Int, sb: Int, a: List<T>, b: List<T>): T = fpLeq(eb, sb, b, a)

    fun fpMin(
        eb: Int,
        sb: Int,
        a: List<T>,
        b: List<T>,
        minPosNegZeroSign: T,
        minNegPosZeroSign: T,
    ): List<T> {
        val ca = classify(eb, sb, a)
        val cb = classify(eb, sb, b)
        val posNegZero = gates.and(gates.and(ca.isZero, gates.not(ca.sign)), gates.and(cb.isZero, cb.sign))
        val negPosZero = gates.and(gates.and(ca.isZero, ca.sign), gates.and(cb.isZero, gates.not(cb.sign)))
        val bothOppZeros = gates.or(posNegZero, negPosZero)
        val zeroSign = gates.ite(posNegZero, minPosNegZeroSign, minNegPosZeroSign)
        val zeroRes = List(eb + sb - 1) { zero } + listOf(zeroSign)
        val ordered = bv.ite(fpLeq(eb, sb, a, b), a, b)
        val nonNaN = bv.ite(bothOppZeros, zeroRes, ordered)
        val aNaN = bv.ite(cb.isNaN, canonicalNan(eb, sb), b)
        return bv.ite(ca.isNaN, aNaN, bv.ite(cb.isNaN, a, nonNaN))
    }

    fun fpMax(
        eb: Int,
        sb: Int,
        a: List<T>,
        b: List<T>,
        maxPosNegZeroSign: T,
        maxNegPosZeroSign: T,
    ): List<T> {
        val ca = classify(eb, sb, a)
        val cb = classify(eb, sb, b)
        val posNegZero = gates.and(gates.and(ca.isZero, gates.not(ca.sign)), gates.and(cb.isZero, cb.sign))
        val negPosZero = gates.and(gates.and(ca.isZero, ca.sign), gates.and(cb.isZero, gates.not(cb.sign)))
        val bothOppZeros = gates.or(posNegZero, negPosZero)
        val zeroSign = gates.ite(posNegZero, maxPosNegZeroSign, maxNegPosZeroSign)
        val zeroRes = List(eb + sb - 1) { zero } + listOf(zeroSign)
        val ordered = bv.ite(fpGeq(eb, sb, a, b), a, b)
        val nonNaN = bv.ite(bothOppZeros, zeroRes, ordered)
        val aNaN = bv.ite(cb.isNaN, canonicalNan(eb, sb), b)
        return bv.ite(ca.isNaN, aNaN, bv.ite(cb.isNaN, a, nonNaN))
    }

    fun add(eb: Int, sb: Int, rm: List<T>, a: List<T>, b: List<T>): List<T> {
        val expW = unpackedExpWidth(eb, sb)
        val ua = unpack(eb, sb, a, expW)
        val ub = unpack(eb, sb, b, expW)

        val anyNaN = gates.or(ua.isNaN, ub.isNaN)
        val bothInf = gates.and(ua.isInf, ub.isInf)
        val infOppSign = gates.and(bothInf, gates.xor(ua.sign, ub.sign))
        val resNaN = gates.or(anyNaN, infOppSign)
        val resInf = gates.and(gates.not(resNaN), gates.or(ua.isInf, ub.isInf))
        val resInfSign = gates.ite(ua.isInf, ua.sign, ub.sign)
        val bothZero = gates.and(ua.isZero, ub.isZero)
        val bothZeroSign = gates.ite(
            gates.xor(ua.sign, ub.sign),
            isRTN(rm),
            ua.sign,
        )

        // Swap so larger magnitude (by exponent, then significand) is first.
        val expALtB = bv.signedLess(ua.exp, ub.exp)
        val expEq = bv.equal(ua.exp, ub.exp)
        val sigALtB = bv.unsignedLess(ua.sig, ub.sig)
        val swap = gates.or(
            ua.isZero,
            gates.and(gates.not(ub.isZero), gates.or(expALtB, gates.and(expEq, sigALtB))),
        )
        val bigSign = gates.ite(swap, ub.sign, ua.sign)
        val bigExp = bv.ite(swap, ub.exp, ua.exp)
        val bigSig = bv.ite(swap, ub.sig, ua.sig)
        val smallSign = gates.ite(swap, ua.sign, ub.sign)
        val smallExp = bv.ite(swap, ua.exp, ub.exp)
        val smallSig = bv.ite(swap, ua.sig, ub.sig)
        val smallZero = gates.ite(swap, ua.isZero, ub.isZero)

        // Align significands to width sb + 4: [leading0, sb bits, G, R, S].
        val alignW = sb + 4
        val bigAligned = listOf(zero, zero, zero) + bigSig + listOf(zero)
        val smallPre = bv.ite(
            smallZero,
            List(alignW) { zero },
            listOf(zero, zero, zero) + smallSig + listOf(zero),
        )
        val expDiff = bv.subtract(bigExp, smallExp) // non-negative when neither is zero
        val smallAligned = shiftRightSticky(smallPre, expDiff)

        val effectiveSub = gates.xor(bigSign, smallSign)
        val sumSig = bv.ite(
            effectiveSub,
            bv.subtract(bigAligned, smallAligned),
            bv.add(bigAligned, smallAligned),
        )

        val cancelledZero = norAll(sumSig)
        val (normSigFull, clz) = normalizeLeft(sumSig, expW)
        // sumSig had its implicit 1 at bit (sb + 2) (one below MSB sb + 3).
        // After normalizeLeft, MSB is at bit (sb + 3), so exponent adjusts by (1 - clz).
        val newExp = bv.subtract(bv.add(bigExp, intConst(1, expW)), clz)
        // Compress normSigFull (width sb + 4) down to sigGRS (width sb + 3) preserving sticky bit.
        val sigGRS = listOf(gates.or(normSigFull[0], normSigFull[1])) + normSigFull.subList(2, alignW)
        val packed = roundAndPack(eb, sb, rm, bigSign, newExp, sigGRS)

        val cancelledZeroVal = List(eb + sb - 1) { zero } + listOf(isRTN(rm))
        val finiteRes = bv.ite(
            bothZero,
            List(eb + sb - 1) { zero } + listOf(bothZeroSign),
            bv.ite(cancelledZero, cancelledZeroVal, packed),
        )
        val infVal = List(sb - 1) { zero } + List(eb) { one } + listOf(resInfSign)
        return bv.ite(resNaN, canonicalNan(eb, sb), bv.ite(resInf, infVal, finiteRes))
    }

    fun sub(eb: Int, sb: Int, rm: List<T>, a: List<T>, b: List<T>): List<T> =
        add(eb, sb, rm, a, neg(eb, sb, b))

    fun mul(eb: Int, sb: Int, rm: List<T>, a: List<T>, b: List<T>): List<T> {
        val expW = unpackedExpWidth(eb, sb)
        val ua = unpack(eb, sb, a, expW)
        val ub = unpack(eb, sb, b, expW)

        val resSign = gates.xor(ua.sign, ub.sign)
        val infTimesZero = gates.or(
            gates.and(ua.isInf, ub.isZero),
            gates.and(ua.isZero, ub.isInf),
        )
        val resNaN = gates.or(gates.or(ua.isNaN, ub.isNaN), infTimesZero)
        val resInf = gates.and(gates.not(resNaN), gates.or(ua.isInf, ub.isInf))
        val resZero = gates.and(gates.not(resNaN), gates.or(ua.isZero, ub.isZero))

        val prodW = 2 * sb
        val prod = bv.multiply(bv.extend(ua.sig, sb, signed = false), bv.extend(ub.sig, sb, signed = false))
        // Both ua.sig and ub.sig are in [2^(sb-1), 2^sb), so prod is in [2^(2*sb-2), 2^(2*sb)).
        val carryOut = prod[prodW - 1]
        val prodExp = bv.add(bv.add(ua.exp, ub.exp), bv.ite(carryOut, intConst(1, expW), intConst(0, expW)))
        // Normalize prod so MSB is at bit (prodW - 1).
        val normProd = bv.ite(carryOut, prod, listOf(zero) + prod.subList(0, prodW - 1))
        val sigGRS = compressToGRS(normProd, sb)
        val packed = roundAndPack(eb, sb, rm, resSign, prodExp, sigGRS)

        val zeroVal = List(eb + sb - 1) { zero } + listOf(resSign)
        val infVal = List(sb - 1) { zero } + List(eb) { one } + listOf(resSign)
        return bv.ite(
            resNaN,
            canonicalNan(eb, sb),
            bv.ite(resInf, infVal, bv.ite(resZero, zeroVal, packed)),
        )
    }

    fun div(eb: Int, sb: Int, rm: List<T>, a: List<T>, b: List<T>): List<T> {
        val expW = unpackedExpWidth(eb, sb)
        val ua = unpack(eb, sb, a, expW)
        val ub = unpack(eb, sb, b, expW)

        val resSign = gates.xor(ua.sign, ub.sign)
        val zeroDivZero = gates.and(ua.isZero, ub.isZero)
        val infDivInf = gates.and(ua.isInf, ub.isInf)
        val resNaN = gates.or(gates.or(ua.isNaN, ub.isNaN), gates.or(zeroDivZero, infDivInf))
        val resInf = gates.and(gates.not(resNaN), gates.or(ua.isInf, ub.isZero))
        val resZero = gates.and(gates.not(resNaN), gates.or(ua.isZero, ub.isInf))

        // Shift dividend left by (sb + 1) when ua.sig >= ub.sig, or (sb + 2) with exp - 1 when ua.sig < ub.sig,
        // guaranteeing quotient is in [2^(sb+1), 2^(sb+2)) (exact sb + 2 bits with MSB = 1 at bit sb + 1).
        val sigALtB = bv.unsignedLess(ua.sig, ub.sig)
        val divExp = bv.subtract(
            bv.subtract(ua.exp, ub.exp),
            bv.ite(sigALtB, intConst(1, expW), intConst(0, expW)),
        )
        val dividendW = 2 * sb + 2
        val shiftedA = bv.ite(
            sigALtB,
            List(sb + 2) { zero } + ua.sig,
            List(sb + 1) { zero } + ua.sig + listOf(zero),
        )
        val divisor = bv.extend(ub.sig, dividendW - sb, signed = false)
        // Avoid divide-by-zero in bv.unsignedDivRem when ub is zero (result will be discarded anyway).
        val safeDivisor = bv.ite(ub.isZero, intConst(1, dividendW), divisor)
        val (quot, rem) = bv.unsignedDivRem(shiftedA, safeDivisor)
        val remNonZero = orAll(rem)
        // quot has its leading 1 at bit (sb + 1); bits [0..sb+1] are width sb + 2 -> concat sticky bit at LSB.
        val sigGRS = listOf(remNonZero) + quot.subList(0, sb + 2)
        val packed = roundAndPack(eb, sb, rm, resSign, divExp, sigGRS)

        val zeroVal = List(eb + sb - 1) { zero } + listOf(resSign)
        val infVal = List(sb - 1) { zero } + List(eb) { one } + listOf(resSign)
        return bv.ite(
            resNaN,
            canonicalNan(eb, sb),
            bv.ite(resInf, infVal, bv.ite(resZero, zeroVal, packed)),
        )
    }

    fun fma(eb: Int, sb: Int, rm: List<T>, a: List<T>, b: List<T>, c: List<T>): List<T> {
        val expW = unpackedExpWidth(eb, sb)
        val ua = unpack(eb, sb, a, expW)
        val ub = unpack(eb, sb, b, expW)
        val uc = unpack(eb, sb, c, expW)

        val prodSign = gates.xor(ua.sign, ub.sign)
        val prodZero = gates.or(ua.isZero, ub.isZero)
        val prodInf = gates.or(ua.isInf, ub.isInf)
        val infTimesZero = gates.or(
            gates.and(ua.isInf, ub.isZero),
            gates.and(ua.isZero, ub.isInf),
        )
        val prodAndCOppInf = gates.and(gates.and(prodInf, uc.isInf), gates.xor(prodSign, uc.sign))
        val resNaN = gates.or(
            gates.or(gates.or(ua.isNaN, ub.isNaN), uc.isNaN),
            gates.or(infTimesZero, prodAndCOppInf),
        )
        val resInf = gates.and(gates.not(resNaN), gates.or(prodInf, uc.isInf))
        val resInfSign = gates.ite(prodInf, prodSign, uc.sign)
        val bothZero = gates.and(prodZero, uc.isZero)
        val bothZeroSign = gates.ite(gates.xor(prodSign, uc.sign), isRTN(rm), prodSign)

        // Exact product of ua.sig and ub.sig (width 2 * sb, normalized so MSB = 1 at bit 2*sb - 1).
        val prodW = 2 * sb
        val rawProd = bv.multiply(bv.extend(ua.sig, sb, signed = false), bv.extend(ub.sig, sb, signed = false))
        val prodCarry = rawProd[prodW - 1]
        val prodExp = bv.add(bv.add(ua.exp, ub.exp), bv.ite(prodCarry, intConst(1, expW), intConst(0, expW)))
        val prodSig = bv.ite(
            prodZero,
            List(prodW) { zero },
            bv.ite(prodCarry, rawProd, listOf(zero) + rawProd.subList(0, prodW - 1)),
        )
        // Extend c.sig to width prodW = 2 * sb (with sb trailing zeros) so both operands share precision 2*sb!
        val cSig = bv.ite(uc.isZero, List(prodW) { zero }, List(sb) { zero } + uc.sig)

        // Compare magnitudes (prod vs c) to pick big and small.
        val expProdLtC = bv.signedLess(prodExp, uc.exp)
        val expEq = bv.equal(prodExp, uc.exp)
        val sigProdLtC = bv.unsignedLess(prodSig, cSig)
        val swap = gates.or(
            prodZero,
            gates.and(gates.not(uc.isZero), gates.or(expProdLtC, gates.and(expEq, sigProdLtC))),
        )
        val bigSign = gates.ite(swap, uc.sign, prodSign)
        val bigExp = bv.ite(swap, uc.exp, prodExp)
        val bigSig = bv.ite(swap, cSig, prodSig)
        val smallSign = gates.ite(swap, prodSign, uc.sign)
        val smallExp = bv.ite(swap, prodExp, uc.exp)
        val smallSig = bv.ite(swap, prodSig, cSig)
        val smallZero = gates.ite(swap, prodZero, uc.isZero)

        // Align on width (prodW + 4) = 2*sb + 4: [leading0, prodW bits, G, R, S].
        val alignW = prodW + 4
        val bigAligned = listOf(zero, zero, zero) + bigSig + listOf(zero)
        val smallPre = bv.ite(
            smallZero,
            List(alignW) { zero },
            listOf(zero, zero, zero) + smallSig + listOf(zero),
        )
        val expDiff = bv.subtract(bigExp, smallExp)
        val smallAligned = shiftRightSticky(smallPre, expDiff)

        val effectiveSub = gates.xor(bigSign, smallSign)
        val sumSig = bv.ite(
            effectiveSub,
            bv.subtract(bigAligned, smallAligned),
            bv.add(bigAligned, smallAligned),
        )
        val cancelledZero = norAll(sumSig)
        val (normSig, clz) = normalizeLeft(sumSig, expW)
        val newExp = bv.subtract(bv.add(bigExp, intConst(1, expW)), clz)
        val sigGRS = compressToGRS(normSig, sb)
        val packed = roundAndPack(eb, sb, rm, bigSign, newExp, sigGRS)

        val cancelledZeroVal = List(eb + sb - 1) { zero } + listOf(isRTN(rm))
        val finiteRes = bv.ite(
            bothZero,
            List(eb + sb - 1) { zero } + listOf(bothZeroSign),
            bv.ite(cancelledZero, cancelledZeroVal, packed),
        )
        val infVal = List(sb - 1) { zero } + List(eb) { one } + listOf(resInfSign)
        return bv.ite(resNaN, canonicalNan(eb, sb), bv.ite(resInf, infVal, finiteRes))
    }

    fun sqrt(eb: Int, sb: Int, rm: List<T>, x: List<T>): List<T> {
        val expW = unpackedExpWidth(eb, sb)
        val ux = unpack(eb, sb, x, expW)

        val negNonZero = gates.and(ux.sign, gates.not(ux.isZero))
        val resNaN = gates.or(ux.isNaN, negNonZero)
        val resInf = gates.and(gates.not(resNaN), ux.isInf)
        val resZero = gates.and(gates.not(resNaN), ux.isZero)

        // If exponent is odd, shift sig left by 1 and decrement exponent by 1.
        val expOdd = ux.exp[0]
        val evenExp = bv.ite(expOdd, bv.subtract(ux.exp, intConst(1, expW)), ux.exp)
        // Arithmetic right shift by 1 divides evenExp by 2 exactly.
        val halfExp = evenExp.subList(1, expW) + listOf(evenExp[expW - 1])

        // Radicand = sig' << (sb + 3), width 2 * (sb + 2) = 2 * sb + 4 (even!).
        // When expOdd = 0: sig is in [2^(sb-1), 2^sb) -> sig << (sb+3) in [2^(2*sb+2), 2^(2*sb+3)).
        // When expOdd = 1: (sig << 1) << (sb+3) = sig << (sb+4) in [2^(2*sb+3), 2^(2*sb+4)).
        val radicand = bv.ite(
            expOdd,
            List(sb + 4) { zero } + ux.sig,
            List(sb + 3) { zero } + ux.sig + listOf(zero),
        )
        val (q, remNonZero) = unsignedSqrtRem(radicand)
        // q has width sb + 2 with MSB = 1!
        val sigGRS = listOf(remNonZero) + q
        val packed = roundAndPack(eb, sb, rm, zero, halfExp, sigGRS)

        val zeroVal = List(eb + sb - 1) { zero } + listOf(ux.sign)
        val infVal = infConst(eb, sb, negative = false)
        return bv.ite(
            resNaN,
            canonicalNan(eb, sb),
            bv.ite(resInf, infVal, bv.ite(resZero, zeroVal, packed)),
        )
    }

    fun roundToIntegral(eb: Int, sb: Int, rm: List<T>, x: List<T>): List<T> {
        val expW = unpackedExpWidth(eb, sb)
        val ux = unpack(eb, sb, x, expW)
        val unchanged = gates.or(ux.isNaN, gates.or(ux.isInf, ux.isZero))

        val sbMinus1 = intConst(sb - 1, expW)
        val alreadyInt = gates.not(bv.signedLess(ux.exp, sbMinus1))
        val ltNegOne = bv.signedLess(ux.exp, intConst(-1, expW))
        val isNegOne = bv.equal(ux.exp, intConst(-1, expW))

        // Case 0 < |x| < 0.5 (exp < -1): rounds to ±0 or ±1 depending on rm and sign.
        val ltHalfRoundUp = gates.or(
            gates.and(isRTP(rm), gates.not(ux.sign)),
            gates.and(isRTN(rm), ux.sign),
        )
        val zeroSameSign = List(eb + sb - 1) { zero } + listOf(ux.sign)
        val oneSameSign = oneConst(eb, sb, negative = false).subList(0, eb + sb - 1) + listOf(ux.sign)
        val ltHalfRes = bv.ite(ltHalfRoundUp, oneSameSign, zeroSameSign)

        // Case 0.5 <= |x| < 1.0 (exp == -1): exact 0.5 iff trailing (sb - 1) bits of ux.sig are 0.
        val eqHalfTrailingNonZero = orAll(ux.sig.subList(0, sb - 1))
        val eqHalfRoundUp = roundingIncrement(
            rm = rm,
            sign = ux.sign,
            lsb = zero, // integer part is 0 (even)
            guard = one, // bit 2^-1 is 1
            roundOrSticky = eqHalfTrailingNonZero,
        )
        val eqHalfRes = bv.ite(eqHalfRoundUp, oneSameSign, zeroSameSign)

        // Case 0 <= exp < sb - 1: shift ux.sig right by fracBits = (sb - 1) - exp, keeping G and S!
        val fracBits = bv.subtract(sbMinus1, ux.exp)
        // Put ux.sig into width (sb + 2): [ux.sig, G=0, S=0] -> shift right with sticky by fracBits.
        val shifted = shiftRightSticky(listOf(zero, zero) + ux.sig, fracBits)
        val intPart = shifted.subList(2, sb + 2) // width sb
        val guard = shifted[1]
        val sticky = shifted[0]
        val inc = roundingIncrement(rm, ux.sign, intPart[0], guard, sticky)
        val roundedInt = bv.add(
            bv.extend(intPart, 1, signed = false),
            bv.ite(inc, intConst(1, sb + 1), intConst(0, sb + 1)),
        )
        // Re-normalize roundedInt (width sb + 1) and pass through roundAndPack (handles tiny custom eb!).
        val (normInt, clz) = normalizeLeft(roundedInt, expW)
        // Value of roundedInt is roundedInt * 2^0; MSB of roundedInt has weight 2^sb.
        // After normalizeLeft, MSB is at bit sb, so exponent = sb - clz.
        val intExp = bv.subtract(intConst(sb, expW), clz)
        val intSigGRS = compressToGRS(normInt, sb)
        val midRes = roundAndPack(eb, sb, rm, ux.sign, intExp, intSigGRS)

        val finiteNonZero = bv.ite(
            alreadyInt,
            x,
            bv.ite(ltNegOne, ltHalfRes, bv.ite(isNegOne, eqHalfRes, midRes)),
        )
        return bv.ite(unchanged, canonicalizeNaN(eb, sb, x), finiteNonZero)
    }

    fun rem(eb: Int, sb: Int, a: List<T>, b: List<T>): List<T> {
        val expW = unpackedExpWidth(eb, sb)
        val ua = unpack(eb, sb, a, expW)
        val ub = unpack(eb, sb, b, expW)

        val resNaN = gates.or(
            gates.or(ua.isNaN, ub.isNaN),
            gates.or(ua.isInf, ub.isZero),
        )
        val returnA = gates.and(gates.not(resNaN), gates.or(ub.isInf, ua.isZero))

        // Unpacked: |a| = ma * 2^(ea - (sb - 1)), |b| = mb * 2^(eb_val - (sb - 1)).
        // Let k = ua.exp - ub.exp.
        val k = bv.subtract(ua.exp, ub.exp)
        val kLtNegOne = bv.signedLess(k, intConst(-1, expW))
        val kEqNegOne = bv.equal(k, intConst(-1, expW))

        // Case k == -1: |a| / |b| = ma / (2 * mb) in (0.25, 1).
        // If ma <= mb -> rem = a. If ma > mb -> rem = (-1)^(1-sa) * (2*mb - ma) * 2^(ea - (sb-1)).
        val maGtMb = bv.unsignedLess(ub.sig, ua.sig)
        val twoMbMinusMa = bv.subtract(
            listOf(zero) + ub.sig,
            bv.extend(ua.sig, 1, signed = false),
        )
        val negOneMag = twoMbMinusMa.subList(0, sb) // 0 < 2*mb - ma < mb < 2^sb
        val (negOneNorm, negOneClz) = normalizeLeft(negOneMag, expW)
        val negOneExp = bv.subtract(ua.exp, negOneClz)
        val negOnePacked = roundAndPack(
            eb,
            sb,
            roundingModeConst(RoundingModeValue.RNE),
            gates.not(ua.sign),
            negOneExp,
            listOf(zero, zero, zero) + negOneNorm,
        )
        val kEqNegOneRes = bv.ite(maGtMb, negOnePacked, a)

        // Case k >= 0: compute rem2 = (ma * 2^k) mod (2 * mb) in O(expW) modular squarings!
        val modW = sb + 1
        val safeMb = bv.ite(ub.isZero, intConst(1, sb), ub.sig)
        val mod = listOf(zero) + safeMb // 2 * mb, width sb + 1
        val maExt = bv.extend(ua.sig, 1, signed = false) // width sb + 1 (< 2 * mb since ma < 2^sb and 2*mb >= 2^sb)
        val pow2 = pow2Mod(k, mod, modW)
        val rem2 = mulMod(maExt, pow2, mod, modW)

        val mbExt = bv.extend(safeMb, 1, signed = false)
        val qOdd = gates.not(bv.unsignedLess(rem2, mbExt))
        val rExt = bv.ite(qOdd, bv.subtract(rem2, mbExt), rem2) // 0 <= r < mb
        val r = rExt.subList(0, sb)
        val twoR = listOf(zero) + r // width sb + 1
        val twoRGtMb = bv.unsignedLess(mbExt, twoR)
        val twoREqMb = bv.equal(twoR, mbExt)
        val roundUp = gates.or(twoRGtMb, gates.and(twoREqMb, qOdd))
        val rIsZero = norAll(r)
        val mag = bv.ite(roundUp, bv.subtract(safeMb, r), r)
        val resSign = gates.ite(rIsZero, ua.sign, gates.xor(ua.sign, roundUp))
        val (normMag, clz) = normalizeLeft(mag, expW)
        val resExp = bv.subtract(ub.exp, clz)
        val nonZeroRem = roundAndPack(
            eb,
            sb,
            roundingModeConst(RoundingModeValue.RNE),
            resSign,
            resExp,
            listOf(zero, zero, zero) + normMag,
        )
        val kNonNegRes = bv.ite(rIsZero, List(eb + sb - 1) { zero } + listOf(ua.sign), nonZeroRem)

        val finiteRes = bv.ite(kLtNegOne, a, bv.ite(kEqNegOne, kEqNegOneRes, kNonNegRes))
        return bv.ite(resNaN, canonicalNan(eb, sb), bv.ite(returnA, a, finiteRes))
    }

    fun fpToFp(srcEb: Int, srcSb: Int, dstEb: Int, dstSb: Int, rm: List<T>, x: List<T>): List<T> {
        if (srcEb == dstEb && srcSb == dstSb) return canonicalizeNaN(dstEb, dstSb, x)
        val expW = maxOf(unpackedExpWidth(srcEb, srcSb), unpackedExpWidth(dstEb, dstSb))
        val ux = unpack(srcEb, srcSb, x, expW)
        val sigGRS = compressToGRS(ux.sig, dstSb)
        val packed = roundAndPack(dstEb, dstSb, rm, ux.sign, ux.exp, sigGRS)
        val zeroVal = List(dstEb + dstSb - 1) { zero } + listOf(ux.sign)
        val infVal = List(dstSb - 1) { zero } + List(dstEb) { one } + listOf(ux.sign)
        return bv.ite(
            ux.isNaN,
            canonicalNan(dstEb, dstSb),
            bv.ite(ux.isInf, infVal, bv.ite(ux.isZero, zeroVal, packed)),
        )
    }

    fun bvToFp(dstEb: Int, dstSb: Int, rm: List<T>, word: List<T>, signed: Boolean): List<T> {
        val m = word.size
        val expW = maxOf(unpackedExpWidth(dstEb, dstSb), ceilLog2(m + 4) + 3)
        val isZero = norAll(word)
        val sign = if (signed) word[m - 1] else zero
        val mag = if (signed) bv.ite(sign, bv.negate(word), word) else word
        val (normMag, clz) = normalizeLeft(mag, expW)
        // Unsigned value of mag is in [1, 2^m - 1] (or 2^(m-1) for INT_MIN); MSB has weight 2^(m - 1).
        val exp = bv.subtract(intConst(m - 1, expW), clz)
        val sigGRS = compressToGRS(normMag, dstSb)
        val packed = roundAndPack(dstEb, dstSb, rm, sign, exp, sigGRS)
        return bv.ite(isZero, zeroConst(dstEb, dstSb, negative = false), packed)
    }

    /**
     * Convert `FloatingPoint(srcEb, srcSb)` to `BitVec(dstWidth)` (signed or unsigned).
     * Returns `(bits, inRange)` where `inRange` is true iff `x` is finite and `roundInt(rm, x)` fits.
     */
    fun fpToBv(
        srcEb: Int,
        srcSb: Int,
        dstWidth: Int,
        rm: List<T>,
        x: List<T>,
        signed: Boolean,
    ): Pair<List<T>, T> {
        val expW = maxOf(unpackedExpWidth(srcEb, srcSb), ceilLog2(dstWidth + 4) + 3)
        val ux = unpack(srcEb, srcSb, x, expW)
        val isFinite = gates.and(gates.not(ux.isNaN), gates.not(ux.isInf))

        // Work with an integer-part window of width targetW = dstWidth + 1 (unsigned magnitude up to 2^(dstWidth+1)-1)
        // plus 2 fractional bits (G, S).
        val targetW = dstWidth + 1
        val workW = maxOf(targetW, srcSb) + 2
        // Place ux.sig (width srcSb) with its MSB at bit (workW - 1) = workW - 1.
        // Its bit (workW - 1) has mathematical weight 2^exp.
        // We want bit 2 (the integer unit bit, right above G=1 and S=0) to have weight 2^0,
        // so we need to right-shift by rightShift = (workW - 3) - exp!
        val basePos = workW - 3
        val expTooLarge = gates.and(
            gates.not(ux.isZero),
            bv.signedLess(intConst(targetW - 1, expW), ux.exp),
        )
        val rightShift = bv.subtract(intConst(basePos, expW), ux.exp)
        val placed = List(workW - srcSb) { zero } + ux.sig
        val shifted = bv.ite(
            ux.isZero,
            List(workW) { zero },
            shiftRightSticky(placed, rightShift),
        )
        // If exp < -(workW - 2), rightShift > workW - 1 -> shiftRightSticky puts all nonzero bits into sticky bit 0!
        val intMagRaw = shifted.subList(2, 2 + targetW) // width targetW = dstWidth + 1
        val guard = shifted[1]
        val sticky = shifted[0]
        val inc = roundingIncrement(rm, ux.sign, intMagRaw[0], guard, sticky)
        val magExt = bv.add(
            bv.extend(intMagRaw, 1, signed = false),
            bv.ite(inc, intConst(1, targetW + 1), intConst(0, targetW + 1)),
        )
        val magZero = norAll(magExt)
        val magOverflowTarget = magExt[targetW]

        if (!signed) {
            // Unsigned fits iff: finite, !expTooLarge, !magOverflowTarget, magExt[dstWidth] == 0,
            // and (!ux.sign || magZero).
            val fitsMagnitude = gates.and(gates.not(magOverflowTarget), gates.not(magExt[dstWidth]))
            val signOk = gates.or(gates.not(ux.sign), magZero)
            val inRange = gates.and(
                gates.and(isFinite, gates.not(expTooLarge)),
                gates.and(fitsMagnitude, signOk),
            )
            return magExt.subList(0, dstWidth) to inRange
        } else {
            // Signed fits in [-2^(dstWidth-1), 2^(dstWidth-1) - 1]:
            // Positive (or zero): mag <= 2^(dstWidth-1) - 1 -> magExt[dstWidth-1..targetW] all 0!
            // Negative: mag <= 2^(dstWidth-1) -> (mag < 2^(dstWidth-1)) || (mag == 2^(dstWidth-1)).
            val maxPos = bigIntToBits((BIG_ONE shl (dstWidth - 1)) - BIG_ONE, targetW + 1)
            val maxNeg = bigIntToBits(BIG_ONE shl (dstWidth - 1), targetW + 1)
            val fitsPos = gates.not(bv.unsignedLess(maxPos, magExt))
            val fitsNeg = gates.not(bv.unsignedLess(maxNeg, magExt))
            val fitsSign = gates.ite(ux.sign, fitsNeg, fitsPos)
            val inRange = gates.and(
                gates.and(isFinite, gates.not(expTooLarge)),
                gates.and(gates.not(magOverflowTarget), fitsSign),
            )
            val lowBits = magExt.subList(0, dstWidth)
            val signedWord = bv.ite(ux.sign, bv.negate(lowBits), lowBits)
            return signedWord to inRange
        }
    }

    /**
     * Immediate predecessor finite FP value strictly below finite [x] (assuming `x` is finite and not `-maxNormal`).
     * Treats `+0` and `-0` identically (predecessor of zero is `-minSubnormal`).
     */
    fun predFinite(eb: Int, sb: Int, x: List<T>): List<T> {
        val c = classify(eb, sb, x)
        val mag = x.subList(0, eb + sb - 1)
        val oneMag = intConst(1, eb + sb - 1)
        val negMinSub = oneMag + listOf(one)
        val decMag = bv.subtract(mag, oneMag) + listOf(zero)
        val incMag = bv.add(mag, oneMag) + listOf(one)
        return bv.ite(c.isZero, negMinSub, bv.ite(c.sign, incMag, decMag))
    }

    /**
     * Immediate successor finite FP value strictly above finite [x] (assuming `x` is finite and not `+maxNormal`).
     * Treats `+0` and `-0` identically (successor of zero is `+minSubnormal`).
     */
    fun succFinite(eb: Int, sb: Int, x: List<T>): List<T> {
        val c = classify(eb, sb, x)
        val mag = x.subList(0, eb + sb - 1)
        val oneMag = intConst(1, eb + sb - 1)
        val posMinSub = oneMag + listOf(zero)
        val incMag = bv.add(mag, oneMag) + listOf(zero)
        val decMag = bv.subtract(mag, oneMag) + listOf(one)
        return bv.ite(c.isZero, posMinSub, bv.ite(c.sign, decMag, incMag))
    }

    private fun unpack(eb: Int, sb: Int, bits: List<T>, expW: Int): Unpacked<T> {
        val c = classify(eb, sb, bits)
        val bias = (BIG_ONE shl (eb - 1)) - BIG_ONE
        val minNormalExp = BIG_ONE - bias
        val expExt = bv.extend(c.exp, expW - eb, signed = false)
        val normalExp = bv.subtract(expExt, bigIntToBits(bias, expW))

        // Normalize subnormal significand (width sb - 1, leading 0) using normalizeLeft.
        val (subNormShort, subClz) = normalizeLeft(c.sig, expW)
        // subNormShort has width sb - 1 with MSB at bit (sb - 2); shift left by 1 into width sb -> total subClz + 1.
        val subNormSig = listOf(zero) + subNormShort
        val subExp = bv.subtract(
            bigIntToBits(minNormalExp - BIG_ONE, expW),
            subClz,
        )

        val normSig = bv.ite(c.isSubnormal, subNormSig, c.sig + listOf(one))
        val normExp = bv.ite(c.isSubnormal, subExp, normalExp)
        return Unpacked(
            sign = c.sign,
            exp = normExp,
            sig = normSig,
            isNaN = c.isNaN,
            isInf = c.isInf,
            isZero = c.isZero,
        )
    }

    /**
     * Round and pack a normalized finite nonzero value.
     * [sigGRS] has width `sb + 3` with leading `1` at bit `sb + 2`, stored sig at `[sb + 1 downTo 3]`,
     * Guard at bit `2`, Round at bit `1`, Sticky at bit `0`.
     */
    private fun roundAndPack(
        eb: Int,
        sb: Int,
        rm: List<T>,
        sign: T,
        unbiasedExp: List<T>,
        sigGRS: List<T>,
    ): List<T> {
        val expW = unbiasedExp.size
        require(sigGRS.size == sb + 3)
        val bias = (BIG_ONE shl (eb - 1)) - BIG_ONE
        val minNormalExp = bigIntToBits(BIG_ONE - bias, expW)
        val maxNormalExp = bigIntToBits(bias, expW)

        val isSubRange = bv.signedLess(unbiasedExp, minNormalExp)
        val subShift = bv.subtract(minNormalExp, unbiasedExp)
        val shiftedSig = shiftRightSticky(sigGRS, subShift)
        val workSig = bv.ite(isSubRange, shiftedSig, sigGRS)
        val workExp = bv.ite(isSubRange, minNormalExp, unbiasedExp)

        val mainSig = workSig.subList(3, sb + 3) // width sb
        val guard = workSig[2]
        val round = workSig[1]
        val sticky = workSig[0]
        val lsb = mainSig[0]
        val inc = roundingIncrement(rm, sign, lsb, guard, gates.or(round, sticky))

        // Add rounding increment into width (sb + 1) to catch carry-out.
        val rounded = bv.add(
            bv.extend(mainSig, 1, signed = false),
            bv.ite(inc, intConst(1, sb + 1), intConst(0, sb + 1)),
        )
        val carryOut = rounded[sb]
        val finalSig = bv.ite(carryOut, rounded.subList(1, sb + 1), rounded.subList(0, sb))
        val finalExp = bv.ite(carryOut, bv.add(workExp, intConst(1, expW)), workExp)

        val overflow = bv.signedLess(maxNormalExp, finalExp)
        val overflowToInf = gates.or(
            gates.or(isRNE(rm), isRNA(rm)),
            gates.or(
                gates.and(isRTP(rm), gates.not(sign)),
                gates.and(isRTN(rm), sign),
            ),
        )
        val infVal = List(sb - 1) { zero } + List(eb) { one } + listOf(sign)
        val maxNormalVal = maxNormalConst(eb, sb, negative = false).subList(0, eb + sb - 1) + listOf(sign)
        val overflowVal = bv.ite(overflowToInf, infVal, maxNormalVal)

        val isZeroResult = norAll(finalSig)
        val isNormalResult = finalSig[sb - 1]
        val biasedExpFull = bv.add(finalExp, bigIntToBits(bias, expW))
        val biasedExp = bv.ite(isNormalResult, biasedExpFull.subList(0, eb), List(eb) { zero })
        val storedSig = finalSig.subList(0, sb - 1)
        val normalOrSub = storedSig + biasedExp + listOf(sign)
        val zeroVal = List(eb + sb - 1) { zero } + listOf(sign)
        return bv.ite(overflow, overflowVal, bv.ite(isZeroResult, zeroVal, normalOrSub))
    }

    private fun roundingIncrement(
        rm: List<T>,
        sign: T,
        lsb: T,
        guard: T,
        roundOrSticky: T,
    ): T {
        val anyLow = gates.or(guard, roundOrSticky)
        val rneInc = gates.and(guard, gates.or(roundOrSticky, lsb))
        val rnaInc = guard
        val rtpInc = gates.and(gates.not(sign), anyLow)
        val rtnInc = gates.and(sign, anyLow)
        return gates.or(
            gates.or(gates.and(isRNE(rm), rneInc), gates.and(isRNA(rm), rnaInc)),
            gates.or(gates.and(isRTP(rm), rtpInc), gates.and(isRTN(rm), rtnInc)),
        )
    }

    /**
     * Compress a normalized unsigned word [normBits] (MSB = 1 at `normBits.lastIndex`)
     * into `dstSb + 3` bits `[implicit1, dstSb-1 sig bits, G, R, S]`.
     */
    private fun compressToGRS(normBits: List<T>, dstSb: Int): List<T> {
        val target = dstSb + 3
        val w = normBits.size
        return when {
            w == target -> normBits
            w < target -> List(target - w) { zero } + normBits
            else -> {
                val dropCount = w - target + 1
                val sticky = orAll(normBits.subList(0, dropCount))
                listOf(sticky) + normBits.subList(dropCount, w)
            }
        }
    }

    private fun normalizeLeft(bits: List<T>, expW: Int): Pair<List<T>, List<T>> {
        val w = bits.size
        if (w <= 1) return bits to intConst(0, expW)
        var cur = bits
        val countBits = MutableList(expW) { zero }
        var bitIdx = 0
        var step = 1
        while ((step shl 1) < w) {
            step = step shl 1
            bitIdx++
        }
        while (step >= 1) {
            val topZero = norAll(cur.subList(w - step, w))
            val shifted = List(step) { zero } + cur.subList(0, w - step)
            cur = bv.ite(topZero, shifted, cur)
            if (bitIdx < expW) countBits[bitIdx] = topZero
            step = step shr 1
            bitIdx--
        }
        return cur to countBits
    }

    private fun shiftRightSticky(bits: List<T>, amount: List<T>): List<T> {
        val w = bits.size
        var cur = bits
        var shift = 1
        var idx = 0
        while (idx < amount.size && shift < w) {
            val bit = amount[idx]
            val dropped = orAll(cur.subList(0, shift))
            val shifted = List(w) { i ->
                when {
                    i == 0 -> gates.or(cur[shift], dropped)
                    i + shift < w -> cur[i + shift]
                    else -> zero
                }
            }
            cur = bv.ite(bit, shifted, cur)
            shift = shift shl 1
            idx++
        }
        val highOverflow = if (idx < amount.size) orAll(amount.subList(idx, amount.size)) else zero
        val fullSticky = listOf(orAll(cur)) + List(w - 1) { zero }
        return bv.ite(highOverflow, fullSticky, cur)
    }

    private fun unsignedSqrtRem(radicand: List<T>): Pair<List<T>, T> {
        require(radicand.size % 2 == 0)
        val n = radicand.size / 2
        val remW = n + 2
        var rem = List(remW) { zero }
        val q = MutableList(n) { zero }
        for (i in n - 1 downTo 0) {
            rem = listOf(radicand[2 * i], radicand[2 * i + 1]) + rem.subList(0, remW - 2)
            // trial = (q_so_far << 2) | 1
            val builtCount = n - 1 - i
            val builtBits = if (builtCount > 0) q.subList(i + 1, n) else emptyList()
            val trial = listOf(one, zero) + builtBits + List(remW - 2 - builtCount) { zero }
            val ge = gates.not(bv.unsignedLess(rem, trial))
            rem = bv.ite(ge, bv.subtract(rem, trial), rem)
            q[i] = ge
        }
        return q to orAll(rem)
    }

    private fun pow2Mod(expBits: List<T>, mod: List<T>, modW: Int): List<T> {
        var acc = intConst(1, modW)
        var base = intConst(2, modW)
        // Only non-negative k is passed here; MSB of signed expBits is 0.
        for (i in 0 until expBits.size - 1) {
            val nextAcc = mulMod(acc, base, mod, modW)
            acc = bv.ite(expBits[i], nextAcc, acc)
            if (i + 1 < expBits.size - 1) {
                base = mulMod(base, base, mod, modW)
            }
        }
        return acc
    }

    private fun mulMod(a: List<T>, b: List<T>, mod: List<T>, modW: Int): List<T> {
        val wide = 2 * modW
        val prod = bv.multiply(bv.extend(a, modW, signed = false), bv.extend(b, modW, signed = false))
        val modWide = bv.extend(mod, modW, signed = false)
        val rem = bv.unsignedDivRem(prod, modWide).second
        return rem.subList(0, modW)
    }

    private fun isRNE(rm: List<T>): T = gates.and(gates.not(rm[2]), gates.and(gates.not(rm[1]), gates.not(rm[0])))
    private fun isRNA(rm: List<T>): T = gates.and(gates.not(rm[2]), gates.and(gates.not(rm[1]), rm[0]))
    private fun isRTP(rm: List<T>): T = gates.and(gates.not(rm[2]), gates.and(rm[1], gates.not(rm[0])))
    private fun isRTN(rm: List<T>): T = gates.and(gates.not(rm[2]), gates.and(rm[1], rm[0]))

    private fun orAll(bits: List<T>): T = bits.fold(zero, gates::or)
    private fun andAll(bits: List<T>): T = bits.fold(one, gates::and)
    private fun norAll(bits: List<T>): T = gates.not(orAll(bits))

    private fun intConst(value: Int, width: Int): List<T> = bigIntToBits(bigIntOf(value), width)

    private fun bigIntToBits(value: BigInt, width: Int): List<T> {
        val modulus = BIG_ONE shl width
        var v = value % modulus
        if (v < BIG_ZERO) v += modulus
        return List(width) {
            val bit = if ((v % BIG_TWO) != BIG_ZERO) one else zero
            v /= BIG_TWO
            bit
        }
    }

    private fun unpackedExpWidth(eb: Int, sb: Int): Int =
        maxOf(eb + 3, ceilLog2(sb + 4) + 4)

    private fun ceilLog2(n: Int): Int {
        var bits = 0
        var v = 1
        while (v < n) {
            v = v shl 1
            bits++
        }
        return bits
    }
}
