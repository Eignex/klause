package com.eignex.klause.lowering

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal enum class RoundingModeValue(
    val shortName: String,
    val longName: String,
    val code: Int,
) {
    RNE("RNE", "roundNearestTiesToEven", 0),
    RNA("RNA", "roundNearestTiesToAway", 1),
    RTP("RTP", "roundTowardPositive", 2),
    RTN("RTN", "roundTowardNegative", 3),
    RTZ("RTZ", "roundTowardZero", 4),
    ;

    fun toLsbBits(): List<Boolean> = listOf(
        (code and 1) != 0,
        (code and 2) != 0,
        (code and 4) != 0,
    )

    companion object {
        fun fromName(name: String): RoundingModeValue? = when (name) {
            "RNE", "roundNearestTiesToEven" -> RNE
            "RNA", "roundNearestTiesToAway" -> RNA
            "RTP", "roundTowardPositive" -> RTP
            "RTN", "roundTowardNegative" -> RTN
            "RTZ", "roundTowardZero" -> RTZ
            else -> null
        }

        fun fromCode(code: Int): RoundingModeValue = when (code) {
            0 -> RNE
            1 -> RNA
            2 -> RTP
            3 -> RTN
            4 -> RTZ
            else -> error("invalid rounding mode code $code")
        }

        fun fromLsbBits(bits: List<Boolean>): RoundingModeValue {
            require(bits.size == 3)
            val code = (if (bits[0]) 1 else 0) or (if (bits[1]) 2 else 0) or (if (bits[2]) 4 else 0)
            return fromCode(code)
        }
    }
}

internal data class FloatingPointFormat(
    val eb: Int,
    val sb: Int,
) {
    init {
        require(eb > 1 && sb > 1) { "FloatingPoint requires eb > 1 and sb > 1, got ($eb, $sb)" }
    }

    val storedSigBits: Int get() = sb - 1
    val totalBits: Int get() = eb + sb
    val bias: BigInt get() = (BIG_ONE shl (eb - 1)) - BIG_ONE
    val maxExpBits: BigInt get() = (BIG_ONE shl eb) - BIG_ONE
    val maxFiniteExpBits: BigInt get() = maxExpBits - BIG_ONE
    val maxNormalUnbiasedExp: BigInt get() = bias
    val minNormalUnbiasedExp: BigInt get() = BIG_ONE - bias
    val minSubnormalScaleExp: BigInt get() = minNormalUnbiasedExp - bigIntOf(sb - 1)
    val maxStoredSig: BigInt get() = (BIG_ONE shl (sb - 1)) - BIG_ONE
    val canonicalNanSig: BigInt get() = BIG_ONE shl (sb - 2)
}

internal data class FloatingPointBits(
    val format: FloatingPointFormat,
    val sign: Boolean,
    val expBits: BigInt,
    val sigBits: BigInt,
) {
    val isExpAllZero: Boolean get() = expBits == BIG_ZERO
    val isExpAllOne: Boolean get() = expBits == format.maxExpBits
    val isSigZero: Boolean get() = sigBits == BIG_ZERO
    val isZero: Boolean get() = isExpAllZero && isSigZero
    val isSubnormal: Boolean get() = isExpAllZero && !isSigZero
    val isNormal: Boolean get() = !isExpAllZero && !isExpAllOne
    val isInfinite: Boolean get() = isExpAllOne && isSigZero
    val isNaN: Boolean get() = isExpAllOne && !isSigZero
    val isFinite: Boolean get() = !isExpAllOne
    val isNegative: Boolean get() = !isNaN && sign
    val isPositive: Boolean get() = !isNaN && !sign

    fun canonicalize(): FloatingPointBits = if (isNaN) FloatingPointMath.nan(format) else this

    fun toLsbBooleanList(): List<Boolean> {
        val result = ArrayList<Boolean>(format.totalBits)
        var s = sigBits
        repeat(format.storedSigBits) {
            result.add((s % BIG_TWO) != BIG_ZERO)
            s /= BIG_TWO
        }
        var e = expBits
        repeat(format.eb) {
            result.add((e % BIG_TWO) != BIG_ZERO)
            e /= BIG_TWO
        }
        result.add(sign)
        return result
    }

    fun toMsbBitStrings(): Triple<String, String, String> {
        val signStr = if (sign) "1" else "0"
        val expStr = bigIntToMsbBits(expBits, format.eb)
        val sigStr = bigIntToMsbBits(sigBits, format.storedSigBits)
        return Triple(signStr, expStr, sigStr)
    }

    fun toExactRational(): BigFraction? {
        if (!isFinite) return null
        if (isZero) return BigFraction.ZERO
        val fullSig = if (isSubnormal) sigBits else (BIG_ONE shl (format.sb - 1)) + sigBits
        val scaleExp = if (isSubnormal) {
            format.minSubnormalScaleExp
        } else {
            (expBits - format.bias) - bigIntOf(format.sb - 1)
        }
        val maxShift = bigIntOf(Int.MAX_VALUE)
        if (scaleExp > maxShift || scaleExp < -maxShift) return null
        val signedSig = if (sign) -fullSig else fullSig
        val shift = scaleExp.toLongExact().toInt()
        return if (shift >= 0) {
            BigFraction.of(signedSig shl shift, BIG_ONE)
        } else {
            BigFraction.of(signedSig, BIG_ONE shl (-shift))
        }
    }

    companion object {
        fun fromLsbBooleanList(format: FloatingPointFormat, bits: List<Boolean>): FloatingPointBits {
            require(bits.size == format.totalBits) {
                "expected ${format.totalBits} bits for FP(${format.eb}, ${format.sb}), got ${bits.size}"
            }
            var sig = BIG_ZERO
            for (i in format.storedSigBits - 1 downTo 0) {
                sig = (sig shl 1) + if (bits[i]) BIG_ONE else BIG_ZERO
            }
            var exp = BIG_ZERO
            for (i in format.eb - 1 downTo 0) {
                exp = (exp shl 1) + if (bits[format.storedSigBits + i]) BIG_ONE else BIG_ZERO
            }
            val sign = bits[format.totalBits - 1]
            return FloatingPointBits(format, sign, exp, sig).canonicalize()
        }

        fun fromMsbStrings(sign: Boolean, expBits: String, sigBits: String): FloatingPointBits {
            val format = FloatingPointFormat(expBits.length, sigBits.length + 1)
            return FloatingPointBits(format, sign, parseMsbBits(expBits), parseMsbBits(sigBits)).canonicalize()
        }
    }
}

internal object FloatingPointMath {
    fun nan(format: FloatingPointFormat): FloatingPointBits =
        FloatingPointBits(format, false, format.maxExpBits, format.canonicalNanSig)

    fun zero(format: FloatingPointFormat, negative: Boolean): FloatingPointBits =
        FloatingPointBits(format, negative, BIG_ZERO, BIG_ZERO)

    fun inf(format: FloatingPointFormat, negative: Boolean): FloatingPointBits =
        FloatingPointBits(format, negative, format.maxExpBits, BIG_ZERO)

    fun maxNormal(format: FloatingPointFormat, negative: Boolean): FloatingPointBits =
        FloatingPointBits(format, negative, format.maxFiniteExpBits, format.maxStoredSig)

    fun abs(x: FloatingPointBits): FloatingPointBits =
        if (x.isNaN) nan(x.format) else x.copy(sign = false)

    fun neg(x: FloatingPointBits): FloatingPointBits =
        if (x.isNaN) nan(x.format) else x.copy(sign = !x.sign)

    fun fpEq(a: FloatingPointBits, b: FloatingPointBits): Boolean {
        if (a.isNaN || b.isNaN) return false
        if (a.isZero && b.isZero) return true
        return a.sign == b.sign && a.expBits == b.expBits && a.sigBits == b.sigBits
    }

    fun fpLt(a: FloatingPointBits, b: FloatingPointBits): Boolean {
        if (a.isNaN || b.isNaN) return false
        if (a.isZero && b.isZero) return false
        if (a.sign != b.sign) return a.sign
        val expCmp = a.expBits.compareTo(b.expBits)
        val magCmp = if (expCmp != 0) expCmp else a.sigBits.compareTo(b.sigBits)
        return if (a.sign) magCmp > 0 else magCmp < 0
    }

    fun fpLeq(a: FloatingPointBits, b: FloatingPointBits): Boolean = fpLt(a, b) || fpEq(a, b)

    fun fpGt(a: FloatingPointBits, b: FloatingPointBits): Boolean = fpLt(b, a)

    fun fpGeq(a: FloatingPointBits, b: FloatingPointBits): Boolean = fpLeq(b, a)

    fun fpMin(
        a: FloatingPointBits,
        b: FloatingPointBits,
        minPosNegZeroSign: Boolean = true,
        minNegPosZeroSign: Boolean = true,
    ): FloatingPointBits {
        if (a.isNaN) return b.canonicalize()
        if (b.isNaN) return a.canonicalize()
        if (a.isZero && b.isZero && a.sign != b.sign) {
            val negSign = if (!a.sign && b.sign) minPosNegZeroSign else minNegPosZeroSign
            return zero(a.format, negSign)
        }
        return if (fpLeq(a, b)) a.canonicalize() else b.canonicalize()
    }

    fun fpMax(
        a: FloatingPointBits,
        b: FloatingPointBits,
        maxPosNegZeroSign: Boolean = false,
        maxNegPosZeroSign: Boolean = false,
    ): FloatingPointBits {
        if (a.isNaN) return b.canonicalize()
        if (b.isNaN) return a.canonicalize()
        if (a.isZero && b.isZero && a.sign != b.sign) {
            val negSign = if (!a.sign && b.sign) maxPosNegZeroSign else maxNegPosZeroSign
            return zero(a.format, negSign)
        }
        return if (fpGeq(a, b)) a.canonicalize() else b.canonicalize()
    }

    fun fpAdd(rm: RoundingModeValue, a: FloatingPointBits, b: FloatingPointBits): FloatingPointBits {
        val fmt = a.format
        if (a.isNaN || b.isNaN) return nan(fmt)
        if (a.isInfinite && b.isInfinite) {
            return if (a.sign == b.sign) a else nan(fmt)
        }
        if (a.isInfinite) return a
        if (b.isInfinite) return b
        if (a.isZero && b.isZero) {
            val sign = if (a.sign == b.sign) a.sign else rm == RoundingModeValue.RTN
            return zero(fmt, sign)
        }
        if (a.isZero) return b
        if (b.isZero) return a
        val ua = unpackFiniteNonZero(a)
        val ub = unpackFiniteNonZero(b)
        return addUnpacked(fmt, rm, ua, ub)
    }

    fun fpSub(rm: RoundingModeValue, a: FloatingPointBits, b: FloatingPointBits): FloatingPointBits =
        fpAdd(rm, a, neg(b))

    fun fpMul(rm: RoundingModeValue, a: FloatingPointBits, b: FloatingPointBits): FloatingPointBits {
        val fmt = a.format
        if (a.isNaN || b.isNaN) return nan(fmt)
        val sign = a.sign != b.sign
        if ((a.isInfinite && b.isZero) || (a.isZero && b.isInfinite)) return nan(fmt)
        if (a.isInfinite || b.isInfinite) return inf(fmt, sign)
        if (a.isZero || b.isZero) return zero(fmt, sign)
        val ua = unpackFiniteNonZero(a)
        val ub = unpackFiniteNonZero(b)
        val prod = ua.sig * ub.sig
        val bitLen = prod.magnitudeBitLength()
        val prodExp = ua.exp + ub.exp + bigIntOf(bitLen - (2 * fmt.sb - 1))
        val sigGRS = compressToGRS(prod, fmt.sb)
        return roundNormalizedGRS(fmt, rm, sign, prodExp, sigGRS)
    }

    fun fpDiv(rm: RoundingModeValue, a: FloatingPointBits, b: FloatingPointBits): FloatingPointBits {
        val fmt = a.format
        if (a.isNaN || b.isNaN) return nan(fmt)
        val sign = a.sign != b.sign
        if ((a.isInfinite && b.isInfinite) || (a.isZero && b.isZero)) return nan(fmt)
        if (a.isInfinite || b.isZero) return inf(fmt, sign)
        if (a.isZero || b.isInfinite) return zero(fmt, sign)
        val ua = unpackFiniteNonZero(a)
        val ub = unpackFiniteNonZero(b)
        val aLtB = ua.sig < ub.sig
        val shift = if (aLtB) fmt.sb + 2 else fmt.sb + 1
        val divExp = ua.exp - ub.exp - if (aLtB) BIG_ONE else BIG_ZERO
        val shifted = ua.sig shl shift
        val q = shifted / ub.sig
        val r = shifted % ub.sig
        val sigGRS = (q shl 1) + if (r != BIG_ZERO) BIG_ONE else BIG_ZERO
        return roundNormalizedGRS(fmt, rm, sign, divExp, sigGRS)
    }

    fun fpFma(
        rm: RoundingModeValue,
        a: FloatingPointBits,
        b: FloatingPointBits,
        c: FloatingPointBits,
    ): FloatingPointBits {
        val fmt = a.format
        if (a.isNaN || b.isNaN || c.isNaN) return nan(fmt)
        if ((a.isInfinite && b.isZero) || (a.isZero && b.isInfinite)) return nan(fmt)
        val prodSign = a.sign != b.sign
        if (a.isInfinite || b.isInfinite) {
            return if (c.isInfinite && c.sign != prodSign) nan(fmt) else inf(fmt, prodSign)
        }
        if (c.isInfinite) return c
        val prodZero = a.isZero || b.isZero
        if (prodZero && c.isZero) {
            val sign = if (prodSign == c.sign) prodSign else rm == RoundingModeValue.RTN
            return zero(fmt, sign)
        }
        if (prodZero) return c
        val ua = unpackFiniteNonZero(a)
        val ub = unpackFiniteNonZero(b)
        val prodSig = ua.sig * ub.sig
        val prodBits = prodSig.magnitudeBitLength()
        val prodExp = ua.exp + ub.exp + bigIntOf(prodBits - (2 * fmt.sb - 1))
        if (c.isZero) {
            return roundNormalizedGRS(fmt, rm, prodSign, prodExp, compressToGRS(prodSig, fmt.sb))
        }
        val uc = unpackFiniteNonZero(c)
        val alignedProd = UnpackedFp(prodSign, prodExp, prodSig, prodBits)
        return addUnpacked(fmt, rm, alignedProd, uc)
    }

    fun fpSqrt(rm: RoundingModeValue, x: FloatingPointBits): FloatingPointBits {
        val fmt = x.format
        if (x.isNaN) return nan(fmt)
        if (x.isZero) return x
        if (x.sign) return nan(fmt)
        if (x.isInfinite) return x
        val u = unpackFiniteNonZero(x)
        var sig = u.sig
        var exp = u.exp
        val expOdd = (exp % BIG_TWO) != BIG_ZERO
        if (expOdd) {
            sig = sig shl 1
            exp -= BIG_ONE
        }
        val targetExp = exp / BIG_TWO
        val radicand = sig shl (fmt.sb + 3)
        val q = exactIntegerSqrt(radicand)
        val sticky = (q * q) != radicand
        val sigGRS = (q shl 1) + if (sticky) BIG_ONE else BIG_ZERO
        return roundNormalizedGRS(fmt, rm, negative = false, unbiasedExp = targetExp, sigGRS = sigGRS)
    }

    fun fpRem(a: FloatingPointBits, b: FloatingPointBits): FloatingPointBits {
        val fmt = a.format
        if (a.isNaN || b.isNaN || a.isInfinite || b.isZero) return nan(fmt)
        if (b.isInfinite || a.isZero) return a
        val ua = unpackFiniteNonZero(a)
        val ub = unpackFiniteNonZero(b)
        val eDiff = ua.exp - ub.exp
        if (eDiff < bigIntOf(-2)) return a
        if (eDiff < BIG_ZERO) {
            val shift = (-eDiff).toLongExact().toInt()
            val scaledB = ub.sig shl shift
            val cmpHalf = (ua.sig shl 1).compareTo(scaledB)
            // Quotient floor is 0 (even), so tie rounds to 0 -> remainder stays a.
            if (cmpHalf <= 0) return a
            val remMag = scaledB - ua.sig
            val remBits = remMag.magnitudeBitLength()
            val remExp = ub.exp + bigIntOf(remBits - fmt.sb)
            return roundNormalizedGRS(fmt, RoundingModeValue.RNE, !a.sign, remExp, compressToGRS(remMag, fmt.sb))
        }
        val twoMb = ub.sig shl 1
        val pow2 = pow2Mod(eDiff, twoMb)
        val r = (ua.sig * pow2) % twoMb
        if (r == BIG_ZERO) return zero(fmt, a.sign)
        val qOdd = r >= ub.sig
        val rMod = if (qOdd) r - ub.sig else r
        val cmpHalf = (rMod shl 1).compareTo(ub.sig)
        val roundUp = cmpHalf > 0 || (cmpHalf == 0 && qOdd)
        val remMag = if (roundUp) ub.sig - rMod else rMod
        val remSign = if (roundUp) !a.sign else a.sign
        if (remMag == BIG_ZERO) return zero(fmt, a.sign)
        val remBits = remMag.magnitudeBitLength()
        val remExp = ub.exp + bigIntOf(remBits - fmt.sb)
        return roundNormalizedGRS(fmt, RoundingModeValue.RNE, remSign, remExp, compressToGRS(remMag, fmt.sb))
    }

    fun fpRoundToIntegral(rm: RoundingModeValue, x: FloatingPointBits): FloatingPointBits {
        val fmt = x.format
        if (x.isNaN) return nan(fmt)
        if (x.isInfinite || x.isZero) return x
        val scaleExp = finiteScaleExp(x)
        if (scaleExp >= BIG_ZERO) return x
        val fullSig = finiteFullSig(x)
        val roundedInt = roundScaledToInt(rm, x.sign, fullSig, scaleExp, fmt.sb)
        if (roundedInt == BIG_ZERO) return zero(fmt, x.sign)
        val mag = absBigInt(roundedInt)
        val magBits = mag.magnitudeBitLength()
        return roundNormalizedGRS(
            fmt,
            rm,
            negative = x.sign,
            unbiasedExp = bigIntOf(magBits - 1),
            sigGRS = compressToGRS(mag, fmt.sb),
        )
    }

    fun fpToFp(target: FloatingPointFormat, rm: RoundingModeValue, x: FloatingPointBits): FloatingPointBits {
        if (x.isNaN) return nan(target)
        if (x.isInfinite) return inf(target, x.sign)
        if (x.isZero) return zero(target, x.sign)
        val u = unpackFiniteNonZero(x)
        return roundNormalizedGRS(target, rm, u.sign, u.exp, compressToGRS(u.sig, target.sb))
    }

    fun realToFp(target: FloatingPointFormat, rm: RoundingModeValue, exact: BigFraction): FloatingPointBits =
        roundRational(target, rm, exact, zeroSign = false)

    fun bvToFp(target: FloatingPointFormat, rm: RoundingModeValue, value: BigInt): FloatingPointBits =
        roundRational(target, rm, BigFraction.of(value, BIG_ONE), zeroSign = false)

    fun fpToUbv(rm: RoundingModeValue, x: FloatingPointBits, width: Int): BigInt? {
        if (!x.isFinite) return null
        if (x.isZero) return BIG_ZERO
        val scaleExp = finiteScaleExp(x)
        val fullSig = finiteFullSig(x)
        if (scaleExp >= bigIntOf(width)) return null
        val n = if (scaleExp >= BIG_ZERO) {
            val mag = fullSig shl scaleExp.toLongExact().toInt()
            if (x.sign) -mag else mag
        } else {
            roundScaledToInt(rm, x.sign, fullSig, scaleExp, x.format.sb)
        }
        if (n < BIG_ZERO || n >= (BIG_ONE shl width)) return null
        return n
    }

    fun fpToSbv(rm: RoundingModeValue, x: FloatingPointBits, width: Int): BigInt? {
        if (!x.isFinite) return null
        if (x.isZero) return BIG_ZERO
        val scaleExp = finiteScaleExp(x)
        val fullSig = finiteFullSig(x)
        if (scaleExp >= bigIntOf(width)) return null
        val n = if (scaleExp >= BIG_ZERO) {
            val mag = fullSig shl scaleExp.toLongExact().toInt()
            if (x.sign) -mag else mag
        } else {
            roundScaledToInt(rm, x.sign, fullSig, scaleExp, x.format.sb)
        }
        val minVal = -(BIG_ONE shl (width - 1))
        val maxVal = (BIG_ONE shl (width - 1)) - BIG_ONE
        if (n < minVal || n > maxVal) return null
        return if (n < BIG_ZERO) n + (BIG_ONE shl width) else n
    }

    fun roundRationalToInt(rm: RoundingModeValue, exact: BigFraction): BigInt {
        if (exact.isZero) return BIG_ZERO
        val num = exact.num
        val den = exact.den
        val q = num / den
        val r = num % den
        if (r == BIG_ZERO) return q
        val neg = num < BIG_ZERO
        val absR = absBigInt(r)
        val twiceAbsR = absR shl 1
        val cmpHalf = twiceAbsR.compareTo(den)
        return when (rm) {
            RoundingModeValue.RTZ -> q
            RoundingModeValue.RTP -> if (neg) q else q + BIG_ONE
            RoundingModeValue.RTN -> if (neg) q - BIG_ONE else q
            RoundingModeValue.RNA -> when {
                cmpHalf >= 0 -> if (neg) q - BIG_ONE else q + BIG_ONE
                else -> q
            }
            RoundingModeValue.RNE -> when {
                cmpHalf > 0 -> if (neg) q - BIG_ONE else q + BIG_ONE
                cmpHalf < 0 -> q
                else -> if ((absBigInt(q) % BIG_TWO) != BIG_ZERO) {
                    if (neg) q - BIG_ONE else q + BIG_ONE
                } else q
            }
        }
    }

    fun roundRationalToNearestEvenInt(exact: BigFraction): BigInt =
        roundRationalToInt(RoundingModeValue.RNE, exact)

    fun roundRational(
        format: FloatingPointFormat,
        rm: RoundingModeValue,
        exact: BigFraction,
        zeroSign: Boolean,
    ): FloatingPointBits {
        if (exact.isZero) return zero(format, zeroSign)
        val negative = exact.signum() < 0
        val num = absBigInt(exact.num)
        val den = exact.den
        // Find integer e such that 2^e <= num/den < 2^(e+1).
        var e = num.magnitudeBitLength() - den.magnitudeBitLength()
        // Adjust e so that 2^e <= num/den < 2^(e+1)
        val lhs = if (e >= 0) num else num shl (-e)
        val rhs = if (e >= 0) den shl e else den
        if (lhs < rhs) {
            e -= 1
        } else if (lhs >= (rhs shl 1)) {
            e += 1
        }
        // Now 1 <= (num/den) * 2^(-e) < 2.
        // Express (num/den) * 2^(-e) with sb + 2 fractional bits (sb-1 sig + G + R) and sticky bit:
        // scale = (sb + 1) - e -> scaledNum / scaledDen in [2^(sb+1), 2^(sb+2)).
        val scale = (format.sb + 1) - e
        val scaledNum = if (scale >= 0) num shl scale else num
        val scaledDen = if (scale >= 0) den else den shl (-scale)
        val q = scaledNum / scaledDen
        val r = scaledNum % scaledDen
        val sigGRS = (q shl 1) + if (r != BIG_ZERO) BIG_ONE else BIG_ZERO
        return roundNormalizedGRS(format, rm, negative, bigIntOf(e), sigGRS)
    }

    private fun roundNormalizedGRS(
        format: FloatingPointFormat,
        rm: RoundingModeValue,
        negative: Boolean,
        unbiasedExp: BigInt,
        sigGRS: BigInt,
    ): FloatingPointBits {
        // sigGRS has sb + 3 bits: bit (sb+2) is implicit 1, bits (sb+1..3) are stored sig, 2=G, 1=R, 0=S.
        val minNormalExp = format.minNormalUnbiasedExp
        val maxNormalExp = format.maxNormalUnbiasedExp
        var exp = unbiasedExp
        var workSig = sigGRS
        if (exp < minNormalExp) {
            val shiftBig = minNormalExp - exp
            val maxShift = format.sb + 3
            val shift = if (shiftBig >= bigIntOf(maxShift)) maxShift else shiftBig.toLongExact().toInt()
            val shifted = workSig shr shift
            val droppedNonZero = (workSig - (shifted shl shift)) != BIG_ZERO
            val stickyBit = if (droppedNonZero || (shifted % BIG_TWO) != BIG_ZERO) BIG_ONE else BIG_ZERO
            workSig = ((shifted shr 1) shl 1) + stickyBit
            exp = minNormalExp
        }
        // Extract main significand (bits sb+2 down to 3), Guard (bit 2), Round (bit 1), Sticky (bit 0).
        var mainSig = workSig shr 3
        val g = ((workSig shr 2) % BIG_TWO) != BIG_ZERO
        val r = ((workSig shr 1) % BIG_TWO) != BIG_ZERO
        val s = (workSig % BIG_TWO) != BIG_ZERO
        val lsb = (mainSig % BIG_TWO) != BIG_ZERO
        val anyLow = g || r || s
        val roundUp = when (rm) {
            RoundingModeValue.RNE -> g && (r || s || lsb)
            RoundingModeValue.RNA -> g
            RoundingModeValue.RTP -> !negative && anyLow
            RoundingModeValue.RTN -> negative && anyLow
            RoundingModeValue.RTZ -> false
        }
        if (roundUp) {
            mainSig += BIG_ONE
        }
        val normalThreshold = BIG_ONE shl (format.sb - 1)
        val overflowThreshold = BIG_ONE shl format.sb
        if (mainSig >= overflowThreshold) {
            mainSig = mainSig shr 1
            exp += BIG_ONE
        }
        if (exp > maxNormalExp) {
            val overflowToInf = when (rm) {
                RoundingModeValue.RNE, RoundingModeValue.RNA -> true
                RoundingModeValue.RTP -> !negative
                RoundingModeValue.RTN -> negative
                RoundingModeValue.RTZ -> false
            }
            return if (overflowToInf) inf(format, negative) else maxNormal(format, negative)
        }
        if (mainSig == BIG_ZERO) {
            return zero(format, negative)
        }
        return if (mainSig < normalThreshold) {
            // Subnormal (exp == minNormalExp)
            FloatingPointBits(format, negative, BIG_ZERO, mainSig)
        } else {
            val biasedExp = exp + format.bias
            val storedSig = mainSig - normalThreshold
            FloatingPointBits(format, negative, biasedExp, storedSig)
        }
    }

    private data class UnpackedFp(
        val sign: Boolean,
        val exp: BigInt,
        val sig: BigInt,
        val width: Int,
    )

    private fun finiteFullSig(x: FloatingPointBits): BigInt =
        if (x.isSubnormal) x.sigBits else (BIG_ONE shl (x.format.sb - 1)) + x.sigBits

    private fun finiteScaleExp(x: FloatingPointBits): BigInt = if (x.isSubnormal) {
        x.format.minSubnormalScaleExp
    } else {
        (x.expBits - x.format.bias) - bigIntOf(x.format.sb - 1)
    }

    private fun unpackFiniteNonZero(x: FloatingPointBits): UnpackedFp {
        val fmt = x.format
        var sig = finiteFullSig(x)
        var exp = if (x.isSubnormal) fmt.minNormalUnbiasedExp else x.expBits - fmt.bias
        val shiftToNorm = fmt.sb - sig.magnitudeBitLength()
        if (shiftToNorm > 0) {
            sig = sig shl shiftToNorm
            exp -= bigIntOf(shiftToNorm)
        }
        return UnpackedFp(x.sign, exp, sig, fmt.sb)
    }

    private fun compressToGRS(value: BigInt, targetSb: Int): BigInt {
        val targetW = targetSb + 3
        val bitLen = value.magnitudeBitLength()
        return when {
            bitLen <= targetW -> value shl (targetW - bitLen)
            else -> {
                val drop = bitLen - targetW
                val top = value shr drop
                val dropped = (value - (top shl drop)) != BIG_ZERO
                if (dropped && (top % BIG_TWO) == BIG_ZERO) top + BIG_ONE else top
            }
        }
    }

    private fun addUnpacked(
        fmt: FloatingPointFormat,
        rm: RoundingModeValue,
        a: UnpackedFp,
        b: UnpackedFp,
    ): FloatingPointBits {
        val w = maxOf(a.width, b.width)
        val aFirst = a.exp >= b.exp
        val hi = if (aFirst) a else b
        val lo = if (aFirst) b else a
        val hSign = hi.sign
        val hExp = hi.exp
        val hSig = hi.sig shl (w - hi.width)
        val lSign = lo.sign
        val lExp = lo.exp
        val lSig = lo.sig shl (w - lo.width)
        val diffBig = hExp - lExp
        // Retain 4 guard bits below w so exact half-ULP ties survive single-bit cancellation across powers of 2.
        val guard = 4
        val hiScaled = hSig shl guard
        val maxShift = w + guard
        val loScaled = if (diffBig >= bigIntOf(maxShift)) {
            BIG_ONE
        } else {
            val diff = diffBig.toLongExact().toInt()
            val loExt = lSig shl guard
            val q = loExt shr diff
            val dropped = (loExt - (q shl diff)) != BIG_ZERO
            if (dropped && (q % BIG_TWO) == BIG_ZERO) q + BIG_ONE else q
        }
        val (resSign, resMag) = if (hSign == lSign) {
            hSign to (hiScaled + loScaled)
        } else if (hiScaled >= loScaled) {
            hSign to (hiScaled - loScaled)
        } else {
            lSign to (loScaled - hiScaled)
        }
        if (resMag == BIG_ZERO) return zero(fmt, rm == RoundingModeValue.RTN)
        val resBits = resMag.magnitudeBitLength()
        val resExp = hExp + bigIntOf(resBits - (w + guard))
        return roundNormalizedGRS(fmt, rm, resSign, resExp, compressToGRS(resMag, fmt.sb))
    }

    private fun pow2Mod(exponent: BigInt, modulus: BigInt): BigInt {
        var result = BIG_ONE % modulus
        var base = BIG_TWO % modulus
        var e = exponent
        while (e > BIG_ZERO) {
            if ((e % BIG_TWO) != BIG_ZERO) result = (result * base) % modulus
            base = (base * base) % modulus
            e = e shr 1
        }
        return result
    }

    private fun roundScaledToInt(
        rm: RoundingModeValue,
        negative: Boolean,
        fullSig: BigInt,
        scaleExp: BigInt,
        sb: Int,
    ): BigInt {
        val negShift = -scaleExp
        if (negShift > bigIntOf(sb + 1)) {
            return when (rm) {
                RoundingModeValue.RTZ, RoundingModeValue.RNE, RoundingModeValue.RNA -> BIG_ZERO
                RoundingModeValue.RTP -> if (negative) BIG_ZERO else BIG_ONE
                RoundingModeValue.RTN -> if (negative) -BIG_ONE else BIG_ZERO
            }
        }
        val shift = negShift.toLongExact().toInt()
        val den = BIG_ONE shl shift
        val signedNum = if (negative) -fullSig else fullSig
        return roundRationalToInt(rm, BigFraction.of(signedNum, den))
    }

    private fun absBigInt(n: BigInt): BigInt = if (n < BIG_ZERO) -n else n

    private fun exactIntegerSqrt(n: BigInt): BigInt {
        if (n <= BIG_ZERO) return BIG_ZERO
        var x = BIG_ONE shl ((n.magnitudeBitLength() + 1) / 2)
        while (true) {
            val next = (x + n / x) shr 1
            if (next >= x) return x
            x = next
        }
    }
}

internal fun bigIntToMsbBits(value: BigInt, width: Int): String {
    val chars = CharArray(width)
    var v = value
    for (i in width - 1 downTo 0) {
        chars[i] = if ((v % BIG_TWO) != BIG_ZERO) '1' else '0'
        v /= BIG_TWO
    }
    return chars.concatToString()
}

internal fun parseMsbBits(bits: String): BigInt {
    var acc = BIG_ZERO
    for (c in bits) {
        acc = (acc shl 1) + if (c == '1') BIG_ONE else BIG_ZERO
    }
    return acc
}
