package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.FloatingPointBits
import com.eignex.klause.lowering.FloatingPointFormat
import com.eignex.klause.lowering.FloatingPointMath
import com.eignex.klause.lowering.RoundingModeValue
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun smtFpMinZeroKey(eb: Int, sb: Int, posNeg: Boolean): String =
    "@fp.min.${if (posNeg) "pn" else "np"}:$eb:$sb"

internal fun smtFpMaxZeroKey(eb: Int, sb: Int, posNeg: Boolean): String =
    "@fp.max.${if (posNeg) "pn" else "np"}:$eb:$sb"

internal fun smtFpToRealSpecialKey(eb: Int, sb: Int, kind: String): String =
    "@fp.to_real.$kind:$eb:$sb"

internal fun smtFpToBvTableKey(signed: Boolean, eb: Int, sb: Int, width: Int): String =
    "@fp.${if (signed) "to_sbv" else "to_ubv"}:$eb:$sb:$width"

internal sealed interface SmtFpCoordinate {
    data class Bits(val names: List<String>) : SmtFpCoordinate
    data class Fp(val eb: Int, val sb: Int, val names: List<String>) : SmtFpCoordinate
    data class Rm(val names: List<String>) : SmtFpCoordinate
    data class Bool(val name: String) : SmtFpCoordinate
    data class Real(val name: String) : SmtFpCoordinate
}

internal class SmtFloatingPointCheck(
    private val operator: String,
    private val indices: List<Int>,
    private val arguments: List<SmtFpCoordinate>,
    private val result: SmtFpCoordinate,
    private val extraBools: List<String> = emptyList(),
    private val activationBool: String? = null,
) {
    fun check(values: SmtModelValues): Boolean {
        values.checkpoint()
        fun boolVal(name: String): Boolean = when (name) {
            "true" -> true
            "false" -> false
            else -> values.boolean(name)
        }
        if (activationBool != null && !boolVal(activationBool)) return true
        fun fpVal(coord: SmtFpCoordinate.Fp): FloatingPointBits =
            FloatingPointBits.fromLsbBooleanList(
                FloatingPointFormat(coord.eb, coord.sb),
                coord.names.map(::boolVal),
            )
        fun rmVal(coord: SmtFpCoordinate.Rm): RoundingModeValue =
            RoundingModeValue.fromLsbBits(coord.names.map(::boolVal))
        fun bvVal(coord: SmtFpCoordinate.Bits): BigInt =
            coord.names.asReversed().fold(BIG_ZERO) { acc, name ->
                values.checkpoint()
                (acc shl 1) + if (boolVal(name)) BIG_ONE else BIG_ZERO
            }
        fun signedBvVal(coord: SmtFpCoordinate.Bits): BigInt {
            val u = bvVal(coord)
            return if (boolVal(coord.names.last())) u - (BIG_ONE shl coord.names.size) else u
        }

        return when (operator) {
            "fp" -> {
                val s = boolVal((arguments[0] as SmtFpCoordinate.Bits).names.single())
                val e = bvVal(arguments[1] as SmtFpCoordinate.Bits)
                val m = bvVal(arguments[2] as SmtFpCoordinate.Bits)
                val res = result as SmtFpCoordinate.Fp
                val expected = FloatingPointBits(FloatingPointFormat(res.eb, res.sb), s, e, m).canonicalize()
                fpVal(res) == expected
            }
            "=", "distinct" -> {
                val expected = if (arguments[0] is SmtFpCoordinate.Fp) {
                    val fps = arguments.map { fpVal(it as SmtFpCoordinate.Fp) }
                    if (operator == "=") fps.distinct().size == 1 else fps.distinct().size == fps.size
                } else {
                    val rms = arguments.map { rmVal(it as SmtFpCoordinate.Rm) }
                    if (operator == "=") rms.distinct().size == 1 else rms.distinct().size == rms.size
                }
                boolVal((result as SmtFpCoordinate.Bool).name) == expected
            }
            "ite" -> {
                val cond = boolVal((arguments[0] as SmtFpCoordinate.Bool).name)
                if (result is SmtFpCoordinate.Fp) {
                    val expected = fpVal((if (cond) arguments[1] else arguments[2]) as SmtFpCoordinate.Fp)
                    fpVal(result) == expected
                } else {
                    val expected = rmVal((if (cond) arguments[1] else arguments[2]) as SmtFpCoordinate.Rm)
                    rmVal(result as SmtFpCoordinate.Rm) == expected
                }
            }
            "fp.abs" -> fpVal(result as SmtFpCoordinate.Fp) ==
                FloatingPointMath.abs(fpVal(arguments[0] as SmtFpCoordinate.Fp))
            "fp.neg" -> fpVal(result as SmtFpCoordinate.Fp) ==
                FloatingPointMath.neg(fpVal(arguments[0] as SmtFpCoordinate.Fp))
            "fp.add" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpAdd(
                rmVal(arguments[0] as SmtFpCoordinate.Rm),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
                fpVal(arguments[2] as SmtFpCoordinate.Fp),
            )
            "fp.sub" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpSub(
                rmVal(arguments[0] as SmtFpCoordinate.Rm),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
                fpVal(arguments[2] as SmtFpCoordinate.Fp),
            )
            "fp.mul" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpMul(
                rmVal(arguments[0] as SmtFpCoordinate.Rm),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
                fpVal(arguments[2] as SmtFpCoordinate.Fp),
            )
            "fp.div" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpDiv(
                rmVal(arguments[0] as SmtFpCoordinate.Rm),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
                fpVal(arguments[2] as SmtFpCoordinate.Fp),
            )
            "fp.fma" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpFma(
                rmVal(arguments[0] as SmtFpCoordinate.Rm),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
                fpVal(arguments[2] as SmtFpCoordinate.Fp),
                fpVal(arguments[3] as SmtFpCoordinate.Fp),
            )
            "fp.sqrt" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpSqrt(
                rmVal(arguments[0] as SmtFpCoordinate.Rm),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
            )
            "fp.rem" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpRem(
                fpVal(arguments[0] as SmtFpCoordinate.Fp),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
            )
            "fp.roundToIntegral" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpRoundToIntegral(
                rmVal(arguments[0] as SmtFpCoordinate.Rm),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
            )
            "fp.min" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpMin(
                fpVal(arguments[0] as SmtFpCoordinate.Fp),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
                boolVal(extraBools[0]),
                boolVal(extraBools[1]),
            )
            "fp.max" -> fpVal(result as SmtFpCoordinate.Fp) == FloatingPointMath.fpMax(
                fpVal(arguments[0] as SmtFpCoordinate.Fp),
                fpVal(arguments[1] as SmtFpCoordinate.Fp),
                boolVal(extraBools[0]),
                boolVal(extraBools[1]),
            )
            "fp.eq", "fp.leq", "fp.lt", "fp.geq", "fp.gt" -> {
                val fps = arguments.map { fpVal(it as SmtFpCoordinate.Fp) }
                val expected = (1 until fps.size).all { i ->
                    when (operator) {
                        "fp.eq" -> FloatingPointMath.fpEq(fps[i - 1], fps[i])
                        "fp.leq" -> FloatingPointMath.fpLeq(fps[i - 1], fps[i])
                        "fp.lt" -> FloatingPointMath.fpLt(fps[i - 1], fps[i])
                        "fp.geq" -> FloatingPointMath.fpGeq(fps[i - 1], fps[i])
                        else -> FloatingPointMath.fpGt(fps[i - 1], fps[i])
                    }
                }
                boolVal((result as SmtFpCoordinate.Bool).name) == expected
            }
            "fp.isNormal", "fp.isSubnormal", "fp.isZero", "fp.isInfinite",
            "fp.isNaN", "fp.isNegative", "fp.isPositive" -> {
                val x = fpVal(arguments[0] as SmtFpCoordinate.Fp)
                val expected = when (operator) {
                    "fp.isNormal" -> x.isNormal
                    "fp.isSubnormal" -> x.isSubnormal
                    "fp.isZero" -> x.isZero
                    "fp.isInfinite" -> x.isInfinite
                    "fp.isNaN" -> x.isNaN
                    "fp.isNegative" -> x.isNegative
                    else -> x.isPositive
                }
                boolVal((result as SmtFpCoordinate.Bool).name) == expected
            }
            "to_fp_bv" -> {
                val res = result as SmtFpCoordinate.Fp
                val bv = arguments[0] as SmtFpCoordinate.Bits
                val expected = FloatingPointBits.fromLsbBooleanList(
                    FloatingPointFormat(res.eb, res.sb),
                    bv.names.map(::boolVal),
                )
                fpVal(res) == expected
            }
            "to_fp_fp" -> {
                val res = result as SmtFpCoordinate.Fp
                val expected = FloatingPointMath.fpToFp(
                    FloatingPointFormat(res.eb, res.sb),
                    rmVal(arguments[0] as SmtFpCoordinate.Rm),
                    fpVal(arguments[1] as SmtFpCoordinate.Fp),
                )
                fpVal(res) == expected
            }
            "to_fp_sbv" -> {
                val res = result as SmtFpCoordinate.Fp
                val expected = FloatingPointMath.bvToFp(
                    FloatingPointFormat(res.eb, res.sb),
                    rmVal(arguments[0] as SmtFpCoordinate.Rm),
                    signedBvVal(arguments[1] as SmtFpCoordinate.Bits),
                )
                fpVal(res) == expected
            }
            "to_fp_ubv" -> {
                val res = result as SmtFpCoordinate.Fp
                val expected = FloatingPointMath.bvToFp(
                    FloatingPointFormat(res.eb, res.sb),
                    rmVal(arguments[0] as SmtFpCoordinate.Rm),
                    bvVal(arguments[1] as SmtFpCoordinate.Bits),
                )
                fpVal(res) == expected
            }
            "to_fp_real" -> {
                val res = result as SmtFpCoordinate.Fp
                val rm = rmVal(arguments[0] as SmtFpCoordinate.Rm)
                val realName = (arguments[1] as SmtFpCoordinate.Real).name
                val exact = when {
                    isUnsignedNumericAtom(realName) -> smtRationalValue(realName, values.cancellation)
                    else -> {
                        val realTerm = values.real(realName)
                        values.exactReal(SmtValue.Real(realTerm))
                            ?: (if (realTerm == "pi") smtExactArithmetic(values.cancellation).pi() else null)
                            ?: smtRationalValue(realTerm, values.cancellation)
                    }
                }
                val frac = exact?.rational
                if (frac != null) {
                    fpVal(res) == FloatingPointMath.realToFp(FloatingPointFormat(res.eb, res.sb), rm, frac)
                } else {
                    checkRealToFpExact(values, FloatingPointFormat(res.eb, res.sb), rm, exact, fpVal(res))
                }
            }
            "fp.to_ubv", "fp.to_sbv" -> {
                val rm = rmVal(arguments[0] as SmtFpCoordinate.Rm)
                val x = fpVal(arguments[1] as SmtFpCoordinate.Fp)
                val expected = if (operator == "fp.to_ubv") {
                    FloatingPointMath.fpToUbv(rm, x, indices[0])
                } else {
                    FloatingPointMath.fpToSbv(rm, x, indices[0])
                }
                if (expected == null) true else bvVal(result as SmtFpCoordinate.Bits) == expected
            }
            "fp.to_real" -> {
                val x = fpVal(arguments[0] as SmtFpCoordinate.Fp)
                if (!x.isFinite) return true
                val expectedFrac = x.toExactRational() ?: return false
                val realName = (result as SmtFpCoordinate.Real).name
                val actual = if (isUnsignedNumericAtom(realName)) {
                    smtRationalValue(realName, values.cancellation)
                } else {
                    val actualTerm = values.real(realName)
                    values.exactReal(SmtValue.Real(actualTerm))
                        ?: smtRationalValue(actualTerm, values.cancellation)
                } ?: return false
                val arithmetic = smtExactArithmetic(values.cancellation)
                arithmetic.compare(actual, arithmetic.rational(expectedFrac)) == 0
            }
            else -> error("unexpected floating-point check operator '$operator'")
        }
    }

    private fun checkRealToFpExact(
        values: SmtModelValues,
        format: FloatingPointFormat,
        rm: RoundingModeValue,
        exact: com.eignex.klause.arithmetic.real.ExactRealValue?,
        actual: FloatingPointBits,
    ): Boolean {
        if (exact == null || actual.isNaN) return false
        val arithmetic = smtExactArithmetic(values.cancellation)
        val zeroCmp = arithmetic.compare(exact, arithmetic.rational(BigFraction.ZERO)) ?: return false
        if (zeroCmp == 0) return actual == FloatingPointMath.zero(format, false)
        // For irrational exact reals, rounding cannot hit a dyadic midpoint; check exact neighboring dyadic interval.
        val maxNormal = FloatingPointMath.maxNormal(format, false).toExactRational() ?: return false
        val halfUlpMaxShift = format.maxNormalUnbiasedExp - bigIntOf(format.sb)
        val maxShift = bigIntOf(Int.MAX_VALUE)
        if (halfUlpMaxShift > maxShift || halfUlpMaxShift < -maxShift) return false
        val halfUlpMax = dyadicPower(halfUlpMaxShift.toLongExact().toInt())
        val ovfThresh = maxNormal + halfUlpMax
        if (actual.isInfinite) {
            return if (!actual.sign) {
                when (rm) {
                    RoundingModeValue.RNE, RoundingModeValue.RNA ->
                        (arithmetic.compare(exact, arithmetic.rational(ovfThresh)) ?: return false) >= 0
                    RoundingModeValue.RTP ->
                        (arithmetic.compare(exact, arithmetic.rational(maxNormal)) ?: return false) > 0
                    RoundingModeValue.RTN, RoundingModeValue.RTZ -> false
                }
            } else {
                when (rm) {
                    RoundingModeValue.RNE, RoundingModeValue.RNA ->
                        (arithmetic.compare(exact, arithmetic.rational(ovfThresh.negated())) ?: return false) <= 0
                    RoundingModeValue.RTN ->
                        (arithmetic.compare(exact, arithmetic.rational(maxNormal.negated())) ?: return false) < 0
                    RoundingModeValue.RTP, RoundingModeValue.RTZ -> false
                }
            }
        }
        val v = actual.toExactRational()!!
        if (zeroCmp > 0 && actual.sign) return false
        if (zeroCmp < 0 && !actual.sign) return false
        val isPosMax = actual == FloatingPointMath.maxNormal(format, false)
        val isNegMax = actual == FloatingPointMath.maxNormal(format, true)
        val predVal = if (isNegMax) null else predFiniteBits(actual).toExactRational()!!
        val succVal = if (isPosMax) null else succFiniteBits(actual).toExactRational()!!
        fun cmp(bound: BigFraction): Int? = arithmetic.compare(exact, arithmetic.rational(bound))
        val half = BigFraction.of(BIG_ONE, BIG_TWO)
        return when (rm) {
            RoundingModeValue.RTZ -> if (zeroCmp > 0) {
                (cmp(v) ?: return false) >= 0 && (succVal == null || (cmp(succVal) ?: return false) < 0)
            } else {
                (cmp(v) ?: return false) <= 0 && (predVal == null || (cmp(predVal) ?: return false) > 0)
            }
            RoundingModeValue.RTP -> {
                if (actual.isZero && !actual.sign) false
                else (cmp(v) ?: return false) <= 0 && (predVal == null || (cmp(predVal) ?: return false) > 0)
            }
            RoundingModeValue.RTN -> {
                if (actual.isZero && actual.sign) false
                else (cmp(v) ?: return false) >= 0 && (succVal == null || (cmp(succVal) ?: return false) < 0)
            }
            RoundingModeValue.RNE, RoundingModeValue.RNA -> {
                val loBound = if (predVal == null) ovfThresh.negated() else (predVal + v) * half
                val hiBound = if (succVal == null) ovfThresh else (v + succVal) * half
                val cmpLo = cmp(loBound) ?: return false
                val cmpHi = cmp(hiBound) ?: return false
                val lsbEven = (actual.sigBits % BIG_TWO) == BIG_ZERO
                if (rm == RoundingModeValue.RNE) {
                    if (lsbEven) cmpLo >= 0 && cmpHi <= 0 else cmpLo > 0 && cmpHi < 0
                } else {
                    if (zeroCmp > 0) cmpLo >= 0 && cmpHi < 0 else cmpLo > 0 && cmpHi <= 0
                }
            }
        }
    }
}

private fun isUnsignedNumericAtom(name: String): Boolean =
    name.isNotEmpty() && name[0] in '0'..'9' && name.all { it in '0'..'9' || it == '.' }

private fun predFiniteBits(x: FloatingPointBits): FloatingPointBits {
    val fmt = x.format
    if (x.isZero) return FloatingPointBits(fmt, true, BIG_ZERO, BIG_ONE)
    val mag = (x.expBits shl fmt.storedSigBits) + x.sigBits
    val nextMag = if (x.sign) mag + BIG_ONE else mag - BIG_ONE
    val nextExp = nextMag shr fmt.storedSigBits
    val nextSig = nextMag - (nextExp shl fmt.storedSigBits)
    return FloatingPointBits(fmt, if (nextMag == BIG_ZERO) false else x.sign, nextExp, nextSig)
}

private fun succFiniteBits(x: FloatingPointBits): FloatingPointBits {
    val fmt = x.format
    if (x.isZero) return FloatingPointBits(fmt, false, BIG_ZERO, BIG_ONE)
    val mag = (x.expBits shl fmt.storedSigBits) + x.sigBits
    val nextMag = if (x.sign) mag - BIG_ONE else mag + BIG_ONE
    val nextExp = nextMag shr fmt.storedSigBits
    val nextSig = nextMag - (nextExp shl fmt.storedSigBits)
    return FloatingPointBits(fmt, if (nextMag == BIG_ZERO) false else x.sign, nextExp, nextSig)
}

private fun dyadicPower(exp: Int): BigFraction = if (exp >= 0) {
    BigFraction.of(BIG_ONE shl exp, BIG_ONE)
} else {
    BigFraction.of(BIG_ONE, BIG_ONE shl (-exp))
}

internal data class SmtFpToBvTableEntry(
    val rmBitNames: List<String>,
    val fpBitNames: List<String>,
    val unspecBitNames: List<String>,
)

internal class SmtFpToBvTableReconstruction(
    private val eb: Int,
    private val sb: Int,
    private val entries: List<SmtFpToBvTableEntry>,
    private val width: Int,
) : SmtReconstruction {
    override fun reconstruct(values: SmtModelValues): SmtValue {
        fun boolVal(name: String): Boolean = when (name) {
            "true" -> true
            "false" -> false
            else -> values.boolean(name)
        }
        val fmt = FloatingPointFormat(eb, sb)
        val fpSort = SmtSort.FloatingPoint(eb, sb)
        val renderedEntries = entries.map { entry ->
            val rm = SmtValue.RoundingMode(
                RoundingModeValue.fromLsbBits(entry.rmBitNames.map(::boolVal)).shortName,
            )
            val fpBits = FloatingPointBits.fromLsbBooleanList(fmt, entry.fpBitNames.map(::boolVal))
            val (_, expStr, sigStr) = fpBits.toMsbBitStrings()
            val fp = SmtValue.FloatingPoint(fpBits.sign, expStr, sigStr)
            val bv = SmtValue.BitVector(
                entry.unspecBitNames.asReversed().joinToString("") { if (boolVal(it)) "1" else "0" },
            )
            listOf(rm, fp) to bv
        }
        val defaultVal = renderedEntries.lastOrNull()?.second ?: SmtValue.BitVector("0".repeat(width))
        return SmtValue.Function(listOf(SmtSort.RoundingMode, fpSort), renderedEntries, defaultVal)
    }
}
