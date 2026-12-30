package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.ArithmeticInterrupted
import com.eignex.klause.arithmetic.ArithmeticResourceLimit
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ExactRealValue
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.coroutines.cancellation.CancellationException

internal enum class SmtArithmeticOperation { DIV_MOD, REAL_DIV, FLOOR, POWER }

internal class SmtArithmeticCheck(private val operation: SmtArithmeticOperation,
    private val coordinates: List<String>) : SmtSourceCheck {
    override fun check(values: SmtModelValues): Boolean = try {
        checkOperation(values)
    } catch (_: ArithmeticResourceLimit) {
        throw SmtSourceCheckingUnavailable()
    } catch (_: ArithmeticInterrupted) {
        throw CancellationException("SMT arithmetic source checking interrupted")
    } catch (_: RealCertificationUnavailable) {
        throw SmtSourceCheckingUnavailable()
    }

    private fun checkOperation(values: SmtModelValues): Boolean = when (operation) {
        SmtArithmeticOperation.DIV_MOD -> {
            val integers = coordinates.map { parseBigInt(values.integer(it)) }
            val (a, b) = integers
            val q = integers[2]
            val r = integers[3]
            b == BIG_ZERO || (a == b * q + r && r >= BIG_ZERO && r < b.abs())
        }
        SmtArithmeticOperation.POWER -> {
            val (base, exponent, actual) = coordinates.map { parseBigInt(values.integer(it)) }
            val expected = when {
                exponent == BIG_ZERO -> BIG_ONE
                base == BIG_ONE -> BIG_ONE
                base == -BIG_ONE -> if (exponent.remainderOf(BIG_TWO) == BIG_ZERO) BIG_ONE else -BIG_ONE
                exponent < BIG_ZERO || base == BIG_ZERO -> BIG_ZERO
                else -> integerPower(base, exponent, values)
            }
            actual == expected
        }
        SmtArithmeticOperation.REAL_DIV, SmtArithmeticOperation.FLOOR -> checkReals(values)
    }

    private fun integerPower(base: BigInt, exponent: BigInt, values: SmtModelValues): BigInt {
        val arithmetic = TranscendentalArithmetic(cancellation = values.cancellation)
        var remaining = exponent
        var factor = BigFraction.ofInteger(base)
        var result = BigFraction.ONE
        while (remaining > BIG_ZERO) {
            values.arithmeticCheckpoint()
            if (remaining.remainderOf(BIG_TWO) == BIG_ONE) result = arithmetic.multiply(result, factor)
            remaining = remaining shr 1
            if (remaining > BIG_ZERO) factor = arithmetic.multiply(factor, factor)
        }
        return result.num
    }

    private fun checkReals(values: SmtModelValues): Boolean {
        val arithmetic = smtExactArithmetic(values.cancellation)
        val a = real(values, coordinates[0])
        return if (operation == SmtArithmeticOperation.REAL_DIV) {
            val b = real(values, coordinates[1])
            val zero = arithmetic.rational(BigFraction.ZERO)
            if (compare(arithmetic, b, zero) == 0) true
            else compare(arithmetic, a, arithmetic.multiply(listOf(b, real(values, coordinates[2])))) == 0
        } else {
            val q = arithmetic.rational(BigFraction.ofInteger(parseBigInt(values.integer(coordinates[1]))))
            val next = arithmetic.add(listOf(q, arithmetic.rational(BigFraction.ONE)))
            compare(arithmetic, q, a) <= 0 && compare(arithmetic, a, next) < 0
        }
    }

    private fun real(values: SmtModelValues, name: String): ExactRealValue =
        values.exactReal(name) ?: throw SmtSourceCheckingUnavailable()

    private fun compare(arithmetic: ExactRealArithmetic, left: ExactRealValue, right: ExactRealValue): Int =
        arithmetic.compare(left, right) ?: throw SmtSourceCheckingUnavailable()
}

internal data class SmtArithmeticApplication(val coordinates: List<String>, val activation: String?)

internal class SmtArithmeticCongruenceCheck(private val applications: List<SmtArithmeticApplication>,
    private val real: Boolean) : SmtSourceCheck {
    private class RealApplication(
        val numerator: SmtValue,
        val denominator: SmtValue,
        val result: SmtValue,
        val numeratorKey: Any?,
        val denominatorKey: Any?,
    )

    private class RealGroup(var representative: RealApplication, var certifiedResult: Any? = null)

    override fun check(values: SmtModelValues): Boolean =
        if (real) checkRealApplications(values) else checkIntegerApplications(values)

    private fun checkIntegerApplications(values: SmtModelValues): Boolean {
        val seen = HashMap<Pair<BigInt, BigInt>, Pair<BigInt, BigInt>>()
        for (application in applications) {
            values.arithmeticCheckpoint()
            if (application.activation?.let { !values.boolean(it) } == true) continue
            val coordinates = application.coordinates
            val arguments = parseBigInt(values.integer(coordinates[0])) to parseBigInt(values.integer(coordinates[1]))
            val results = parseBigInt(values.integer(coordinates[2])) to parseBigInt(values.integer(coordinates[3]))
            val existing = seen[arguments]
            if (existing == null) seen[arguments] = results
            else if (existing != results) return false
        }
        return true
    }

    private fun checkRealApplications(values: SmtModelValues): Boolean {
        val groups = HashMap<Pair<Any, Any>, RealGroup>()
        val uncertified = ArrayList<RealApplication>()
        var unavailable = false
        for (application in applications) {
            values.arithmeticCheckpoint()
            if (application.activation?.let { !values.boolean(it) } == true) continue
            val entry = readRealApplication(values, application.coordinates)
            if (entry.numeratorKey != null && entry.denominatorKey != null) {
                when (recordCertified(values, groups, entry.numeratorKey to entry.denominatorKey, entry)) {
                    false -> return false
                    null -> unavailable = true
                    true -> Unit
                }
            } else {
                uncertified += entry
            }
        }
        if (uncertified.isNotEmpty()) {
            when (checkUncertifiedRealApplications(values, uncertified, groups.values.map { it.representative })) {
                false -> return false
                null -> unavailable = true
                true -> Unit
            }
        }
        if (unavailable) throw SmtSourceCheckingUnavailable()
        return true
    }

    private fun readRealApplication(values: SmtModelValues, coordinates: List<String>): RealApplication {
        val numerator = values.value(coordinates[0])
        val denominator = values.value(coordinates[1])
        val result = values.value(coordinates[2])
        return RealApplication(
            numerator = numerator,
            denominator = denominator,
            result = result,
            numeratorKey = values.equalityKey(numerator),
            denominatorKey = values.equalityKey(denominator),
        )
    }

    private fun recordCertified(
        values: SmtModelValues,
        groups: HashMap<Pair<Any, Any>, RealGroup>,
        key: Pair<Any, Any>,
        entry: RealApplication,
    ): Boolean? {
        val group = groups[key]
        if (group == null) {
            groups[key] = RealGroup(entry)
            return true
        }
        val existingKey = group.certifiedResult
            ?: values.equalityKey(group.representative.result)?.also { group.certifiedResult = it }
        val entryResultKey = values.equalityKey(entry.result)
        if (existingKey != null && entryResultKey != null) return existingKey == entryResultKey
        val equal = values.equal(group.representative.result, entry.result)
        if (equal != false && existingKey == null && entryResultKey != null) {
            group.representative = entry
            group.certifiedResult = entryResultKey
        }
        return equal
    }

    private fun checkUncertifiedRealApplications(
        values: SmtModelValues,
        uncertified: List<RealApplication>,
        certified: List<RealApplication>,
    ): Boolean? {
        var unavailable = false
        for (first in uncertified.indices) {
            val a = uncertified[first]
            for (second in first + 1 until uncertified.size) {
                when (checkRealPair(values, a, uncertified[second])) {
                    false -> return false
                    null -> unavailable = true
                    true -> Unit
                }
            }
            for (b in certified) {
                when (checkRealPair(values, a, b)) {
                    false -> return false
                    null -> unavailable = true
                    true -> Unit
                }
            }
        }
        return if (unavailable) null else true
    }

    private fun checkRealPair(values: SmtModelValues, a: RealApplication, b: RealApplication): Boolean? {
        values.arithmeticCheckpoint()
        if (a.numeratorKey != null && b.numeratorKey != null && a.numeratorKey != b.numeratorKey) return true
        if (a.denominatorKey != null && b.denominatorKey != null && a.denominatorKey != b.denominatorKey) return true
        val numeratorEqual = if (a.numeratorKey != null && b.numeratorKey != null) true
        else values.equal(a.numerator, b.numerator)
        if (numeratorEqual == false) return true
        val denominatorEqual = if (a.denominatorKey != null && b.denominatorKey != null) true
        else values.equal(a.denominator, b.denominator)
        if (denominatorEqual == false) return true
        val resultEqual = values.equal(a.result, b.result)
        return when {
            resultEqual == true -> true
            numeratorEqual == null || denominatorEqual == null -> null
            else -> resultEqual
        }
    }
}

private fun SmtModelValues.arithmeticCheckpoint() {
    checkpoint()
}
