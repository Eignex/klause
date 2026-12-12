package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanInterval
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.PresolveShared
import com.eignex.util.hash.splitmix64
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal class ParallelRow(val vector: ParallelVector, val interval: ParallelInterval)

internal data class ParallelSide(val bound: BigFraction, val strict: Boolean) {
    fun tighterThan(other: ParallelSide?, lower: Boolean): Boolean {
        if (other == null) return true
        val comparison = bound.compareTo(other.bound)
        return if (comparison == 0) strict && !other.strict else (comparison > 0) == lower
    }
}

internal data class ParallelInterval(val lower: ParallelSide?, val upper: ParallelSide?) {
    val infeasible: Boolean get() = lower != null && upper != null &&
        (lower.bound > upper.bound || (lower.bound == upper.bound && (lower.strict || upper.strict)))

    fun intersect(other: ParallelInterval): ParallelInterval = ParallelInterval(
        if (other.lower?.tighterThan(lower, lower = true) == true) other.lower else lower,
        if (other.upper?.tighterThan(upper, lower = false) == true) other.upper else upper,
    )

    companion object {
        val UNBOUNDED = ParallelInterval(null, null)
        val EMPTY = ParallelInterval(ParallelSide(BigFraction.ZERO, true), ParallelSide(BigFraction.ZERO, true))
    }
}

internal sealed class ParallelVector(val size: Int) {
    abstract fun ref(index: Int): Int
    abstract fun coefficient(index: Int): BigFraction

    protected open fun coefficientHash(index: Int): Long {
        val value = coefficient(index)
        return if (value.den == BIG_ONE && value.num.fitsLong()) value.num.toLongExact() else value.hashCode().toLong()
    }

    fun hash(visit: () -> Unit): Long {
        var hash = splitmix64(size.toLong())
        for (index in 0 until size) {
            visit()
            hash = splitmix64(hash xor ref(index).toLong() xor splitmix64(coefficientHash(index)))
        }
        return hash
    }

    fun matches(other: ParallelVector, visit: () -> Unit): Boolean {
        if (size != other.size) return false
        for (index in 0 until size) {
            visit()
            if (ref(index) != other.ref(index)) return false
            if (this is LongVector && other is LongVector) {
                if (longCoeff(index) != other.longCoeff(index)) return false
            } else if (coefficient(index) != other.coefficient(index)) {
                return false
            }
        }
        return true
    }

    fun replacement(interval: ParallelInterval, visit: () -> Unit): Factor? {
        val lower = interval.lower ?: return null
        val upper = interval.upper ?: return null
        val refs = IntArray(size) {
            visit()
            ref(it)
        }
        val coefficients = List(size) {
            visit()
            coefficient(it)
        }
        val integral = lower.bound.den == BIG_ONE && upper.bound.den == BIG_ONE &&
            coefficients.all { it.den == BIG_ONE }
        if (integral && refs.all(Term::isBool)) return booleanReplacement(refs, coefficients, lower, upper)
        if (refs.any(Term::isBool)) return null
        return if (lower.bound == upper.bound) {
            if (integral && refs.all(Term::isInt)) integerEquality(refs, coefficients, lower.bound.num) else {
                ExactLinear.of(refs, coefficients, LinearOp.EQ, lower.bound)
            }
        } else {
            ExactLinearInterval.of(refs, coefficients, lower.bound, upper.bound,
                lowerStrict = lower.strict, upperStrict = upper.strict)
        }
    }

    private fun integerEquality(refs: IntArray, coefficients: List<BigFraction>, bound: BigInt): Linear {
        val variables = IntArray(size) { Term.intVar(refs[it]) }
        return if (bound.fitsLong() && coefficients.all { it.num.fitsLong() }) {
            Linear(LongArray(size) { coefficients[it].num.toLongExact() }, variables, LinearOp.EQ, bound.toLongExact())
        } else {
            Linear(variables, Array(size) { coefficients[it].num }, LinearOp.EQ, bound)
        }
    }

    private fun booleanReplacement(
        refs: IntArray,
        coefficients: List<BigFraction>,
        lower: ParallelSide,
        upper: ParallelSide,
    ): Factor? {
        val literals = IntArray(size) { Term.lit(refs[it]) }
        if (lower.bound == upper.bound) {
            val bound = lower.bound.num
            if (bound.fitsLong() && coefficients.all { it.num.fitsLong() }) {
                return PseudoBoolean(LongArray(size) { coefficients[it].num.toLongExact() }, literals,
                    PbOp.EQ, bound.toLongExact())
            }
            return PseudoBoolean(Array(size) { coefficients[it].num }, literals, PbOp.EQ, bound)
        }
        if (coefficients.all { it == BigFraction.ONE } &&
            lower.bound >= BigFraction.ZERO && upper.bound <= BigFraction.ofLong(size.toLong())
        ) {
            return Cardinality(literals, lower.bound.num.toLongExact().toInt(), upper.bound.num.toLongExact().toInt())
        }
        return PseudoBooleanInterval(Array(size) { coefficients[it].num }, literals, lower.bound.num, upper.bound.num)
    }

    private class LongVector(val row: LinearRow, val constants: IntegerConstants, val divisor: Long) :
        ParallelVector(row.size) {
        override fun ref(index: Int): Int = row.ref(index)
        fun longCoeff(index: Int): Long = constants.coeff(index) / divisor
        override fun coefficient(index: Int): BigFraction = BigFraction.ofLong(longCoeff(index))

        override fun coefficientHash(index: Int): Long = longCoeff(index)
    }

    private class IntegralVector(val row: LinearRow, val constants: IntegralConstants, val divisor: BigInt) :
        ParallelVector(row.size) {
        override fun ref(index: Int): Int = row.ref(index)
        override fun coefficient(index: Int): BigFraction =
            BigFraction.of(constants.exactCoeff(index) / divisor, BIG_ONE)
    }

    private class RationalVector(val row: LinearRow, val scale: BigFraction) : ParallelVector(row.size) {
        override fun ref(index: Int): Int = row.ref(index)
        override fun coefficient(index: Int): BigFraction = exactCoeff(row, index) * scale
    }

    private class OwnedVector(private val terms: List<Pair<Int, BigFraction>>) : ParallelVector(terms.size) {
        override fun ref(index: Int): Int = terms[index].first
        override fun coefficient(index: Int): BigFraction = terms[index].second
    }

    companion object {
        fun of(row: LinearRow, visit: () -> Unit): ParallelRow? {
            if (row.activator != LinearRow.ALWAYS || row.relation == LinearOp.NE) return null
            val constants = row.constants
            if (row.relation == LinearOp.GE && constants is IntegerConstants && constants.bound == 1L &&
                constants.coefficients is UnitConsts && row.size > 0 && Term.isBool(row.ref(0))
            ) return null
            if (row.size == 0) return emptyRow(row)
            var previous: Int? = null
            var discrete = true
            var gcd = 0L
            var compact = constants is IntegerConstants
            for (index in 0 until row.size) {
                visit()
                val reference = row.ref(index)
                val order = refOrder(reference)
                if (previous != null && order <= previous) return coalesced(row, visit)
                previous = order
                if (Term.isReal(reference)) discrete = false
                if (constants is IntegerConstants) {
                    val coefficient = constants.coeff(index)
                    if (coefficient == 0L) return coalesced(row, visit)
                    if (coefficient == Long.MIN_VALUE) compact = false
                    if (compact && gcd != 1L) gcd = PresolveShared.gcd(gcd, coefficient)
                } else if (exactCoeff(row, index).isZero) {
                    return coalesced(row, visit)
                }
            }
            if (discrete && constants is IntegralConstants) {
                return if (compact && constants is IntegerConstants) compactRow(row, constants, gcd) else {
                    wideRow(row, constants, visit)
                }
            }
            val scale = exactCoeff(row, 0).reciprocal()
            return ParallelRow(RationalVector(row, scale), normalize(row, exactBound(row) * scale,
                scale.signum() < 0, discrete = false))
        }

        private fun compactRow(row: LinearRow, constants: IntegerConstants, gcd: Long): ParallelRow {
            val divisor = if (constants.coeff(0) < 0L) -gcd else gcd
            return ParallelRow(LongVector(row, constants, divisor), normalize(row,
                BigFraction.ofLong(constants.bound) * BigFraction.ofLong(divisor).reciprocal(),
                divisor < 0L, discrete = true))
        }

        private fun wideRow(row: LinearRow, constants: IntegralConstants, visit: () -> Unit): ParallelRow {
            var gcd = BIG_ZERO
            for (index in 0 until row.size) {
                visit()
                gcd = gcd.gcd(constants.exactCoeff(index).abs())
                if (gcd == BIG_ONE) break
            }
            val divisor = if (constants.exactCoeff(0).signum() < 0) -gcd else gcd
            return ParallelRow(IntegralVector(row, constants, divisor), normalize(row,
                BigFraction.of(constants.exactBound, divisor), divisor.signum() < 0, discrete = true))
        }

        private fun coalesced(row: LinearRow, visit: () -> Unit): ParallelRow {
            val sums = HashMap<Int, BigFraction>()
            for (index in 0 until row.size) {
                visit()
                val reference = row.ref(index)
                sums[reference] = (sums[reference] ?: BigFraction.ZERO) + exactCoeff(row, index)
            }
            val terms = sums.entries.filter {
                visit()
                !it.value.isZero
            }.sortedBy { refOrder(it.key) }
            if (terms.isEmpty()) return emptyRow(row)
            val discrete = row.constants is IntegralConstants && terms.none { Term.isReal(it.key) }
            val first = terms.first().value
            val divisor = if (discrete) {
                val gcd = terms.fold(BIG_ZERO) { current, term ->
                    visit()
                    current.gcd(term.value.num.abs())
                }
                BigFraction.of(if (first.signum() < 0) -gcd else gcd, BIG_ONE)
            } else first
            val scale = divisor.reciprocal()
            val vector = OwnedVector(terms.map {
                visit()
                it.key to it.value * scale
            })
            return ParallelRow(vector, normalize(row, exactBound(row) * scale, scale.signum() < 0, discrete))
        }

        private fun emptyRow(row: LinearRow): ParallelRow {
            val interval = normalize(row, exactBound(row), flip = false, discrete = false)
            val zero = ParallelSide(BigFraction.ZERO, false)
            val accepted = !interval.intersect(ParallelInterval(zero, zero)).infeasible
            return ParallelRow(OwnedVector(emptyList()), if (accepted) ParallelInterval.UNBOUNDED else {
                ParallelInterval.EMPTY
            })
        }

        private fun normalize(row: LinearRow, bound: BigFraction, flip: Boolean, discrete: Boolean): ParallelInterval {
            val relation = when {
                !flip || row.relation == LinearOp.EQ -> row.relation
                row.relation == LinearOp.LE -> LinearOp.GE
                else -> LinearOp.LE
            }
            if (discrete) {
                if (relation == LinearOp.EQ && bound.den != BIG_ONE) return ParallelInterval.EMPTY
                val strictStep = if (row.strict && bound.den == BIG_ONE) BIG_ONE else BIG_ZERO
                val rounded = when (relation) {
                    LinearOp.GE -> bound.ceilInteger() + strictStep
                    LinearOp.LE -> -bound.negated().ceilInteger() - strictStep
                    else -> bound.num
                }
                return sides(relation, ParallelSide(BigFraction.of(rounded, BIG_ONE), false))
            }
            return sides(relation, ParallelSide(bound, row.strict))
        }

        private fun sides(relation: LinearOp, side: ParallelSide): ParallelInterval = ParallelInterval(
            side.takeIf { relation != LinearOp.LE }, side.takeIf { relation != LinearOp.GE },
        )

        private fun refOrder(ref: Int): Int = if (Term.isReal(ref)) ref else ref or Int.MIN_VALUE

        private fun exactCoeff(row: LinearRow, index: Int): BigFraction = when (val constants = row.constants) {
            is IntegralConstants -> BigFraction.of(constants.exactCoeff(index), BIG_ONE)
            is RealConstants -> checkNotNull(constants.exactCoeff(index))
        }

        private fun exactBound(row: LinearRow): BigFraction = when (val constants = row.constants) {
            is IntegralConstants -> BigFraction.of(constants.exactBound, BIG_ONE)
            is RealConstants -> checkNotNull(BigFraction.ofDouble(constants.bound))
        }
    }
}
