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
import com.eignex.klause.model.PbOp
import com.eignex.util.hash.splitmix64
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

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
        val EMPTY = ParallelInterval(ParallelSide(BigFraction.ZERO, true), ParallelSide(BigFraction.ZERO, true))
    }
}

internal interface ParallelOffer {
    val interval: ParallelInterval
    val emptyInterval: Boolean
    val droppable: Boolean
}

internal sealed class ParallelRow(val size: Int, private val indexedHash: Long = 0L) : ParallelOffer {
    private var computedInterval: ParallelInterval? = null
    final override val interval get() = computedInterval ?: normalizeInterval().also { computedInterval = it }
    final override val droppable get() = true
    protected abstract fun normalizeInterval(): ParallelInterval
    abstract fun ref(index: Int): Int
    abstract fun coefficient(index: Int): BigFraction

    protected open fun coefficientHash(index: Int): Long {
        val value = coefficient(index)
        return if (value.den == BIG_ONE && value.num.fitsLong()) value.num.toLongExact() else value.hashCode().toLong()
    }

    fun hash(visit: () -> Unit): Long {
        if (indexedHash != 0L) return indexedHash
        var hash = splitmix64(size.toLong())
        for (index in 0 until size) {
            visit()
            hash = hashTerm(hash, ref(index), coefficientHash(index))
        }
        return hash
    }

    fun matches(other: ParallelRow, visit: () -> Unit): Boolean {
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
                lowerStrict = lower.strict, upperStrict = upper.strict, preserveLpSides = true)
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

    private class LongVector(
        val row: LinearRow,
        val constants: IntegerConstants,
        val divisor: Long,
        indexedHash: Long,
    ) : ParallelRow(row.size, indexedHash) {
        override fun ref(index: Int): Int = row.ref(index)
        fun longCoeff(index: Int): Long = when (divisor) {
            1L -> constants.coeff(index)
            -1L -> -constants.coeff(index)
            else -> constants.coeff(index) / divisor
        }
        override fun coefficient(index: Int): BigFraction = BigFraction.ofLong(longCoeff(index))
        override fun coefficientHash(index: Int): Long = longCoeff(index)
        override val emptyInterval get() = row.relation == LinearOp.EQ && constants.bound % divisor != 0L
        override fun normalizeInterval() = compactInterval(row, constants.bound, divisor)
    }

    private class IntegralVector(val row: LinearRow, val constants: IntegralConstants, val divisor: BigInt) :
        ParallelRow(row.size) {
        override fun ref(index: Int): Int = row.ref(index)
        override fun coefficient(index: Int): BigFraction =
            BigFraction.of(constants.exactCoeff(index) / divisor, BIG_ONE)
        override val emptyInterval get() = row.relation == LinearOp.EQ && interval.infeasible
        override fun normalizeInterval() = normalize(row, BigFraction.of(constants.exactBound, divisor),
            divisor.signum() < 0, discrete = true)
    }

    private class RationalVector(val row: LinearRow, val scale: BigFraction) : ParallelRow(row.size) {
        override fun ref(index: Int): Int = row.ref(index)
        override fun coefficient(index: Int): BigFraction = exactCoeff(row, index) * scale
        override val emptyInterval get() = row.relation == LinearOp.EQ && row.strict
        override fun normalizeInterval() = normalize(row, exactBound(row) * scale, scale.signum() < 0, discrete = false)
    }

    private class OwnedVector(
        private val terms: List<Pair<Int, BigFraction>>,
        private val normalized: ParallelInterval,
    ) : ParallelRow(terms.size) {
        override fun ref(index: Int): Int = terms[index].first
        override fun coefficient(index: Int): BigFraction = terms[index].second
        override val emptyInterval get() = normalized.infeasible
        override fun normalizeInterval() = normalized
    }

    companion object {
        fun of(row: LinearRow, visit: () -> Unit): ParallelRow? {
            if (row.activator != LinearRow.ALWAYS || row.relation == LinearOp.NE) return null
            val constants = row.constants
            if (row.size == 0) return emptyRow(row)
            var previous = 0
            var discrete = true
            var gcd = 0L
            var compact = constants is IntegerConstants
            val first = if (constants is IntegerConstants) constants.coeff(0) else 0L
            val hashInScan = first == 1L || first == -1L
            var hash = if (hashInScan) splitmix64(row.size.toLong()) else 0L
            for (index in 0 until row.size) {
                visit()
                val reference = row.ref(index)
                val order = refOrder(reference)
                if (index > 0 && order <= previous) return coalesced(row, visit)
                previous = order
                if (Term.isReal(reference)) discrete = false
                if (constants is IntegerConstants) {
                    val coefficient = constants.coeff(index)
                    if (coefficient == 0L) return coalesced(row, visit)
                    if (coefficient == Long.MIN_VALUE) compact = false
                    if (compact && gcd != 1L) gcd = gcdMagnitude(gcd, coefficient).toLong()
                    if (hashInScan) hash = hashTerm(hash, reference, if (first < 0L) -coefficient else coefficient)
                } else if (exactCoeff(row, index).isZero) {
                    return coalesced(row, visit)
                }
            }
            if (discrete && constants is IntegralConstants) {
                return if (compact && constants is IntegerConstants) {
                    LongVector(row, constants, if (first < 0L) -gcd else gcd, hash)
                } else {
                    wideRow(row, constants, visit)
                }
            }
            return RationalVector(row, exactCoeff(row, 0).reciprocal())
        }

        private fun compactInterval(row: LinearRow, bound: Long, divisor: Long): ParallelInterval {
            val flip = divisor < 0L
            val relation = orientedRelation(row.relation, flip)
            return if (!row.strict && (!flip || bound != Long.MIN_VALUE)) {
                val gcd = if (flip) -divisor else divisor
                val oriented = if (flip) -bound else bound
                val quotient = oriented / gcd
                val remainder = oriented % gcd
                val rounded = when {
                    remainder > 0 && relation == LinearOp.GE -> quotient + 1
                    remainder < 0 && relation == LinearOp.LE -> quotient - 1
                    else -> quotient
                }
                if (remainder != 0L && relation == LinearOp.EQ) ParallelInterval.EMPTY else
                    sides(relation, ParallelSide(BigFraction.ofLong(rounded), false))
            } else {
                val exactBound = BigFraction.ofLong(bound) * BigFraction.ofLong(divisor).reciprocal()
                normalize(row, exactBound, flip, discrete = true)
            }
        }

        private fun wideRow(row: LinearRow, constants: IntegralConstants, visit: () -> Unit): ParallelRow {
            var gcd = BIG_ZERO
            for (index in 0 until row.size) {
                visit()
                gcd = gcd.gcd(constants.exactCoeff(index).abs())
                if (gcd == BIG_ONE) break
            }
            val divisor = if (constants.exactCoeff(0).signum() < 0) -gcd else gcd
            return IntegralVector(row, constants, divisor)
        }

        private fun coalesced(row: LinearRow, visit: () -> Unit): ParallelRow? {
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
            val coefficients = terms.map {
                visit()
                it.key to it.value * scale
            }
            return OwnedVector(coefficients, normalize(row, exactBound(row) * scale, scale.signum() < 0, discrete))
        }

        private fun emptyRow(row: LinearRow): ParallelRow? {
            val interval = normalize(row, exactBound(row), flip = false, discrete = false)
            val zero = ParallelSide(BigFraction.ZERO, false)
            if (interval.intersect(ParallelInterval(zero, zero)).infeasible) {
                return OwnedVector(emptyList(), ParallelInterval.EMPTY)
            }
            // A true constant row has no coefficient direction. Its authored form can still have exact duplicates.
            return null
        }

        private fun normalize(row: LinearRow, bound: BigFraction, flip: Boolean, discrete: Boolean): ParallelInterval {
            val relation = orientedRelation(row.relation, flip)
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

        private fun orientedRelation(relation: LinearOp, flip: Boolean): LinearOp = when {
            !flip || relation == LinearOp.EQ -> relation
            relation == LinearOp.LE -> LinearOp.GE
            else -> LinearOp.LE
        }

        private fun refOrder(ref: Int): Int = if (Term.isReal(ref)) ref else ref or Int.MIN_VALUE

        private fun hashTerm(hash: Long, reference: Int, coefficient: Long): Long =
            splitmix64(hash xor reference.toLong() xor splitmix64(coefficient))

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
