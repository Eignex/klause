package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal class PbAccumulator {
    private val coefficients = LinkedHashMap<Int, BigInt>()
    var budget: ArithmeticLearningBudget? = null
    var onCoefChanged: ((Int, BigInt, BigInt) -> Unit)? = null
    var onCleared: (() -> Unit)? = null
    private var rhs = BIG_ZERO
    // Sum of `-c` over all negative coefficients in `coefficients`, so `positiveDegree()` is O(1).
    private var negativeSum = BIG_ZERO
    // Upper bound on `max |c|` in `coefficients`, so `saturate()` is an O(1) no-op while `maxAbsCoef <= degree`.
    private var maxAbsCoef = BIG_ZERO

    fun forEachVar(action: (Int) -> Unit) {
        for (variable in coefficients.keys) {
            budget?.spend()
            action(variable)
        }
    }

    fun clear() {
        coefficients.clear()
        rhs = BIG_ZERO
        negativeSum = BIG_ZERO
        maxAbsCoef = BIG_ZERO
        onCleared?.invoke()
    }

    fun isEmpty(): Boolean = coefficients.isEmpty()

    fun hasSafeActivity(): Boolean = positiveDegree() > BIG_ZERO

    private fun put(variable: Int, value: BigInt) {
        val old = coefficients[variable] ?: BIG_ZERO
        if (old == value) return
        if (old < BIG_ZERO) negativeSum += old
        if (value == BIG_ZERO) {
            coefficients.remove(variable)
        } else {
            if (old == BIG_ZERO) budget?.spend(bytes = 64)
            coefficients[variable] = value
            if (value < BIG_ZERO) negativeSum -= value
            val absVal = value.abs()
            if (absVal > maxAbsCoef) maxAbsCoef = absVal
        }
        onCoefChanged?.invoke(variable, old, value)
    }

    fun positiveDegree(): BigInt = rhs + negativeSum

    fun conflicting(state: PropagationState): Boolean {
        var available = BIG_ZERO
        for ((variable, coefficient) in coefficients) {
            budget?.scalar(available, coefficient)
            val truth = state.boolValues[variable]
            if (truth == true || (truth == null && coefficient > BIG_ZERO)) available += coefficient
        }
        return available < rhs
    }

    fun coefOf(variable: Int): BigInt = coefficients[variable] ?: BIG_ZERO

    fun loadPb(weights: LongArray, literals: IntArray, geBound: Long): Boolean =
        loadLongPb(weights.size, literals, geBound) { weights[it] }

    fun loadPb(coefficients: LongConstList, literals: IntArray, geBound: Long): Boolean =
        loadLongPb(coefficients.size, literals, geBound) { coefficients.at(it) }

    private inline fun loadLongPb(size: Int, literals: IntArray, geBound: Long, weight: (Int) -> Long): Boolean {
        budget?.spend(work = size.toLong(), bytes = size.toLong() * 40)
        return loadPb(Array(size) { bigIntOf(weight(it)) }, literals, bigIntOf(geBound))
    }

    fun loadPb(weights: Array<BigInt>, literals: IntArray, geBound: BigInt): Boolean {
        clear()
        rhs = geBound
        for (index in literals.indices) {
            val literal = literals[index]
            val weight = weights[index]
            val variable = Lit.variable(literal)
            budget?.scalar(coefOf(variable), weight)
            if (Lit.isPositive(literal)) put(variable, coefOf(variable) + weight) else {
                put(variable, coefOf(variable) - weight)
                budget?.scalar(rhs, weight)
                rhs -= weight
            }
        }
        return true
    }

    fun loadClause(literals: IntArray): Boolean {
        budget?.spend(work = literals.size.toLong(), bytes = literals.size.toLong() * 8)
        return loadPb(Array(literals.size) { BIG_ONE }, literals, BIG_ONE)
    }

    fun addScaled(other: PbAccumulator, mulSelf: Long, mulOther: Long): Boolean =
        addScaled(other, bigIntOf(mulSelf), bigIntOf(mulOther))

    fun addScaled(other: PbAccumulator, mulSelf: BigInt, mulOther: BigInt): Boolean {
        require(mulSelf > BIG_ZERO && mulOther > BIG_ZERO)
        if (mulSelf != BIG_ONE) {
            for ((variable, coefficient) in coefficients) {
                budget?.scalar(coefficient, mulSelf)
                coefficients[variable] = coefficient * mulSelf
            }
            negativeSum *= mulSelf
            maxAbsCoef *= mulSelf
        }
        budget?.scalar(rhs, mulSelf)
        budget?.scalar(other.rhs, mulOther)
        rhs = rhs * mulSelf + other.rhs * mulOther
        for ((variable, coefficient) in other.coefficients) {
            budget?.scalar(coefficient, mulOther)
            val scaled = coefficient * mulOther
            budget?.scalar(coefOf(variable), scaled)
            put(variable, coefOf(variable) + scaled)
        }
        return true
    }

    fun guardedBy(guard: Int) {
        if (guard == Lit.NONE) return
        val degree = positiveDegree()
        if (degree <= BIG_ZERO) return
        val variable = Lit.variable(guard)
        budget?.scalar(coefOf(variable), degree)
        // The inactive guard can pay the complete positive degree, independently of the body.
        if (Lit.isPositive(guard)) {
            put(variable, coefOf(variable) - degree)
            budget?.scalar(rhs, degree)
            rhs -= degree
        } else put(variable, coefOf(variable) + degree)
    }

    fun saturate() {
        val degree = positiveDegree()
        if (degree <= BIG_ZERO || maxAbsCoef <= degree) return
        var negatives = BIG_ZERO
        for ((variable, coefficient) in coefficients) {
            budget?.scalar(coefficient, degree)
            val weight = minOf(coefficient.abs(), degree)
            coefficients[variable] = if (coefficient > BIG_ZERO) weight else -weight
            if (coefficient < BIG_ZERO) negatives += weight
        }
        budget?.scalar(degree, negatives)
        negativeSum = negatives
        maxAbsCoef = degree
        rhs = degree - negatives
    }

    fun normalizeByGcd() {
        var divisor = BIG_ZERO
        for (coefficient in coefficients.values) {
            budget?.scalar(divisor, coefficient)
            divisor = divisor.gcd(coefficient.abs())
            if (divisor == BIG_ONE) return
        }
        if (divisor <= BIG_ONE) return
        val priorDegree = positiveDegree()
        budget?.scalar(priorDegree, divisor)
        val degree = ceilDiv(priorDegree, divisor)
        var negatives = BIG_ZERO
        var peak = BIG_ZERO
        for ((variable, coefficient) in coefficients) {
            budget?.scalar(coefficient, divisor)
            val next = coefficient / divisor
            coefficients[variable] = next
            val absNext = next.abs()
            if (absNext > peak) peak = absNext
            if (next < BIG_ZERO) negatives -= next
        }
        budget?.scalar(degree, negatives)
        negativeSum = negatives
        maxAbsCoef = peak
        rhs = degree - negatives
    }

    // Substitutes every variable [fixedValue] names, keeping the rest; the result holds wherever those values do.
    fun substitute(fixedValue: (Int) -> Boolean?) {
        val iterator = coefficients.iterator()
        while (iterator.hasNext()) {
            val (variable, coefficient) = iterator.next()
            budget?.spend()
            val value = fixedValue(variable) ?: continue
            if (coefficient < BIG_ZERO) negativeSum += coefficient
            if (value) {
                budget?.scalar(rhs, coefficient)
                rhs -= coefficient
            }
            iterator.remove()
            onCoefChanged?.invoke(variable, coefficient, BIG_ZERO)
        }
    }

    fun divideRoundUp(divisor: Long) = divideRoundUp(bigIntOf(divisor))

    fun divideRoundUp(divisor: BigInt) = divideKeeping(Lit.NONE, divisor) { true }

    // Weakens away every literal other than [keepVar] that is not false and whose coefficient [divisor] does not
    // divide, then divides rounding up.
    fun divideKeeping(keepVar: Int, divisor: BigInt, isFalse: (Int) -> Boolean) {
        if (divisor <= BIG_ONE) return
        budget?.spend(work = coefficients.size.toLong(), bytes = coefficients.size.toLong() * 16)
        val variables = coefficients.keys.toIntArray()
        val signed = Array(variables.size) { coefficients.getValue(variables[it]) }
        val weights = Array(variables.size) { signed[it].abs() }
        val degree = divideRoundingUp(weights, positiveDegree(), divisor, budget, span = { BIG_ONE }) { index, _ ->
            val variable = variables[index]
            if (variable == keepVar || isFalse(Lit.make(variable, signed[index] > BIG_ZERO))) BIG_ZERO
            else weights[index]
        }
        var negatives = BIG_ZERO
        var peak = BIG_ZERO
        for (index in variables.indices) {
            val weight = weights[index]
            if (weight == BIG_ZERO) {
                coefficients.remove(variables[index])
                continue
            }
            val negative = signed[index] < BIG_ZERO
            coefficients[variables[index]] = if (negative) -weight else weight
            if (weight > peak) peak = weight
            if (negative) {
                budget?.scalar(negatives, weight)
                negatives += weight
            }
        }
        budget?.scalar(degree, negatives)
        negativeSum = negatives
        maxAbsCoef = peak
        rhs = degree - negatives
    }

    fun materialize(): PbLearned? {
        saturate()
        normalizeByGcd()
        val degree = positiveDegree()
        if (degree <= BIG_ZERO || coefficients.isEmpty()) return null
        budget?.spend(bytes = coefficients.size.toLong() * 12)
        val weights = Array(coefficients.size) { BIG_ZERO }
        val literals = IntArray(coefficients.size)
        var index = 0
        for ((variable, coefficient) in coefficients) {
            budget?.spend()
            weights[index] = coefficient.abs()
            literals[index++] = Lit.make(variable, coefficient > BIG_ZERO)
        }
        return PbLearned(weights, literals, degree)
    }
}

internal class PbLearned(val weights: Array<BigInt>, val literals: IntArray, val degree: BigInt)
