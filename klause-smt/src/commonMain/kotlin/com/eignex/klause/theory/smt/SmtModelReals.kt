package com.eignex.klause.theory.smt

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRealArithmeticSession
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// A real number in a model. Two numbers of one model are the same exactly when these are equal, except for two that
// their comparison left undecided, which count as different.
@InternalKlauseApi
sealed interface SmtModelReal {
    @InternalKlauseApi
    data class Rational(val value: BigFraction) : SmtModelReal

    // A number without a known rational form. Every number has one object, which [SmtModelReals] sees to.
    @InternalKlauseApi
    class Irrational(val value: ExactRealValue) : SmtModelReal
}

@InternalKlauseApi
fun smtExactRealArithmetic(cancellation: ExecutionControl): ExactRealArithmeticSession = ExactRealArithmetic(
    TranscendentalArithmetic(cancellation),
    AlgebraicArithmetic(PolynomialArithmetic(cancellation)),
)

// The real numbers at one point of a recorded problem, which has a value in every column that some term reads.
// Numbers are compared exactly. A comparison past the limits of the arithmetic throws and leaves the point undecided.
// Taking undecided numbers for different can only withhold a model: the check of the source compares them again
// wherever the source does.
@InternalKlauseApi
class SmtModelReals(private val columns: Array<ExactRealValue?>, control: ExecutionControl) {
    private val arithmetic = smtExactRealArithmetic(control)

    // Zero is the element that a model invents, so a number that is zero has to be found equal to it.
    private val rationals = hashMapOf<BigFraction, SmtModelReal>(
        BigFraction.ZERO to SmtModelReal.Rational(BigFraction.ZERO),
    )
    private val irrationals = ArrayList<SmtModelReal.Irrational>()

    fun column(id: Int): ExactRealValue? = columns[id]

    // The number `constant + Σ coefficient·value`.
    fun sum(constant: BigFraction, terms: List<Pair<BigFraction, ExactRealValue>>): SmtModelReal {
        if (terms.isEmpty()) return rational(constant)
        val summands = terms.mapTo(arrayListOf(arithmetic.rational(constant))) { (coefficient, value) ->
            arithmetic.multiply(listOf(arithmetic.rational(coefficient), value))
        }
        val sum = arithmetic.add(summands)
        val value = sum.rational
        return if (value == null) irrational(sum) else rational(value)
    }

    private fun rational(value: BigFraction): SmtModelReal = rationals.getOrPut(value) {
        irrationals.firstOrNull { arithmetic.compare(it.value, arithmetic.rational(value)) == 0 }
            ?: SmtModelReal.Rational(value)
    }

    private fun irrational(value: ExactRealValue): SmtModelReal {
        for (number in irrationals) {
            if (arithmetic.compare(value, number.value) == 0) return number
        }
        for ((number, real) in rationals) {
            if (arithmetic.compare(value, arithmetic.rational(number)) == 0) return real
        }
        return SmtModelReal.Irrational(value).also { irrationals.add(it) }
    }
}
