package com.eignex.klause.theory.smt

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// A real number in a model. Two numbers of one model are the same exactly when these are equal.
internal sealed interface SmtModelReal {
    data class Rational(val value: BigFraction) : SmtModelReal

    // A root without a known rational form. Every number has one object, which [SmtModelReals] sees to.
    class Algebraic(val value: AlgebraicReal) : SmtModelReal
}

// The real numbers at one point of a recorded problem, which has a value in every column that some term reads.
// Numbers are compared exactly. A comparison past the limits of the arithmetic throws and leaves the point undecided.
internal class SmtModelReals(private val columns: Array<AlgebraicReal?>, control: ExecutionControl) {
    private val arithmetic = AlgebraicArithmetic(PolynomialArithmetic(control))

    // Zero is the element that a model invents, so a root that is zero has to be found equal to it.
    private val rationals = hashMapOf<BigFraction, SmtModelReal>(
        BigFraction.ZERO to SmtModelReal.Rational(BigFraction.ZERO),
    )
    private val roots = ArrayList<SmtModelReal.Algebraic>()

    fun column(id: Int): AlgebraicReal? = columns[id]

    // The number `constant + Σ coefficient·root`.
    fun sum(constant: BigFraction, terms: List<Pair<BigFraction, AlgebraicReal>>): SmtModelReal {
        if (terms.isEmpty()) return rational(constant)
        var sum = arithmetic.rational(constant)
        for ((coefficient, root) in terms) {
            sum = arithmetic.add(sum, arithmetic.multiply(arithmetic.rational(coefficient), root))
        }
        val value = sum.rational
        return if (value == null) root(sum) else rational(value)
    }

    private fun rational(value: BigFraction): SmtModelReal = rationals.getOrPut(value) {
        roots.firstOrNull { arithmetic.compare(it.value, arithmetic.rational(value)) == 0 }
            ?: SmtModelReal.Rational(value)
    }

    private fun root(value: AlgebraicReal): SmtModelReal {
        for (root in roots) {
            if (arithmetic.compare(value, root.value) == 0) return root
        }
        for ((number, real) in rationals) {
            if (arithmetic.compare(value, arithmetic.rational(number)) == 0) return real
        }
        return SmtModelReal.Algebraic(value).also { roots.add(it) }
    }
}
