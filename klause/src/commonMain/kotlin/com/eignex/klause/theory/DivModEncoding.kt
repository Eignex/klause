package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.negate
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

internal fun wideDivModLinearFormula(relation: DivMod): LinearEncodingFormula {
    val dividend = checkNotNull(relation.wideDividend)
    val quotient = checkNotNull(relation.wideQuotient)
    val remainder = checkNotNull(relation.wideRemainder)
    val divisor = checkNotNull(relation.constantDivisor)
    fun affine(
        operands: List<Pair<WideAffineInt, BigInt>>,
        op: LinearOp,
        bound: BigInt = BIG_ZERO,
    ): LinearEncodingFormula {
        val terms = LinkedHashMap<Int, BigInt>()
        var constant = BIG_ZERO
        for ((expression, scale) in operands) {
            constant += expression.constant * scale
            for ((variable, coefficient) in expression.coefficients) {
                terms[variable] = (terms[variable] ?: BIG_ZERO) + coefficient * scale
            }
        }
        val expr = EncodingAffineExpression(
            terms.entries.filter { !it.value.isZero() }.map { (v, coeff) ->
                EncodingLinearTerm.source(Term.ofIntVar(v), BigFraction.ofInteger(coeff))
            },
        )
        return LinearEncodingFormula.Comparison(expr, op, BigFraction.ofInteger(bound - constant))
    }
    if (divisor.isZero()) return affine(emptyList(), LinearOp.EQ, BIG_ONE)
    val limit = divisor.abs() - BIG_ONE
    val rows = arrayListOf(
        affine(listOf(dividend to BIG_ONE, quotient to divisor.negate(), remainder to BIG_ONE.negate()), LinearOp.EQ),
        affine(listOf(remainder to BIG_ONE), LinearOp.LE, limit),
    )
    if (relation.convention == DivisionConvention.EUCLIDEAN) {
        rows += affine(listOf(remainder to BIG_ONE), LinearOp.GE)
    } else {
        rows += affine(listOf(remainder to BIG_ONE), LinearOp.GE, limit.negate())
        rows += LinearEncodingFormula.Or(
            listOf(
                LinearEncodingFormula.And(
                    listOf(
                        affine(listOf(dividend to BIG_ONE), LinearOp.GE),
                        affine(listOf(remainder to BIG_ONE), LinearOp.GE),
                    ),
                ),
                LinearEncodingFormula.And(
                    listOf(
                        affine(listOf(dividend to BIG_ONE), LinearOp.LE),
                        affine(listOf(remainder to BIG_ONE), LinearOp.LE),
                    ),
                ),
            ),
        )
    }
    return LinearEncodingFormula.And(rows)
}

internal fun wideDivModPolynomialFormula(
    relation: DivMod,
    integer: (Int) -> PolynomialExpression,
): PolynomialRealFormula {
    fun constant(value: BigInt) = PolynomialExpression.Constant.of(value)
    fun atom(left: PolynomialExpression, op: PolynomialRelation, right: PolynomialExpression = constant(BIG_ZERO)) =
        PolynomialRealFormula.Atom(left, op, right)
    fun WideAffineInt.toPolynomial(): PolynomialExpression {
        val terms = ArrayList<PolynomialExpression>(coefficients.size + 1)
        for ((variable, coefficient) in coefficients) {
            terms += PolynomialExpression.Product(listOf(constant(coefficient), integer(variable)))
        }
        if (!constant.isZero() || terms.isEmpty()) terms += constant(constant)
        return if (terms.size == 1) terms[0] else PolynomialExpression.Sum(terms)
    }
    val divisor = checkNotNull(relation.constantDivisor)
    if (divisor.isZero()) return atom(constant(BIG_ZERO), PolynomialRelation.EQ, constant(BIG_ONE))
    val a = checkNotNull(relation.wideDividend).toPolynomial()
    val b = constant(divisor)
    val q = checkNotNull(relation.wideQuotient).toPolynomial()
    val r = checkNotNull(relation.wideRemainder).toPolynomial()
    val limit = divisor.abs() - BIG_ONE
    val lower = if (relation.convention == DivisionConvention.EUCLIDEAN) BIG_ZERO else limit.negate()
    val conjuncts = arrayListOf<PolynomialRealFormula>(
        atom(
            a,
            PolynomialRelation.EQ,
            PolynomialExpression.Sum(listOf(PolynomialExpression.Product(listOf(b, q)), r)),
        ),
        atom(r, PolynomialRelation.GE, constant(lower)),
        atom(r, PolynomialRelation.LE, constant(limit)),
    )
    if (relation.convention == DivisionConvention.TRUNCATING) {
        conjuncts += PolynomialRealFormula.Or(
            listOf(
                PolynomialRealFormula.And(
                    listOf(atom(a, PolynomialRelation.GE), atom(r, PolynomialRelation.GE)),
                ),
                PolynomialRealFormula.And(
                    listOf(atom(a, PolynomialRelation.LE), atom(r, PolynomialRelation.LE)),
                ),
            ),
        )
    }
    return PolynomialRealFormula.And(conjuncts)
}

internal fun divModLinearFormula(relation: DivMod, divisor: BigInt): LinearEncodingFormula {
    fun row(terms: List<Pair<Int, BigInt>>, op: LinearOp, bound: BigInt = bigIntOf(0)): LinearEncodingFormula =
        LinearEncodingFormula.Comparison(EncodingAffineExpression(terms.map { (v, coefficient) ->
            EncodingLinearTerm.source(Term.ofIntVar(v), BigFraction.ofInteger(coefficient))
        }), op, BigFraction.ofInteger(bound))
    fun unary(v: Int, op: LinearOp, bound: BigInt = bigIntOf(0)) = row(listOf(v to BIG_ONE), op, bound)
    if (divisor.isZero()) return row(emptyList(), LinearOp.EQ, BIG_ONE)
    val remainder = relation.remainder
    val limit = divisor.abs() - BIG_ONE
    val rows = arrayListOf(
        row(listOf(relation.dividend to BIG_ONE, relation.quotient to divisor.negate(),
            remainder to BIG_ONE.negate()), LinearOp.EQ),
        unary(remainder, LinearOp.LE, limit),
    )
    relation.divisor?.let { rows += unary(it, LinearOp.EQ, divisor) }
    if (relation.convention == DivisionConvention.EUCLIDEAN) {
        rows += unary(remainder, LinearOp.GE)
    } else {
        rows += unary(remainder, LinearOp.GE, limit.negate())
        rows += LinearEncodingFormula.Or(listOf(
            LinearEncodingFormula.And(listOf(unary(relation.dividend, LinearOp.GE), unary(remainder, LinearOp.GE))),
            LinearEncodingFormula.And(listOf(unary(relation.dividend, LinearOp.LE), unary(remainder, LinearOp.LE))),
        ))
    }
    return LinearEncodingFormula.And(rows)
}

internal fun divModPolynomialFormula(relation: DivMod, integer: (Int) -> PolynomialExpression): PolynomialRealFormula {
    fun constant(value: Long) = PolynomialExpression.Constant.of(bigIntOf(value))
    fun negate(value: PolynomialExpression) = PolynomialExpression.Product(listOf(constant(-1), value))
    fun atom(left: PolynomialExpression, op: PolynomialRelation, right: PolynomialExpression = constant(0)) =
        PolynomialRealFormula.Atom(left, op, right)
    val a = integer(relation.dividend)
    val b = relation.divisor?.let(integer) ?: PolynomialExpression.Constant.of(checkNotNull(relation.constantDivisor))
    val q = integer(relation.quotient)
    val r = integer(relation.remainder)
    val magnitude = PolynomialRealFormula.Or(listOf(
        PolynomialRealFormula.And(listOf(atom(b, PolynomialRelation.GT), atom(r, PolynomialRelation.LT, b),
            atom(r, PolynomialRelation.GT, negate(b)))),
        PolynomialRealFormula.And(listOf(atom(b, PolynomialRelation.LT), atom(r, PolynomialRelation.GT, b),
            atom(r, PolynomialRelation.LT, negate(b)))),
    ))
    val sign = if (relation.convention == DivisionConvention.EUCLIDEAN) atom(r, PolynomialRelation.GE) else
        PolynomialRealFormula.Or(listOf(
            PolynomialRealFormula.And(listOf(atom(a, PolynomialRelation.GE), atom(r, PolynomialRelation.GE))),
            PolynomialRealFormula.And(listOf(atom(a, PolynomialRelation.LE), atom(r, PolynomialRelation.LE))),
        ))
    return PolynomialRealFormula.And(listOf(atom(a, PolynomialRelation.EQ,
        PolynomialExpression.Sum(listOf(PolynomialExpression.Product(listOf(b, q)), r))), magnitude, sign))
}
