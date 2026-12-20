package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalDistinct
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.negate
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.transcendentalDistinctEncoding
import com.eignex.util.numbers.BigFraction

internal class TranscendentalRelaxationModel(
    firstAuxiliary: Int,
    private val arithmetic: ExactRealArithmetic,
) {
    private val numeric = arithmetic.transcendental
    private val minusOne = constant(BigFraction.MINUS_ONE)
    private val conditions = ArrayList<PolynomialRealFormula>()
    private val fixed = HashMap<SourceRealId, PolynomialExpression.Constant>()
    private lateinit var fixedAlgebraicArguments: Lazy<FixedAlgebraicArguments>
    private val applications = ArrayList<TranscendentalApplication>()
    private val functionValues = HashMap<Triple<TranscendentalFunction, PolynomialExpression, PolynomialRealFormula>,
        PolynomialExpression.Variable>()
    private var next = firstAuxiliary
    private val pi by lazy(LazyThreadSafetyMode.NONE) { fresh().also { range(it, numeric.pi(8)) } }
    val numericCount: Int get() = next
    val functions: List<TranscendentalApplication> get() = applications

    fun formula(source: TranscendentalFormula, substituteRationalEqualities: Boolean = false): PolynomialRealFormula {
        if (substituteRationalEqualities) {
            for (equality in source.requiredEqualities(numeric::step)) {
                bind(equality.left, equality.right)
                bind(equality.right, equality.left)
            }
        }
        fixedAlgebraicArguments = lazy(LazyThreadSafetyMode.NONE) {
            FixedAlgebraicArguments(source, fixed, arithmetic.algebraic.arithmetic)
        }
        val result = boolean(source, PolynomialRealFormula.Constant(true))
        return and(listOf(result) + conditions)
    }

    private fun bind(target: TranscendentalExpression, source: TranscendentalExpression) {
        val variable = target as? TranscendentalExpression.Variable ?: return
        val value = (source as? TranscendentalExpression.Constant)?.value ?: return
        if (variable.id in fixed) return
        fixed[variable.id] = value
        // The original column remains pinned for candidate reconstruction.
        conditions += relation(PolynomialExpression.Variable(variable.id), PolynomialRelation.EQ, value)
    }

    private fun enforce(guard: PolynomialRealFormula, consequence: PolynomialRealFormula) {
        conditions.add(or(listOf(not(guard), consequence)))
    }

    private fun fresh(): PolynomialExpression.Variable {
        numeric.step()
        if (next == Int.MAX_VALUE) throw TranscendentalResourceLimit()
        return PolynomialExpression.Variable(SourceRealId(next++))
    }

    private fun boolean(source: TranscendentalFormula, guard: PolynomialRealFormula): PolynomialRealFormula {
        numeric.step()
        return when (source) {
            is TranscendentalFormula.Constant -> PolynomialRealFormula.Constant(source.value)
            is TranscendentalFormula.BooleanVariable -> PolynomialRealFormula.BooleanVariable(source.id)
            is TranscendentalFormula.Atom -> atom(source, guard)
            is TranscendentalDistinct -> boolean(transcendentalDistinctEncoding(source, numeric::step), guard)
            is TranscendentalFormula.Not -> not(boolean(source.operand, guard))
            is TranscendentalFormula.And -> and(source.operands.map { boolean(it, guard) })
            is TranscendentalFormula.Or -> or(source.operands.map { boolean(it, guard) })
            is TranscendentalFormula.Conditional -> {
                val condition = boolean(source.condition, guard)
                val first = boolean(source.whenTrue, and(listOf(guard, condition)))
                val second = boolean(source.whenFalse, and(listOf(guard, not(condition))))
                or(listOf(and(listOf(condition, first)), and(listOf(not(condition), second))))
            }
        }
    }

    private fun atom(source: TranscendentalFormula.Atom, guard: PolynomialRealFormula): PolynomialRealFormula {
        var reduced = source
        var applications = reduced.comparedApplications()
        // Logistic is total and increasing, so its ordered argument can expose another function comparison.
        while (applications?.function == TranscendentalFunction.LOGISTIC) {
            numeric.step()
            reduced = reduced.copy(left = applications.left, right = applications.right)
            applications = reduced.comparedApplications()
        }
        if (applications?.ordered == true) {
            val first = expression(applications.left, guard)
            val second = expression(applications.right, guard)
            for (bound in applications.function.argumentDomain(first) + applications.function.argumentDomain(second)) {
                enforce(guard, bound)
            }
            return comparison(first, reduced.relation, second)
        }
        if (applications != null &&
            (applications.left is TranscendentalExpression.ExactValue ||
                applications.right is TranscendentalExpression.ExactValue)
        ) {
            val shared = fixedAlgebraicArguments.value.shared(applications.left, applications.right)
            if (shared != null) {
                val value = functionValue(applications.function, expression(shared, guard), guard)
                return comparison(value, reduced.relation, value)
            }
        }
        return comparison(expression(reduced.left, guard), reduced.relation, expression(reduced.right, guard))
    }

    private fun comparison(
        left: PolynomialExpression,
        op: PolynomialRelation,
        right: PolynomialExpression,
    ): PolynomialRealFormula = when (op) {
        PolynomialRelation.EQ -> and(listOf(relation(left, PolynomialRelation.LE, right),
            relation(left, PolynomialRelation.GE, right)))
        PolynomialRelation.NE -> or(listOf(relation(left, PolynomialRelation.LT, right),
            relation(left, PolynomialRelation.GT, right)))
        else -> relation(left, op, right)
    }

    private fun expression(source: TranscendentalExpression, guard: PolynomialRealFormula): PolynomialExpression {
        numeric.step()
        return when (source) {
            is TranscendentalExpression.ExactValue -> fresh().also {
                range(it, arithmetic.enclose(source.value, 8))
            }
            is TranscendentalExpression.Constant -> source.value
            is TranscendentalExpression.Variable -> fixed[source.id] ?: PolynomialExpression.Variable(source.id)
            TranscendentalExpression.Pi -> pi
            is TranscendentalExpression.Sum -> PolynomialExpression.Sum(source.operands.map { expression(it, guard) })
            is TranscendentalExpression.Product ->
                PolynomialExpression.Product(source.operands.map { expression(it, guard) })
            is TranscendentalExpression.Power -> PolynomialExpression.Power(expression(source.base, guard),
                source.exponent)
            is TranscendentalExpression.Function -> if (source.argument is TranscendentalExpression.Function) {
                functionChain(source, guard)
            } else {
                functionValue(source.function, expression(source.argument, guard), guard)
            }
            is TranscendentalExpression.Conditional -> {
                val condition = boolean(source.condition, guard)
                val firstGuard = and(listOf(guard, condition))
                val secondGuard = and(listOf(guard, not(condition)))
                val first = expression(source.whenTrue, firstGuard)
                val second = expression(source.whenFalse, secondGuard)
                fresh().also { value ->
                    enforce(firstGuard, relation(value, PolynomialRelation.EQ, first))
                    enforce(secondGuard, relation(value, PolynomialRelation.EQ, second))
                }
            }
        }
    }

    // Walk nested applications iteratively so a deep expression does not consume the call stack.
    private fun functionChain(
        source: TranscendentalExpression.Function,
        guard: PolynomialRealFormula,
    ): PolynomialExpression.Variable {
        var argument = source.argument
        val nestedFunctions = ArrayList<TranscendentalFunction>()
        while (argument is TranscendentalExpression.Function) {
            numeric.step()
            nestedFunctions.add(argument.function)
            argument = argument.argument
        }
        var value = expression(argument, guard)
        for (index in nestedFunctions.lastIndex downTo 0) {
            value = functionValue(nestedFunctions[index], value, guard)
        }
        return functionValue(source.function, value, guard)
    }

    private fun range(value: PolynomialExpression, enclosure: RationalEnclosure) {
        conditions.add(relation(value, PolynomialRelation.GE, constant(enclosure.lower)))
        conditions.add(relation(value, PolynomialRelation.LE, constant(enclosure.upper)))
    }

    private fun functionValue(
        kind: TranscendentalFunction,
        argument: PolynomialExpression,
        guard: PolynomialRealFormula,
    ): PolynomialExpression.Variable {
        val input = if (kind == TranscendentalFunction.EXP &&
            argument is PolynomialExpression.Product && argument.operandCount == 2
        ) {
            val (factor, operand) = argument.operands
            // A fixed coordinate can leave the same negation in either literal or product form.
            if (factor == minusOne && operand is PolynomialExpression.Constant) negate(operand) else argument
        } else argument
        return functionValues.getOrPut(Triple(kind, input, guard)) { function(kind, input, guard) }
    }

    private fun function(
        kind: TranscendentalFunction,
        argument: PolynomialExpression,
        guard: PolynomialRealFormula,
    ): PolynomialExpression.Variable {
        // A private column lets even a nonlinear argument receive scoped LP bounds.
        val input = argument as? PolynomialExpression.Variable ?: fresh().also {
            conditions += relation(it, PolynomialRelation.EQ, argument)
        }
        val value = fresh()
        for (bound in kind.argumentDomain(input)) enforce(guard, bound)
        when (kind) {
            TranscendentalFunction.EXP -> conditions.add(
                relation(value, PolynomialRelation.GT, constant(BigFraction.ZERO)),
            )
            TranscendentalFunction.LOG -> Unit
            TranscendentalFunction.SIN, TranscendentalFunction.COS -> range(value, RationalEnclosure.UNIT)
            TranscendentalFunction.ATAN, TranscendentalFunction.ASIN -> {
                val magnitude = BigFraction.ofLong(2L)
                range(value, RationalEnclosure(magnitude.negated(), magnitude))
            }
            TranscendentalFunction.ACOS -> range(value, RationalEnclosure(BigFraction.ZERO, BigFraction.ofLong(4L)))
            TranscendentalFunction.LOGISTIC -> {
                conditions += relation(value, PolynomialRelation.GT, constant(BigFraction.ZERO))
                conditions += relation(value, PolynomialRelation.LT, constant(BigFraction.ONE))
                val negated = PolynomialExpression.Product(listOf(minusOne, argument))
                val decay = functionValue(TranscendentalFunction.EXP, negated, guard)
                val one = constant(BigFraction.ONE)
                val denominator = PolynomialExpression.Sum(listOf(one, decay))
                // Share the exponential column with source applications of exp(-x).
                val scaled = PolynomialExpression.Product(listOf(denominator, value))
                enforce(guard, relation(scaled, PolynomialRelation.EQ, one))
            }
        }
        applications += TranscendentalApplication(kind, input.id.index, value.id.index,
            guard == PolynomialRealFormula.Constant(true))
        return value
    }
}

internal fun TranscendentalFunction.argumentDomain(argument: PolynomialExpression): List<PolynomialRealFormula> =
    when (this) {
        TranscendentalFunction.LOG -> listOf(relation(argument, PolynomialRelation.GT, constant(BigFraction.ZERO)))
        TranscendentalFunction.ASIN, TranscendentalFunction.ACOS -> listOf(
            relation(argument, PolynomialRelation.GE, constant(BigFraction.MINUS_ONE)),
            relation(argument, PolynomialRelation.LE, constant(BigFraction.ONE)),
        )
        TranscendentalFunction.EXP, TranscendentalFunction.SIN,
        TranscendentalFunction.COS, TranscendentalFunction.ATAN, TranscendentalFunction.LOGISTIC,
        -> emptyList()
    }

internal class ComparedTranscendentalApplications(
    val function: TranscendentalFunction,
    val left: TranscendentalExpression,
    val right: TranscendentalExpression,
) {
    val ordered: Boolean get() = when (function) {
        TranscendentalFunction.EXP, TranscendentalFunction.LOG, TranscendentalFunction.ATAN,
        TranscendentalFunction.ASIN, TranscendentalFunction.ACOS, TranscendentalFunction.LOGISTIC,
        -> true
        TranscendentalFunction.SIN, TranscendentalFunction.COS -> false
    }
}

internal fun TranscendentalFormula.Atom.comparedApplications(): ComparedTranscendentalApplications? {
    val left = left as? TranscendentalExpression.Function ?: return null
    val right = right as? TranscendentalExpression.Function ?: return null
    if (left.function != right.function) return null
    return if (left.function == TranscendentalFunction.ACOS) {
        ComparedTranscendentalApplications(left.function, right.argument, left.argument)
    } else ComparedTranscendentalApplications(left.function, left.argument, right.argument)
}

internal data class TranscendentalApplication(
    val function: TranscendentalFunction,
    val argument: Int,
    val result: Int,
    val requiresDefinedness: Boolean,
)
