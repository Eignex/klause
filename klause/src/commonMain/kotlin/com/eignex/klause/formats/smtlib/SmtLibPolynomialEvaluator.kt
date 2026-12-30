package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lowering.FunctionSourceLowering
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.equivalent
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.negate
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.power
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.rational
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.sum
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.remainderOf as bigRemainder

internal sealed interface PolynomialValue {
    data class Boolean(val formula: PolynomialRealFormula) : PolynomialValue {
        companion object {
            fun variable(index: Int): Boolean = Boolean(PolynomialRealFormula.BooleanVariable(SourceBoolId(index)))
        }
    }
    data class Real(val expression: PolynomialExpression, val integer: kotlin.Boolean = false) : PolynomialValue {
        companion object {
            fun variable(index: Int, integer: kotlin.Boolean = false): Real =
                Real(PolynomialExpression.Variable(SourceRealId(index)), integer)
        }
    }
}

internal fun PolynomialValue.boolean(): PolynomialRealFormula =
    (this as? PolynomialValue.Boolean)?.formula ?: smtUnsupported("polynomial Boolean operand expected")

private fun PolynomialValue.integral(): Boolean = (this as? PolynomialValue.Real)?.integer == true

private fun PolynomialValue.real(): PolynomialExpression =
    (this as? PolynomialValue.Real)?.expression ?: smtUnsupported("polynomial real operand expected")

internal class SmtLibPolynomialEvaluator(
    bindings: SmtBindings<PolynomialValue, Sort>,
    private val lowering: PolynomialRealLowering,
    private val validateOnly: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
    private val functions: FunctionSourceLowering? = null,
) : SmtTermWalk<PolynomialValue, Sort>(cancellation, bindings, stepUnits = 0) {
    var hasNonlinearTerms = false
        private set

    override fun literal(node: SExpr.Atom): PolynomialValue? = polynomialLiteral(node.text, cancellation)?.let {
        PolynomialValue.Real(constant(it), integer = '.' !in node.text)
    }

    override fun unbound(node: SExpr.Atom): PolynomialValue = when {
        node.text == "true" || node.text == "false" ->
            PolynomialValue.Boolean(PolynomialRealFormula.Constant(node.text == "true"))
        node.text == "pi" && functions != null -> PolynomialValue.Real(functions.pi())
        else -> smtUnsupported("unknown polynomial symbol '${node.text}'")
    }

    override fun application(node: SExpr.SList) {
        val head = node.polynomialHead()
        val arguments = node.items.drop(1)
        val shadowed = lookup(head) != null
        val macro = if (shadowed) null else visible(head)?.macro
        if (macro != null) return if (arguments.isEmpty()) callNullary(macro) else call(macro, arguments)
        if (shadowed && head in setOf("exp", "log", "sin", "cos", "pi")) {
            smtUnsupported("a numeric binding cannot be invoked as a function")
        }
        validateOperator(node)
        withOperands(arguments) { push(combine(node, it)) }
    }

    override fun callKey(value: PolynomialValue): Any = when (value) {
        is PolynomialValue.Boolean -> when (value.formula) {
            is PolynomialRealFormula.Constant, is PolynomialRealFormula.BooleanVariable -> value
            else -> IdentityKey(value.formula)
        }
        is PolynomialValue.Real -> when (value.expression) {
            is PolynomialExpression.Constant, is PolynomialExpression.Variable -> value
            else -> IdentityKey(value.expression) to value.integer
        }
    }

    override val retainsDomains: Boolean get() = functions != null

    override fun retain(value: PolynomialValue, arguments: List<PolynomialValue>): PolynomialValue {
        val capture = functions ?: return value
        val domains = arguments.mapNotNull { argument ->
            val source = when (argument) {
                is PolynomialValue.Real -> argument.expression
                is PolynomialValue.Boolean -> argument.formula
            }
            if (!capture.requiresDomainCheck(source)) null else when (argument) {
                is PolynomialValue.Real -> relation(argument.expression, PolynomialRelation.EQ, argument.expression)
                is PolynomialValue.Boolean -> disjunction(listOf(argument.formula, not(argument.formula)))
            }
        }
        if (domains.isEmpty()) return value
        return when (value) {
            is PolynomialValue.Boolean -> PolynomialValue.Boolean(conjunction(listOf(value.formula) + domains))
            is PolynomialValue.Real -> PolynomialValue.Real(
                lowering.conditional(conjunction(domains), value.expression, value.expression), value.integer,
            )
        }
    }

    private fun combine(node: SExpr.SList, args: List<PolynomialValue>): PolynomialValue {
        return when (node.polynomialHead()) {
            "+" -> PolynomialValue.Real(sum(args.map { it.real() }, cancellation), args.all { it.integral() })
            "-" -> PolynomialValue.Real(
                if (args.size == 1) negate(args.single().real(), cancellation)
                else sum(
                    listOf(args.first().real()) + args.drop(1).map { negate(it.real(), cancellation) }, cancellation,
                ),
                args.all { it.integral() },
            )
            "*" -> {
                val terms = args.map { it.real() }
                if (terms.count { rational(it) == null } >= 2) hasNonlinearTerms = true
                PolynomialValue.Real(product(terms, cancellation), args.all { it.integral() })
            }
            "/" -> {
                var value = args.first().real()
                for (argument in args.drop(1)) {
                    val divisor = rational(argument.real())
                    if (divisor == null) {
                        if (validateOnly) continue
                        smtUnsupported("nonconstant polynomial divisor")
                    }
                    if (divisor.isZero) smtUnsupported("zero polynomial divisor")
                    value = product(listOf(value, constant(divisor.reciprocal())), cancellation)
                }
                PolynomialValue.Real(value)
            }
            "^" -> {
                val base = args[0].real()
                val value = rational(args[1].real())
                if (value == null) {
                    if (validateOnly) return PolynomialValue.Real(base, args[0].integral())
                    smtUnsupported("polynomial power requires a constant exponent")
                }
                if (!value.isInteger || value.signum() < 0) {
                    smtUnsupported("polynomial power requires a nonnegative integer exponent")
                }
                val directExponent = value.toLongExactOrNull()?.takeIf { it <= Int.MAX_VALUE }?.toInt()
                if ((directExponent == null || directExponent >= 2) && rational(base) == null) hasNonlinearTerms = true
                val expression = if (directExponent != null) {
                    if (functions == null) power(base, directExponent, cancellation)
                    else PolynomialExpression.Power(base, directExponent)
                } else {
                    widePower(base, value.num)
                }
                PolynomialValue.Real(expression, args[0].integral())
            }
            "exp", "log", "sin", "cos" -> {
                val capture = functions ?: smtUnsupported("real functions require source-preserving admission")
                val function = TranscendentalFunction.valueOf(node.polynomialHead().uppercase())
                PolynomialValue.Real(capture.function(function, args.single().real()))
            }
            "pi" -> PolynomialValue.Real(
                (functions ?: smtUnsupported("pi requires source-preserving admission")).pi(),
            )
            "to_real" -> {
                if (!args.single().integral()) smtUnsupported("to_real requires an integer operand")
                PolynomialValue.Real(args.single().real())
            }
            "and" -> PolynomialValue.Boolean(conjunction(args.map { it.boolean() }))
            "or" -> PolynomialValue.Boolean(disjunction(args.map { it.boolean() }))
            "not" -> PolynomialValue.Boolean(not(args.single().boolean()))
            "xor" -> PolynomialValue.Boolean(
                args.map { it.boolean() }.reduce { left, right -> not(equivalence(left, right)) },
            )
            "=>" -> PolynomialValue.Boolean(
                args.map { it.boolean() }.reduceRight { left, right -> disjunction(listOf(not(left), right)) },
            )
            "ite" -> {
                val condition = args[0].boolean()
                if (args[1] is PolynomialValue.Boolean) {
                    PolynomialValue.Boolean(
                        functions?.conditional(condition, args[1].boolean(), args[2].boolean())
                            ?: PolynomialRealLowering.conditional(condition, args[1].boolean(), args[2].boolean()),
                    )
                } else {
                    PolynomialValue.Real(
                        lowering.conditional(condition, args[1].real(), args[2].real()),
                        args[1].integral() && args[2].integral(),
                    )
                }
            }
            "=", "distinct", "<", "<=", ">", ">=" -> PolynomialValue.Boolean(comparison(node.polynomialHead(), args))
            else -> smtUnsupported("unsupported polynomial operator '${node.polynomialHead()}'")
        }
    }

    private fun widePower(base: PolynomialExpression, exponent: BigInt): PolynomialExpression {
        var remaining = exponent
        var factor = base
        val factors = ArrayList<PolynomialExpression>()
        while (remaining > BIG_ZERO) {
            cancellation.polynomialSourceCheckpoint(1)
            if (remaining.bigRemainder(BIG_TWO) == BIG_ONE) factors.add(factor)
            remaining = remaining shr 1
            if (remaining > BIG_ZERO) factor = PolynomialExpression.Power(factor, 2)
        }
        return if (factors.size == 1) factors.single() else PolynomialExpression.Product(factors)
    }

    private fun comparison(head: String, args: List<PolynomialValue>): PolynomialRealFormula {
        if (head == "distinct" && args.any { it is PolynomialValue.Boolean } &&
            args.any { it !is PolynomialValue.Boolean }
        ) smtUnsupported("distinct requires operands of the same sort")
        if (head == "distinct") return PolynomialDistinct(args.map { value ->
            cancellation.polynomialSourceCheckpoint(1)
            when (value) {
                is PolynomialValue.Real -> value.expression
                is PolynomialValue.Boolean -> lowering.conditional(value.formula,
                    constant(BigFraction.ONE), constant(BigFraction.ZERO))
            }
        })
        val pairs = (0 until args.size - 1).map { it to it + 1 }
        val op = when (head) {
            "=" -> PolynomialRelation.EQ
            "distinct" -> PolynomialRelation.NE
            "<" -> PolynomialRelation.LT
            "<=" -> PolynomialRelation.LE
            ">" -> PolynomialRelation.GT
            ">=" -> PolynomialRelation.GE
            else -> error("unreachable")
        }
        return conjunction(pairs.map { (left, right) ->
            if (args[left] is PolynomialValue.Boolean) {
                val equality = equivalence(args[left].boolean(), args[right].boolean())
                when (op) {
                    PolynomialRelation.EQ -> equality
                    PolynomialRelation.NE -> not(equality)
                    else -> smtUnsupported("ordered polynomial comparison requires real operands")
                }
            } else relation(args[left].real(), op, args[right].real())
        })
    }

    private fun validateOperator(node: SExpr.SList) {
        when (val head = node.polynomialHead()) {
            "not", "to_real" -> node.polynomialSize(2)
            "exp", "log", "sin", "cos" -> {
                if (functions == null) smtUnsupported("real functions require source-preserving admission")
                node.polynomialSize(2)
            }
            "pi" -> {
                if (functions == null) smtUnsupported("pi requires source-preserving admission")
                node.polynomialSize(1)
            }
            "ite" -> node.polynomialSize(4)
            "^" -> node.polynomialSize(3)
            "+", "*", "and", "or" -> Unit
            "-" -> if (node.items.size < 2) smtUnsupported("polynomial subtraction requires an operand")
            "/", "xor", "=>", "=", "distinct", "<", "<=", ">", ">=" -> {
                if (node.items.size < 3) smtUnsupported("polynomial operator '$head' requires at least two operands")
            }
            else -> smtUnsupported("unsupported polynomial operator '$head'")
        }
    }

    private fun conjunction(values: List<PolynomialRealFormula>): PolynomialRealFormula =
        if (functions == null) and(values) else PolynomialRealFormula.And(values)

    private fun disjunction(values: List<PolynomialRealFormula>): PolynomialRealFormula =
        if (functions == null) or(values) else PolynomialRealFormula.Or(values)

    private fun equivalence(left: PolynomialRealFormula, right: PolynomialRealFormula): PolynomialRealFormula =
        if (functions == null) equivalent(left, right) else conjunction(listOf(
            disjunction(listOf(not(left), right)), disjunction(listOf(left, not(right))),
        ))

    override fun coerce(value: PolynomialValue, sort: Sort): PolynomialValue {
        when (sort) {
            Sort.BOOL -> value.boolean()
            Sort.REAL -> return PolynomialValue.Real(value.real())
            Sort.INT -> if (!value.integral()) smtUnsupported("polynomial integer operand expected")
        }
        return value
    }
}

private fun polynomialLiteral(text: String, cancellation: ExecutionControl): BigFraction? {
    val parts = text.split('.')
    if (parts.size !in 1..2 || parts.any { it.isEmpty() || it.any { digit -> digit !in '0'..'9' } }) return null
    cancellation.polynomialSourceCheckpoint()
    val numerator = parseBigInt(parts.joinToString(""))
    cancellation.polynomialSourceCheckpoint()
    val denominator = if (parts.size == 1) BIG_ONE else {
        val scale = power(constant(BigFraction.ofLong(10)), parts[1].length, cancellation)
        rational(scale)!!.num
    }
    return BigFraction.of(numerator, denominator).also { cancellation.polynomialSourceCheckpoint() }
}
