package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.ArithmeticInterrupted
import com.eignex.klause.arithmetic.ArithmeticResourceLimit
import com.eignex.klause.arithmetic.real.definedOrNull
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.signum

internal fun smtIntegerLiteral(number: BigInt): SExpr =
    if (number.signum() < 0) smtForm("-", SExpr.Atom(number.toString().drop(1))) else SExpr.Atom(number.toString())

internal class SmtArithmeticConstants(private val control: ExecutionControl) {
    private val arithmetic = smtExactArithmetic(control)

    fun knownRational(expression: SExpr): BigFraction? = try {
        rational(expression)
    } catch (_: TranscendentalResourceLimit) {
        null
    } catch (_: ArithmeticInterrupted) {
        throw PolynomialSourceInterrupted()
    }

    fun rational(expression: SExpr): BigFraction? =
        smtRationalTerm(expression, arithmetic.transcendental, control::polynomialSourceCheckpoint) { text ->
            control.polynomialSourceCheckpoint(text.length.toLong())
            when (text) {
                "0" -> BigFraction.ZERO
                "1" -> BigFraction.ONE
                else -> smtDecimalValue(text, arithmetic.transcendental, control::polynomialSourceCheckpoint)
            }
        }

    fun literal(value: BigFraction): SExpr =
        if (value.isInteger) smtIntegerLiteral(value.num)
        else smtForm("/", smtIntegerLiteral(value.num), smtIntegerLiteral(value.den))

    fun fold(operator: String, arguments: List<SExpr>): SExpr? = try {
        definedOrNull { foldExact(operator, arguments) }
    } catch (_: ArithmeticResourceLimit) {
        null
    } catch (_: ArithmeticInterrupted) {
        throw PolynomialSourceInterrupted()
    }

    private fun foldExact(operator: String, arguments: List<SExpr>): SExpr? {
        if (operator == "not") return boolean(arguments.single())?.let { SExpr.Atom((!it).toString()) }
        if (operator == "ite") return boolean(arguments[0])?.let { arguments[if (it) 1 else 2] }
        val numbers = arguments.map(::rational)
        if (operator in setOf("to_int", "is_int") && numbers.single() == null) {
            val exact = closedReal(arguments.single()) ?: return null
            for (terms in listOf(4, 8, 16, 32)) {
                val enclosure = arithmetic.enclose(exact, terms)
                val lower = enclosure.lower.floorInteger()
                val upper = enclosure.upper.floorInteger()
                if (lower == upper) return if (operator == "to_int") literal(BigFraction.ofInteger(lower))
                else if (arithmetic.compare(exact, arithmetic.rational(BigFraction.ofInteger(lower)),
                        maximumTerms = terms) == 0)
                    SExpr.Atom("true") else if (enclosure.lower > BigFraction.ofInteger(lower))
                    SExpr.Atom("false")
                else null
            }
            return null
        }
        if (numbers.any { it == null }) return null
        val values = numbers.filterNotNull()
        return when (operator) {
            "+" -> literal(values.fold(BigFraction.ZERO, arithmetic.transcendental::add))
            "*" -> literal(values.fold(BigFraction.ONE, arithmetic.transcendental::multiply))
            "-" -> literal(
                if (values.size == 1) values.single().negated()
                else values.drop(1).fold(values.first()) { value, term ->
                    arithmetic.transcendental.add(value, term.negated())
                }
            )
            "to_real" -> literal(values.single())
            "to_int" -> literal(BigFraction.ofInteger(values.single().floorInteger()))
            "is_int" -> SExpr.Atom(values.single().isInteger.toString())
            else -> null
        }
    }

    private fun closedReal(root: SExpr): ExactRealValue? {
        val work = ArrayDeque<Pair<SExpr, Boolean>>()
        val values = ArrayDeque<ExactRealValue>()
        work.addLast(root to false)
        while (work.isNotEmpty()) {
            control.polynomialSourceCheckpoint(1)
            val (node, combine) = work.removeLast()
            val number = rational(node)
            if (number != null) {
                values.addLast(arithmetic.rational(number))
                continue
            }
            val list = node as? SExpr.SList ?: return null
            val head = list.headText ?: return null
            if (head !in setOf("exp", "log", "sin", "cos", "+", "-", "*")) return null
            if (!combine) {
                work.addLast(node to true)
                list.items.drop(1).asReversed().forEach { work.addLast(it to false) }
            } else {
                val args = List(list.items.size - 1) { values.removeLast() }.reversed()
                values.addLast(when (head) {
                    "+" -> arithmetic.add(args)
                    "*" -> arithmetic.multiply(args)
                    "-" -> if (args.size == 1) arithmetic.negate(args.single()) else
                        arithmetic.add(listOf(args.first()) + args.drop(1).map(arithmetic::negate))
                    else -> arithmetic.function(ExactRealFunction.valueOf(head.uppercase()), args.single())
                })
            }
        }
        return values.single()
    }

    private fun boolean(expression: SExpr): Boolean? = (expression as? SExpr.Atom)?.text?.let {
        when (it) {
            "true" -> true
            "false" -> false
            else -> null
        }
    }
}
