package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.definedOrNull
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.TranscendentalDistinct
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.IdentityKey
import com.eignex.util.numbers.BigFraction

internal fun repairTranscendentalCandidate(
    formula: TranscendentalFormula,
    coordinates: List<ExactRealValue>,
    bools: BooleanArray,
    arithmetic: ExactRealArithmetic,
    auxiliaryStart: Int? = null,
): List<ExactRealValue> {
    val equalities = formula.requiredEqualities(arithmetic.transcendental::step)
    val values = coordinates.toMutableList()
    repeat(coordinates.size + 1) {
        for (equality in equalities) {
            arithmetic.transcendental.step()
            for ((target, expression) in listOf(equality.left to equality.right, equality.right to equality.left)) {
                val variable = when (target) {
                    is TranscendentalExpression.Variable -> target
                    is TranscendentalExpression.Function -> target.argument as? TranscendentalExpression.Variable
                    else -> null
                }
                if (variable == null) {
                    if (auxiliaryStart != null) {
                        repairAuxiliary(target, expression, auxiliaryStart, values, bools, arithmetic)
                    }
                    continue
                }
                if (references(expression, variable.id.index, arithmetic)) continue
                val proposal = definedOrNull {
                    val desired = TranscendentalSourceCheck(arithmetic, values, bools).evaluate(expression)
                    if (target is TranscendentalExpression.Variable) desired
                    else inverse((target as TranscendentalExpression.Function).function, desired, arithmetic)
                }
                if (proposal != null) values[variable.id.index] = proposal
            }
        }
    }
    return values.toList()
}

// Required links can restore private coordinates after an endpoint changes their inputs.
private fun repairAuxiliary(
    target: TranscendentalExpression,
    expression: TranscendentalExpression,
    auxiliaryStart: Int,
    values: MutableList<ExactRealValue>,
    bools: BooleanArray,
    arithmetic: ExactRealArithmetic,
) {
    val factors = (target as? TranscendentalExpression.Product)?.operands
    // Quotient lowering puts the result after the divisor.
    val variable = when (target) {
        is TranscendentalExpression.Power -> target.base.takeIf { target.exponent == 2 }
        is TranscendentalExpression.Product -> factors?.takeIf { it.size == 2 }?.last()
        else -> null
    } as? TranscendentalExpression.Variable ?: return
    val id = variable.id.index
    if (id < auxiliaryStart || references(expression, id, arithmetic)) return
    val divisor = factors?.first()
    if (divisor != null && references(divisor, id, arithmetic)) return
    val check = TranscendentalSourceCheck(arithmetic, values, bools)
    val proposal = definedOrNull {
        val desired = check.evaluate(expression)
        if (divisor == null) {
            desired.algebraic?.let(arithmetic.algebraic::principalRoot)?.let(arithmetic::scalar)
        } else {
            val denominator = check.evaluate(divisor).algebraic ?: return
            if (arithmetic.algebraic.sign(denominator) == 0) return
            val reciprocal = arithmetic.scalar(arithmetic.algebraic.reciprocal(denominator))
            arithmetic.multiply(listOf(desired, reciprocal))
        }
    }
    if (proposal != null) values[id] = proposal
}

internal fun TranscendentalFormula.requiredEqualities(step: () -> Unit): List<TranscendentalFormula.Atom> =
    requiredAtoms(step) { it.relation == PolynomialRelation.EQ }

internal fun TranscendentalFormula.requiredAtoms(
    step: () -> Unit,
    accept: (TranscendentalFormula.Atom) -> Boolean,
): List<TranscendentalFormula.Atom> {
    val atoms = ArrayList<TranscendentalFormula.Atom>()
    val pending = ArrayDeque<TranscendentalFormula>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        step()
        when (val node = pending.removeLast()) {
            is TranscendentalFormula.And -> pending.addAll(node.operands)
            is TranscendentalFormula.Atom -> if (accept(node)) atoms.add(node)
            else -> Unit
        }
    }
    return atoms
}

private fun references(expression: TranscendentalExpression, id: Int, arithmetic: ExactRealArithmetic): Boolean {
    visitTranscendental(expression, arithmetic.transcendental::step) { node ->
        if (node is TranscendentalExpression.Variable && node.id.index == id) return true
    }
    return false
}

// The Booleans that the formula or expression [root] reads.
internal fun readBooleans(root: Any): Set<Int> = buildSet {
    visitTranscendental(root, {}) { node ->
        if (node is TranscendentalFormula.BooleanVariable) add(node.id.index)
    }
}

// Visits every formula and expression below [root] once.
internal inline fun visitTranscendental(root: Any, step: () -> Unit, visit: (Any) -> Unit) {
    val pending = ArrayDeque<Any>()
    val visited = HashSet<IdentityKey>()
    pending.addLast(root)
    while (pending.isNotEmpty()) {
        step()
        val node = pending.removeLast()
        if (!visited.add(IdentityKey(node))) continue
        visit(node)
        when (node) {
            is TranscendentalExpression.Function -> pending.addLast(node.argument)
            is TranscendentalExpression.Sum -> pending.addAll(node.operands)
            is TranscendentalExpression.Product -> pending.addAll(node.operands)
            is TranscendentalExpression.Power -> pending.addLast(node.base)
            is TranscendentalExpression.Conditional ->
                pending.addAll(listOf(node.condition, node.whenTrue, node.whenFalse))
            is TranscendentalFormula.Atom -> pending.addAll(listOf(node.left, node.right))
            is TranscendentalDistinct -> pending.addAll(node.operands)
            is TranscendentalFormula.And -> pending.addAll(node.operands)
            is TranscendentalFormula.Or -> pending.addAll(node.operands)
            is TranscendentalFormula.Not -> pending.addLast(node.operand)
            is TranscendentalFormula.Conditional ->
                pending.addAll(listOf(node.condition, node.whenTrue, node.whenFalse))
            else -> Unit
        }
    }
}

internal fun inverse(
    function: TranscendentalFunction,
    desired: ExactRealValue,
    arithmetic: ExactRealArithmetic,
): ExactRealValue? = when (function) {
    TranscendentalFunction.EXP -> arithmetic.function(ExactRealFunction.LOG, desired)
    TranscendentalFunction.LOG -> arithmetic.function(ExactRealFunction.EXP, desired)
    TranscendentalFunction.ATAN -> desired.takeIf { it.rational?.isZero == true }
    TranscendentalFunction.ASIN -> arithmetic.function(ExactRealFunction.SIN, desired)
    TranscendentalFunction.ACOS -> arithmetic.function(ExactRealFunction.COS, desired)
    TranscendentalFunction.LOGISTIC -> {
        val application = desired.expression as? ExactRealExpression.Function
        if (application?.function == ExactRealFunction.LOGISTIC) ExactRealValue(application.argument)
        else desired.rational?.let(arithmetic::logisticArgument)
    }
    TranscendentalFunction.SIN, TranscendentalFunction.COS -> {
        val rational = desired.rational
        val zero = BigFraction.ZERO
        val one = BigFraction.ONE
        val minusOne = BigFraction.MINUS_ONE
        val multiple = if (function == TranscendentalFunction.SIN) {
            when (rational) {
                zero -> zero
                one -> one * BigFraction.ofLong(2).reciprocal()
                minusOne -> minusOne * BigFraction.ofLong(2).reciprocal()
                else -> null
            }
        } else when (rational) {
            zero -> one * BigFraction.ofLong(2).reciprocal()
            one -> zero
            minusOne -> one
            else -> null
        }
        multiple?.let { arithmetic.multiply(listOf(arithmetic.rational(it), arithmetic.pi())) }
    }
}
