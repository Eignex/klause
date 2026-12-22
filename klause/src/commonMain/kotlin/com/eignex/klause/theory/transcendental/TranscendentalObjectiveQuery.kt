package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealFunction
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.RealDomainInvalid
import com.eignex.klause.arithmetic.real.inverseCircularZeroArgument
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.util.numbers.BigFraction
import com.eignex.util.runtime.identityHash

internal class TranscendentalObjectiveQuery(
    private val expression: TranscendentalExpression,
    private val sense: ObjectiveSense,
    val incumbent: TranscendentalWitness?,
) {
    private val cutoff = incumbent?.let { requireNotNull(it.objectiveValue) }

    val hasNonrationalCutoff: Boolean get() = cutoff?.let { it.rational == null } == true

    fun order(source: TranscendentalProblem): TranscendentalExpression? =
        source.objectiveOrder?.takeIf { expression === source.objective }

    fun cutoffFormula(source: TranscendentalProblem, arithmetic: ExactRealArithmetic): TranscendentalFormula.Atom? {
        val value = cutoff ?: return null
        val step = arithmetic.transcendental::step
        val rational = value.rational
        val relation = if (sense == ObjectiveSense.MINIMIZE) PolynomialRelation.LT else PolynomialRelation.GT
        val order = order(source)
        if (order != null) {
            val check = requireNotNull(incumbent).sourceCheck(arithmetic)
            evaluate(check, order)?.let {
                return TranscendentalFormula.Atom(order, relation, it.expression.closedExpression(step))
            }
        }
        if (rational == null) {
            return TranscendentalFormula.Atom(exposedObjective(source.formula, step), relation,
                value.expression.closedExpression(step))
        }
        if (rational.signum() >= 0 && rational < BigFraction.ONE) {
            val application = exposedObjective(source.formula, step) as? TranscendentalExpression.Function
            if (application != null) {
                val ordered = when {
                    application.function == TranscendentalFunction.LOGISTIC ->
                        arithmetic.logisticArgument(rational)?.expression?.closedExpression(step)?.let {
                            application.copy(argument = it)
                        }
                    rational.isZero -> application.zeroCutoff()
                    else -> null
                }
                if (ordered != null) return TranscendentalFormula.Atom(application, relation, ordered)
            }
        }
        return TranscendentalFormula.Atom(expression, relation,
            TranscendentalExpression.Constant(PolynomialExpression.Constant.of(rational.num, rational.den)))
    }

    // Keep an ordered function comparison in the proof even when the incumbent publishes rational zero.
    private fun TranscendentalExpression.Function.zeroCutoff(): TranscendentalExpression.Function? {
        val input = function.exactFunction.inverseCircularZeroArgument ?: return null
        val constant = PolynomialExpression.Constant.of(input.num, input.den)
        return copy(argument = TranscendentalExpression.Constant(constant))
    }

    private fun exposedObjective(source: TranscendentalFormula, step: () -> Unit): TranscendentalExpression {
        if (expression !is TranscendentalExpression.Variable) return expression
        val definitions = HashMap<SourceRealId, MutableList<TranscendentalExpression>>()
        fun bind(target: TranscendentalExpression, value: TranscendentalExpression) {
            if (target is TranscendentalExpression.Variable) definitions.getOrPut(target.id, ::ArrayList).add(value)
        }
        for (equality in source.requiredEqualities(step)) {
            bind(equality.left, equality.right)
            bind(equality.right, equality.left)
        }
        val visited = HashSet<SourceRealId>()
        val pending = ArrayDeque<TranscendentalExpression>()
        pending.addLast(expression)
        while (pending.isNotEmpty()) {
            step()
            val current = pending.removeFirst()
            if (current is TranscendentalExpression.ExactValue) return current.value.expression.closedExpression(step)
            if (current !is TranscendentalExpression.Variable) return current
            if (visited.add(current.id)) definitions[current.id]?.let(pending::addAll)
        }
        return expression
    }

    fun checkedValue(check: TranscendentalSourceCheck, arithmetic: ExactRealArithmetic): ExactRealValue? {
        val value = evaluate(check, expression) ?: return null
        if (cutoff == null) return value
        val comparison = arithmetic.compare(value, cutoff) ?: return null
        return value.takeIf { if (sense == ObjectiveSense.MINIMIZE) comparison < 0 else comparison > 0 }
    }

    private fun evaluate(check: TranscendentalSourceCheck, value: TranscendentalExpression): ExactRealValue? = try {
        check.evaluate(value)
    } catch (_: RealDomainInvalid) {
        null
    } catch (_: RealCertificationUnavailable) {
        null
    }

    companion object {
        const val INTERPOLATION_STEPS = 8
    }
}

// Keep the checked value's structure so the relaxation can share applications and reduce monotone comparisons.
private fun ExactRealExpression.closedExpression(step: () -> Unit): TranscendentalExpression {
    val pending = ArrayDeque<Pair<ExactRealExpression, Boolean>>()
    val values = HashMap<TranscendentalNodeIdentity, TranscendentalExpression>()
    fun converted(node: ExactRealExpression) = values.getValue(TranscendentalNodeIdentity(node))
    pending.addLast(this to false)
    while (pending.isNotEmpty()) {
        step()
        val (node, ready) = pending.removeLast()
        val key = TranscendentalNodeIdentity(node)
        if (key in values) continue
        val children = when (node) {
            is ExactRealExpression.Function -> listOf(node.argument)
            is ExactRealExpression.Sum -> node.operands
            is ExactRealExpression.Product -> node.operands
            is ExactRealExpression.Power -> listOf(node.base)
            else -> emptyList()
        }
        if (!ready && children.isNotEmpty()) {
            pending.addLast(node to true)
            for (child in children.asReversed()) pending.addLast(child to false)
            continue
        }
        values[key] = when (node) {
            is ExactRealExpression.Algebraic -> node.value.rational?.let {
                TranscendentalExpression.Constant(PolynomialExpression.Constant.of(it.num, it.den))
            } ?: TranscendentalExpression.ExactValue(ExactRealValue(node))
            is ExactRealExpression.Root -> TranscendentalExpression.ExactValue(ExactRealValue(node, certified = false))
            ExactRealExpression.Pi -> TranscendentalExpression.Pi
            is ExactRealExpression.Function -> TranscendentalExpression.Function(
                node.function.sourceFunction(), converted(node.argument),
            )
            is ExactRealExpression.Sum -> TranscendentalExpression.Sum(children.map(::converted))
            is ExactRealExpression.Product -> TranscendentalExpression.Product(children.map(::converted))
            is ExactRealExpression.Power -> TranscendentalExpression.Power(converted(node.base), node.exponent)
        }
    }
    return converted(this)
}

// Node hashing must not traverse shared subexpressions outside the work meter.
internal class TranscendentalNodeIdentity(private val node: Any) {
    override fun hashCode(): Int = identityHash(node)
    override fun equals(other: Any?): Boolean = other is TranscendentalNodeIdentity && node === other.node
}

private fun ExactRealFunction.sourceFunction(): TranscendentalFunction = when (this) {
    ExactRealFunction.EXP -> TranscendentalFunction.EXP
    ExactRealFunction.LOG -> TranscendentalFunction.LOG
    ExactRealFunction.SIN -> TranscendentalFunction.SIN
    ExactRealFunction.COS -> TranscendentalFunction.COS
    ExactRealFunction.ATAN -> TranscendentalFunction.ATAN
    ExactRealFunction.ASIN -> TranscendentalFunction.ASIN
    ExactRealFunction.ACOS -> TranscendentalFunction.ACOS
    ExactRealFunction.LOGISTIC -> TranscendentalFunction.LOGISTIC
}
