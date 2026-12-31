package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalDistinct
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
class FunctionSourceLowering(
    private val numeric: PolynomialRealLowering,
    private val originalNumericCount: Int,
    private val originalBoolCount: Int,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    private sealed interface Definition {
        data class Function(val function: ExactRealFunction, val argument: PolynomialExpression) : Definition
        data class Conditional(val value: PolynomialConditional) : Definition
        data object Pi : Definition
    }
    private class BooleanConditional(
        val condition: PolynomialRealFormula,
        val whenTrue: PolynomialRealFormula,
        val whenFalse: PolynomialRealFormula,
    )
    private val definitions = HashMap<Int, Definition>()
    private val booleanDefinitions = HashMap<Int, BooleanConditional>()
    private val auxiliaryReals = HashMap<Int, SourceRealId>()
    val boolCount: Int get() = originalBoolCount + booleanDefinitions.size
    val auxiliaryCount: Int get() = auxiliaryReals.size
    val hasFunctions: Boolean get() = definitions.values.any { it is Definition.Function || it === Definition.Pi }

    fun function(function: ExactRealFunction, argument: PolynomialExpression): PolynomialExpression {
        cancellation.polynomialSourceCheckpoint(1)
        val variable = numeric.opaqueReal()
        definitions[variable.id.index] = Definition.Function(function, argument)
        return variable
    }

    fun pi(): PolynomialExpression {
        cancellation.polynomialSourceCheckpoint(1)
        val variable = numeric.opaqueReal()
        definitions[variable.id.index] = Definition.Pi
        return variable
    }

    fun capture(conditional: PolynomialConditional) {
        definitions[conditional.coordinate] = Definition.Conditional(conditional)
    }

    fun auxiliaryReal(): PolynomialExpression.Variable {
        val variable = numeric.opaqueReal()
        auxiliaryReals[variable.id.index] = SourceRealId(originalNumericCount + auxiliaryCount)
        return variable
    }

    fun conditional(
        condition: PolynomialRealFormula,
        whenTrue: PolynomialRealFormula,
        whenFalse: PolynomialRealFormula,
    ): PolynomialRealFormula {
        if (condition is PolynomialRealFormula.Constant) return if (condition.value) whenTrue else whenFalse
        cancellation.polynomialSourceCheckpoint(1)
        val id = boolCount
        if (id == Int.MAX_VALUE) throw PolynomialSourceInterrupted()
        booleanDefinitions[id] = BooleanConditional(condition, whenTrue, whenFalse)
        return PolynomialRealFormula.BooleanVariable(SourceBoolId(id))
    }

    fun requiresDomainCheck(source: Any): Boolean {
        val pending = ArrayDeque<Any>()
        val visited = HashSet<Any>()
        pending.addLast(source)
        while (pending.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            val node = pending.removeLast()
            if (!visited.add(node)) continue
            if (node is PolynomialExpression.Variable) {
                val definition = definitions[node.id.index]
                if (definition is Definition.Function && definition.function == ExactRealFunction.LOG) return true
            }
            pending.addAll(children(node))
        }
        return false
    }

    fun formula(source: PolynomialRealFormula): TranscendentalFormula =
        Lowered(source).formulas.getValue(source)

    fun expression(source: PolynomialExpression): TranscendentalExpression =
        Lowered(source).expressions.getValue(source)

    private inner class Lowered(source: Any) {
        val expressions = HashMap<PolynomialExpression, TranscendentalExpression>()
        val formulas = HashMap<PolynomialRealFormula, TranscendentalFormula>()

        private fun known(node: Any): Boolean = when (node) {
            is PolynomialExpression -> node in expressions
            is PolynomialRealFormula -> node in formulas
            else -> error("invalid source node")
        }

        init {
            val pending = ArrayDeque<Any>()
            pending.addLast(source)
            while (pending.isNotEmpty()) {
                cancellation.polynomialSourceCheckpoint(1)
                val node = pending.removeLast()
                if (known(node)) continue
                val missing = children(node).filterNot(::known)
                if (missing.isNotEmpty()) {
                    pending.addLast(node)
                    pending.addAll(missing.asReversed())
                } else when (node) {
                    is PolynomialExpression -> expressions[node] = expression(node)
                    is PolynomialRealFormula -> formulas[node] = boolean(node)
                }
            }
        }

        private fun expression(node: PolynomialExpression): TranscendentalExpression = when (node) {
            is PolynomialExpression.Constant -> TranscendentalExpression.Constant(node)
            is PolynomialExpression.Variable -> when (val definition = definitions[node.id.index]) {
                is Definition.Function -> TranscendentalExpression.Function(
                    definition.function, expressions.getValue(definition.argument),
                )
                is Definition.Conditional -> TranscendentalExpression.Conditional(
                    formulas.getValue(definition.value.condition),
                    expressions.getValue(definition.value.whenTrue), expressions.getValue(definition.value.whenFalse),
                )
                Definition.Pi -> TranscendentalExpression.Pi
                null -> {
                    val coordinate = auxiliaryReals[node.id.index] ?: node.id.also {
                        require(it.index < originalNumericCount) { "missing original function source coordinate" }
                    }
                    TranscendentalExpression.Variable(coordinate)
                }
            }
            is PolynomialExpression.Sum -> TranscendentalExpression.Sum(node.operands.map(expressions::getValue))
            is PolynomialExpression.Product ->
                TranscendentalExpression.Product(node.operands.map(expressions::getValue))
            is PolynomialExpression.Power ->
                TranscendentalExpression.Power(expressions.getValue(node.base), node.exponent)
        }

        private fun boolean(node: PolynomialRealFormula): TranscendentalFormula = when (node) {
            is PolynomialRealFormula.Constant -> TranscendentalFormula.Constant(node.value)
            is PolynomialRealFormula.BooleanVariable -> booleanDefinitions[node.id.index]?.let {
                TranscendentalFormula.Conditional(
                    formulas.getValue(it.condition), formulas.getValue(it.whenTrue), formulas.getValue(it.whenFalse),
                )
            } ?: run {
                require(node.id.index < originalBoolCount) { "missing original function Boolean coordinate" }
                TranscendentalFormula.BooleanVariable(node.id)
            }
            is PolynomialRealFormula.Atom -> TranscendentalFormula.Atom(
                expressions.getValue(node.left), node.relation, expressions.getValue(node.right),
            )
            is PolynomialDistinct -> TranscendentalDistinct(node.operands.map(expressions::getValue))
            is PolynomialSelection -> TranscendentalFormula.Atom(
                expressions.getValue(PolynomialExpression.Variable(node.result)),
                com.eignex.klause.ir.PolynomialRelation.EQ,
                TranscendentalExpression.Conditional(formulas.getValue(node.condition),
                    expressions.getValue(node.whenTrue), expressions.getValue(node.whenFalse)),
            )
            is PolynomialRealFormula.Not -> TranscendentalFormula.Not(formulas.getValue(node.operand))
            is PolynomialRealFormula.And -> TranscendentalFormula.And(node.operands.map(formulas::getValue))
            is PolynomialRealFormula.Or -> TranscendentalFormula.Or(node.operands.map(formulas::getValue))
        }
    }

    private fun children(node: Any): List<Any> = when (node) {
        is PolynomialExpression.Variable -> when (val definition = definitions[node.id.index]) {
            is Definition.Function -> listOf(definition.argument)
            is Definition.Conditional -> listOf(
                definition.value.condition, definition.value.whenTrue, definition.value.whenFalse,
            )
            else -> emptyList()
        }
        is PolynomialExpression -> node.children()
        is PolynomialRealFormula.BooleanVariable -> booleanDefinitions[node.id.index]?.let {
            listOf(it.condition, it.whenTrue, it.whenFalse)
        } ?: emptyList()
        is PolynomialDistinct -> node.expressionChildren()
        is PolynomialRealFormula.Atom -> node.expressionChildren()
        is PolynomialSelection -> listOf(
            PolynomialExpression.Variable(node.result), node.condition, node.whenTrue, node.whenFalse,
        )
        is PolynomialRealFormula -> node.children()
        else -> emptyList()
    }
}
