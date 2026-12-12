package com.eignex.klause.formats.nl

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.lowering.PolynomialQuadraticLifting
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.liftLogicalSource
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.withLinearDistinct
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class NlNumericalPolynomialSource(
    private val source: LinearSourceProblem,
    definitions: Map<Int, NlNumericalExpression>,
    bodies: Map<Int, NlNumericalExpression>,
    complementaryRows: Map<Int, NlComplementarity>,
    logicalRows: List<NlNumericalLogicalRow>,
    private val objective: NlNumericalExpression?,
) : SourceSemanticsOwner {
    private val definitions = definitions.toMap()
    private val bodies = bodies.toMap()
    private val complementaryRows = complementaryRows.toMap()
    private val logicalRows = logicalRows.toList()
    override val semantics get() = source.semantics

    fun capture(stop: ExecutionControl): QuadraticSourceProblem? = try {
        stop.polynomialSourceCheckpoint()
        val graph = QuadraticSourceBuilder(source)
        val lifting = PolynomialQuadraticLifting(graph, stop)
        val declared = source.variableValues.size
        val captured = HashMap<Int, Int>()
        var hasSelections = false
        fun capture(expression: PolynomialExpression): PolynomialQuadraticLifting.Affine =
            lifting.capture(expression) { if (it < declared) it else captured.getValue(it) }
        fun isRealColumn(column: Int) = column >= declared || !source.variableValues[column].integer
        fun captureDefinitions(definitions: List<NlNumericalDefinition>) {
            for (definition in definitions) {
                stop.polynomialSourceCheckpoint(1L)
                captured.getOrPut(definition.id) {
                    when (definition) {
                        is NlNumericalDefinition.Quotient -> {
                            val numerator = capture(definition.numerator)
                            val denominator = lifting.coordinate(capture(definition.denominator))
                            val reciprocal = lifting.variable(graph.reciprocal(denominator))
                            lifting.coordinate(lifting.multiply(numerator, reciprocal))
                        }

                        is NlNumericalDefinition.Extremum -> {
                            val operands = definition.operands.map { lifting.coordinate(capture(it)) }
                            graph.extremum(operands, definition.maximum)
                        }

                        is NlNumericalDefinition.Selection -> {
                            hasSelections = true
                            val condition = listOf(definition.condition).liftLogicalSource(
                                ::capture, ::isRealColumn, stop,
                            ).single().withLinearDistinct(stop)
                            graph.selection(condition, lifting.coordinate(capture(definition.whenTrue)),
                                lifting.coordinate(capture(definition.whenFalse)))
                        }
                    }
                }
            }
        }
        fun captureNumber(
            number: NlNumericalExpression,
            terms: List<LinearSourceTerm> = emptyList(),
        ): PolynomialQuadraticLifting.Affine {
            captureDefinitions(number.definitions)
            return capture(combineNlTerms(number.expression, terms))
        }
        for ((id, definition) in definitions) captured[id] = lifting.coordinate(captureNumber(definition))
        val extensions = ArrayList<LinearSourceExtension>()
        for (row in logicalRows) captureDefinitions(row.definitions)
        extensions += logicalRows.map { it.formula }.liftLogicalSource(::capture, ::isRealColumn, stop)
        val rows = source.rowValues.mapIndexed { index, row ->
            stop.polynomialSourceCheckpoint(1L + row.termValues.size)
            val body = bodies[index]
            val complementarity = complementaryRows[index]
            if (complementarity != null) {
                val value = if (body != null) captureNumber(body, row.termValues)
                else capture(combineNlTerms(constant(BigFraction.ZERO), row.termValues))
                val variable = source.variableValues[complementarity.column]
                extensions += LinearSourceExtension.Complementarity(complementarity.column, lifting.coordinate(value),
                    variable.lower, variable.upper)
                return@mapIndexed LinearSourceRow(emptyList())
            }
            if (row.lower == null && row.upper == null) return@mapIndexed row
            if (body == null) return@mapIndexed row
            val value = captureNumber(body, row.termValues)
            LinearSourceRow(value.terms(stop), row.lower?.subtract(value.constant), row.upper?.subtract(value.constant))
        }
        val cost = source.objective?.let { affine ->
            val value = if (objective != null) captureNumber(objective, affine.termValues)
            else capture(combineNlTerms(constant(BigFraction.ZERO), affine.termValues))
            LinearSourceObjective(value.terms(stop), value.constant.semantic(), affine.sense)
        }
        val linkedExtensions = if (!hasSelections) extensions else extensions.map {
            if (it is LinearSourceExtension.Logical) it.withLinearDistinct(stop) else it
        }
        val lifted = graph.finish(rows, cost, extensions = linkedExtensions)
        if (lifted.definitions.isEmpty()) QuadraticSourceProblem(lifted.linearized, lifted.linearized, emptyList())
        else lifted
    } catch (_: PolynomialSourceInterrupted) {
        null
    }
}

internal data class NlNumericalExpression(
    val expression: PolynomialExpression,
    val definitions: List<NlNumericalDefinition>,
)

internal data class NlNumericalLogicalRow(
    val formula: PolynomialRealFormula,
    val definitions: List<NlNumericalDefinition>,
)

internal sealed interface NlNumericalDefinition {
    val id: Int
    val operands: List<PolynomialExpression>

    data class Quotient(
        override val id: Int,
        val numerator: PolynomialExpression,
        val denominator: PolynomialExpression,
    ) : NlNumericalDefinition {
        override val operands: List<PolynomialExpression> get() = listOf(numerator, denominator)
    }

    data class Extremum(
        override val id: Int,
        override val operands: List<PolynomialExpression>,
        val maximum: Boolean,
    ) : NlNumericalDefinition

    data class Selection(
        override val id: Int,
        val condition: PolynomialRealFormula,
        val whenTrue: PolynomialExpression,
        val whenFalse: PolynomialExpression,
    ) : NlNumericalDefinition {
        override val operands: List<PolynomialExpression> get() = listOf(whenTrue, whenFalse)
    }
}

private fun SemanticRational.subtract(value: BigFraction): SemanticRational =
    (BigFraction.of(numerator, denominator) - value).semantic()

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)
