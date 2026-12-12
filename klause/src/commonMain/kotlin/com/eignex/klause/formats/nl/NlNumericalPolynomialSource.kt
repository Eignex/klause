package com.eignex.klause.formats.nl

import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.lowering.PolynomialQuadraticLifting
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class NlNumericalPolynomialSource(
    private val source: LinearSourceProblem,
    definitions: Map<Int, PolynomialExpression>,
    bodies: Map<Int, PolynomialExpression>,
    private val objective: PolynomialExpression?,
) : SourceSemanticsOwner {
    private val definitions = definitions.toMap()
    private val bodies = bodies.toMap()
    override val semantics get() = source.semantics

    fun capture(stop: ExecutionControl): QuadraticSourceProblem? = try {
        stop.polynomialSourceCheckpoint()
        val graph = QuadraticSourceBuilder(source)
        val lifting = PolynomialQuadraticLifting(graph, stop)
        val declared = source.variableValues.size
        val common = HashMap<Int, Int>()
        fun capture(expression: PolynomialExpression): PolynomialQuadraticLifting.Affine =
            lifting.capture(expression) { if (it < declared) it else common.getValue(it) }
        for ((id, definition) in definitions) common[id] = lifting.coordinate(capture(definition))
        val rows = source.rowValues.mapIndexed { index, row ->
            stop.polynomialSourceCheckpoint(1L + row.termValues.size)
            if (row.lower == null && row.upper == null) return@mapIndexed row
            val body = bodies[index] ?: return@mapIndexed row
            val value = capture(combineNlTerms(body, row.termValues))
            LinearSourceRow(value.terms(stop), row.lower?.subtract(value.constant), row.upper?.subtract(value.constant))
        }
        val cost = source.objective?.let { affine ->
            val body = objective ?: constant(BigFraction.ZERO)
            val value = capture(combineNlTerms(body, affine.termValues))
            LinearSourceObjective(value.terms(stop), value.constant.semantic(), affine.sense)
        }
        val lifted = graph.finish(rows, cost)
        if (lifted.definitions.isEmpty()) QuadraticSourceProblem(lifted.linearized, lifted.linearized, emptyList())
        else lifted
    } catch (_: PolynomialSourceInterrupted) {
        null
    }
}

private fun SemanticRational.subtract(value: BigFraction): SemanticRational =
    (BigFraction.of(numerator, denominator) - value).semantic()

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)
