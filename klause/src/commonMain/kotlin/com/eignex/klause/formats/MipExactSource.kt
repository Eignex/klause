package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.LinearSourceView
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.QuadraticSourceTerm
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

// An LP or MPS source captured at zero feasibility tolerance, lowered to exact factors when it is prepared.
internal class MipExactSource(
    private val affine: LinearSourceProblem,
    private val quadratic: QuadraticSourceProblem?,
    private val rowNames: List<String>,
    private val settings: ProblemSettings,
    private val stop: ExecutionControl,
    private val droppedCoefficients: Long = 0L,
) {
    // Keeps objective quadratic terms directly in [QuadraticObjectiveSpec] so discrete models and linearly
    // constrained QPs do not introduce auxiliary product real columns or nonlinear equality constraints.
    @Suppress("ReturnCount")
    fun <T> prepareQuadratics(quadratics: MipQuadraticTerms<T>, sense: ObjectiveSense?): DeferredSourceOutcome {
        if (stop()) return cancelled()
        val builder = QuadraticSourceBuilder(affine)
        val objectiveProducts = ArrayList<QuadraticSourceTerm>(quadratics.objective.size)
        for (written in quadratics.objective) {
            if (stop.stoppedAfter()) return cancelled()
            quadratics.resolve(builder, null, written)?.let(objectiveProducts::add)
        }
        var hasRowQuadratics = false
        for (index in affine.rowValues.indices) {
            if (stop.stoppedAfter()) return cancelled()
            if (quadratics.row(index) != null) {
                hasRowQuadratics = true
                break
            }
        }
        val constraintsOnly = if (affine.objective == null) affine else LinearSourceProblem(
            affine.variableValues, affine.rowValues, null, affine.semantics, affine.binaryColumns, affine.extensions,
        )
        val view = if (hasRowQuadratics) {
            val rowOnly = MipQuadraticTerms(emptyList(), quadratics.row, quadratics.resolve)
            val source = constraintsOnly.captureMipQuadratics(rowOnly, stop, foldDeclarations = true)
                ?: return cancelled()
            lowerQuadraticSource(source, source.linearized, settings, stop) ?: return cancelled()
        } else {
            lowerLinearSource(
                constraintsOnly, settings, numerical = false, stop, allowIntegralRealBounds = false,
            ) ?: return cancelled()
        }
        val columns = columnsByName(view)?.takeUnless { stop() } ?: return cancelled()
        val affineObjective = affine.objective
        val objectiveSpec = if (sense == null || affineObjective == null) null else {
            directQuadraticObjective(affineObjective, objectiveProducts, view.columns, stop) ?: return cancelled()
        }
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(view.model),
            quadraticObjective = objectiveSpec,
            sense = sense,
            metadata = MipPreparedMetadata(
                rowNames, exactColumns = columns, droppedCoefficients = droppedCoefficients,
            ),
        )
    }

    fun prepareFunctions(
        functions: List<MipFunctionalConstraint>,
        expressions: MipExpressionSections?,
        sense: ObjectiveSense,
    ): DeferredSourceOutcome {
        val view = if (quadratic != null) {
            lowerQuadraticSource(quadratic, quadratic.linearized, settings, stop, allowBooleanIndicators = false)
        } else {
            lowerLinearSource(
                affine, settings, numerical = false, stop,
                allowIntegralRealBounds = false, allowBooleanIndicators = false,
            )
        } ?: return cancelled()
        val columns = columnsByName(view) ?: return cancelled()
        val source = mipFunctionSource(
            view.model, columns, affine, functions, view.objective, view.objectiveScale, sense, stop, expressions,
        )?.takeUnless { stop() } ?: return cancelled()
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(source.problem, settings),
            metadata = MipPreparedMetadata(
                rowNames, functionColumnNames = source.columnNames, droppedCoefficients = droppedCoefficients,
                analytic = true,
            ),
        )
    }

    private fun columnsByName(view: LinearSourceView): Map<String, Int>? =
        affine.variableValues.mapMipColumns(view.columns, stop) { name, term -> name to term }?.toMap()

    private fun cancelled() = DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
}

@Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
private fun directQuadraticObjective(
    objective: LinearSourceObjective,
    products: List<QuadraticSourceTerm>,
    columns: IntArray,
    stop: ExecutionControl,
): QuadraticObjectiveSpec? {
    fun variableOf(column: Int): QuadraticVariable {
        val ref = columns[column]
        return when {
            Term.isBool(ref) -> {
                val lit = Term.lit(ref)
                require(Lit.isPositive(lit)) { "exact quadratic objective requires positive Boolean columns" }
                QuadraticVariable.Bool(SourceBoolId(Lit.variable(lit)))
            }
            Term.isInt(ref) -> QuadraticVariable.Int(SourceIntId(Term.intVar(ref)))
            else -> QuadraticVariable.Real(SourceRealId(Term.realVar(ref)))
        }
    }
    val linear = LinkedHashMap<QuadraticVariable, BigFraction>(objective.termValues.size)
    for (term in objective.termValues) {
        if (stop.stoppedAfter()) return null
        val coeff = term.coefficient.fraction()
        if (coeff.isZero) continue
        val variable = variableOf(term.column)
        val combined = (linear[variable] ?: BigFraction.ZERO) + coeff
        if (combined.isZero) linear.remove(variable) else linear[variable] = combined
    }
    val quadratic = LinkedHashMap<Pair<QuadraticVariable, QuadraticVariable>, BigFraction>(products.size)
    for (product in products) {
        if (stop.stoppedAfter()) return null
        val coeff = product.coefficient.fraction()
        if (coeff.isZero) continue
        val first = variableOf(product.first)
        val second = if (product.second == product.first) first else variableOf(product.second)
        if (first is QuadraticVariable.Bool && first == second) {
            val combined = (linear[first] ?: BigFraction.ZERO) + coeff
            if (combined.isZero) linear.remove(first) else linear[first] = combined
        } else {
            val pair = if (compareQuadraticVariables(first, second) <= 0) first to second else second to first
            val combined = (quadratic[pair] ?: BigFraction.ZERO) + coeff
            if (combined.isZero) quadratic.remove(pair) else quadratic[pair] = combined
        }
    }
    val terms = ArrayList<QuadraticObjectiveTerm>(linear.size + quadratic.size)
    for ((variable, coeff) in linear) {
        if (stop.stoppedAfter()) return null
        terms += QuadraticObjectiveTerm(coeff.semantic(), variable)
    }
    for ((pair, coeff) in quadratic) {
        if (stop.stoppedAfter()) return null
        terms += QuadraticObjectiveTerm(coeff.semantic(), pair.first, pair.second)
    }
    return QuadraticObjectiveSpec(terms, objective.constant)
}

private fun compareQuadraticVariables(left: QuadraticVariable, right: QuadraticVariable): Int {
    val leftKind = when (left) {
        is QuadraticVariable.Bool -> 0
        is QuadraticVariable.Int -> 1
        is QuadraticVariable.Real -> 2
    }
    val rightKind = when (right) {
        is QuadraticVariable.Bool -> 0
        is QuadraticVariable.Int -> 1
        is QuadraticVariable.Real -> 2
    }
    if (leftKind != rightKind) return leftKind.compareTo(rightKind)
    val leftIndex = when (left) {
        is QuadraticVariable.Bool -> left.id.index
        is QuadraticVariable.Int -> left.id.index
        is QuadraticVariable.Real -> left.id.index
    }
    val rightIndex = when (right) {
        is QuadraticVariable.Bool -> right.id.index
        is QuadraticVariable.Int -> right.id.index
        is QuadraticVariable.Real -> right.id.index
    }
    return leftIndex.compareTo(rightIndex)
}
