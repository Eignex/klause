package com.eignex.klause.formats.nl

import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.lowering.PolynomialQuadraticLifting
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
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
        val required = requiredDefinitions(stop)
        val shared = sharedGuards(required, stop)
        val activations = HashMap<NlEvaluationGuard, Int>()
        val retainedPredicates = HashMap<NlEvaluationGuard, LinearSourceExtension.Logical>()
        val extensions = ArrayList<LinearSourceExtension>()
        val unit by lazy { lifting.coordinate(PolynomialQuadraticLifting.Affine(BigFraction.ONE)) }
        val zero by lazy { lifting.coordinate(PolynomialQuadraticLifting.Affine(BigFraction.ZERO)) }
        var hasSelections = false
        fun capture(expression: PolynomialExpression): PolynomialQuadraticLifting.Affine =
            lifting.capture(expression) { if (it < declared) it else captured.getValue(it) }
        fun isRealColumn(column: Int) = column >= declared || !source.variableValues[column].integer
        fun logical(condition: PolynomialRealFormula): LinearSourceExtension.Logical =
            listOf(condition).liftLogicalSource(::capture, ::isRealColumn, stop).single().withLinearDistinct(stop)
        fun select(condition: LinearSourceExtension.Logical, whenTrue: Int, whenFalse: Int): Int {
            hasSelections = true
            return graph.selection(condition, whenTrue, whenFalse)
        }
        fun scopedPredicate(
            scope: NlEvaluationGuard,
        ): LinearSourceExtension.Logical = retainedPredicates.getOrPut(scope) {
            val pending = ArrayDeque<NlEvaluationGuard>()
            var ancestor: NlEvaluationGuard? = scope
            while (ancestor != null && ancestor !in activations) {
                stop.polynomialSourceCheckpoint(1L)
                pending.addLast(ancestor)
                ancestor = ancestor.parent
            }
            var parent = ancestor?.let(activations::getValue)
            val conditions = ArrayList<PolynomialRealFormula>()
            fun underParent(): LinearSourceExtension.Logical {
                val predicate = logical(and(conditions))
                return parent?.let { predicate.withNonzeroTest(it, implication = false) } ?: predicate
            }
            while (pending.isNotEmpty()) {
                val guard = pending.removeLast()
                conditions += guard.condition
                // Materialize a prefix only when another evaluated operand uses it.
                if (guard !== scope && guard in shared) {
                    val column = select(underParent(), unit, zero)
                    activations[guard] = column
                    parent = column
                    conditions.clear()
                }
            }
            underParent()
        }
        fun captureDefinitions(definitions: List<NlNumericalDefinition>) {
            for (definition in definitions) {
                stop.polynomialSourceCheckpoint(1L)
                captured.getOrPut(definition.id) {
                    when (definition) {
                        is NlNumericalDefinition.Quotient -> {
                            val numerator = capture(definition.numerator)
                            val denominator = lifting.coordinate(capture(definition.denominator))
                            // The reciprocal stays defined when the original branch is inactive.
                            val selected = definition.activeWhen?.let { guard ->
                                val condition = scopedPredicate(guard)
                                extensions += condition.withNonzeroTest(denominator, implication = true)
                                select(condition, denominator, unit)
                            } ?: denominator
                            val reciprocal = lifting.variable(graph.reciprocal(selected))
                            lifting.coordinate(lifting.multiply(numerator, reciprocal))
                        }

                        is NlNumericalDefinition.PrincipalRoot -> {
                            // Guarded-off operands need harmless, in-domain inputs for hard graph links.
                            val radicand = lifting.coordinate(capture(definition.radicand))
                            val selected = definition.activeWhen?.let { guard ->
                                select(scopedPredicate(guard), radicand, zero)
                            } ?: radicand
                            graph.principalRoot(selected)
                        }

                        is NlNumericalDefinition.Exponential -> {
                            val argument = lifting.coordinate(capture(definition.argument))
                            val selected = definition.activeWhen?.let { guard ->
                                select(scopedPredicate(guard), argument, zero)
                            } ?: argument
                            graph.exponential(selected)
                        }

                        is NlNumericalDefinition.Logarithm -> {
                            val argument = lifting.coordinate(capture(definition.argument))
                            val selected = definition.activeWhen?.let { guard ->
                                select(scopedPredicate(guard), argument, unit)
                            } ?: argument
                            graph.logarithm(selected)
                        }

                        is NlNumericalDefinition.Circular -> {
                            val argument = lifting.coordinate(capture(definition.argument))
                            val selected = definition.activeWhen?.let { guard ->
                                select(scopedPredicate(guard), argument, zero)
                            } ?: argument
                            graph.circular(definition.function, selected)
                        }

                        is NlNumericalDefinition.Elementary -> {
                            val argument = lifting.coordinate(capture(definition.argument))
                            val safeDefault = if (definition.function == SourceElementaryFunction.ACOSH) unit else zero
                            val selected = definition.activeWhen?.let { guard ->
                                select(scopedPredicate(guard), argument, safeDefault)
                            } ?: argument
                            graph.elementary(definition.function, selected)
                        }

                        is NlNumericalDefinition.Atan2 -> {
                            // Its operands carry their own evaluation guards, and the angle has no domain restriction.
                            fun negativeZero(sign: PolynomialRealFormula?): Int? = when (sign) {
                                null, PolynomialRealFormula.Constant(false) -> null
                                PolynomialRealFormula.Constant(true) -> unit
                                else -> select(logical(sign), unit, zero)
                            }
                            val ordinate = lifting.coordinate(capture(definition.ordinate))
                            val abscissa = lifting.coordinate(capture(definition.abscissa))
                            graph.atan2(ordinate, abscissa, negativeZero(definition.negativeZeroOrdinate),
                                negativeZero(definition.negativeZeroAbscissa))
                        }

                        is NlNumericalDefinition.Domain -> {
                            val valid = logical(definition.condition)
                            val guard = definition.activeWhen
                            val empty = definition.condition == PolynomialRealFormula.Constant(false)
                            if (guard == null) {
                                extensions += valid
                            } else {
                                val active = scopedPredicate(guard)
                                extensions += if (empty) {
                                    LinearSourceExtension.Logical(active.nodes + LinearSourcePredicate.Not(active.root),
                                        active.nodes.size)
                                } else {
                                    val truth = select(valid, unit, zero)
                                    active.withNonzeroTest(truth, implication = true)
                                }
                            }
                            zero
                        }

                        is NlNumericalDefinition.Extremum -> {
                            val operands = definition.operands.map { lifting.coordinate(capture(it)) }
                            graph.extremum(operands, definition.maximum)
                        }

                        is NlNumericalDefinition.Selection -> select(logical(definition.condition),
                            lifting.coordinate(capture(definition.whenTrue)),
                            lifting.coordinate(capture(definition.whenFalse)))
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
        for ((id, definition) in definitions) {
            if (id in required) captured[id] = lifting.coordinate(captureNumber(definition))
        }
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

    private fun requiredDefinitions(stop: ExecutionControl): Set<Int> {
        if (definitions.isEmpty()) return emptySet()
        val collector = RequiredCommonCollector(definitions, stop)
        for ((index, row) in source.rowValues.withIndex()) {
            stop.polynomialSourceCheckpoint(1L)
            if (index !in complementaryRows && row.lower == null && row.upper == null) continue
            bodies[index]?.let(collector::visitNumber)
        }
        for (row in logicalRows) {
            stop.polynomialSourceCheckpoint(1L)
            collector.visitFormula(row.formula)
            collector.visitDefinitions(row.definitions)
        }
        objective?.let(collector::visitNumber)
        return collector.finish()
    }

    private fun sharedGuards(required: Set<Int>, stop: ExecutionControl): Set<NlEvaluationGuard> {
        val scopes = sequenceOf(
            definitions.entries.asSequence()
                .filter { it.key in required }
                .flatMap { it.value.definitions.asSequence() },
            bodies.entries.asSequence()
                .filter { (id, _) ->
                    id in complementaryRows || source.rowValues[id].let { it.lower != null || it.upper != null }
                }
                .flatMap { it.value.definitions.asSequence() },
            logicalRows.asSequence().flatMap { it.definitions.asSequence() },
            objective?.definitions.orEmpty().asSequence(),
        ).flatten()
        val visited = HashSet<NlEvaluationGuard>()
        val shared = HashSet<NlEvaluationGuard>()
        for (definition in scopes) {
            stop.polynomialSourceCheckpoint(1L)
            var guard = (definition as? NlNumericalDefinition.Partial)?.activeWhen
            while (guard != null && visited.add(guard)) {
                stop.polynomialSourceCheckpoint(1L)
                guard = guard.parent
            }
            if (guard != null) shared += guard
        }
        return shared
    }
}

internal class NlEvaluationGuard(val condition: PolynomialRealFormula, val parent: NlEvaluationGuard?)

private class RequiredCommonCollector(
    private val definitions: Map<Int, NlNumericalExpression>,
    private val stop: ExecutionControl,
) {
    private val required = HashSet<Int>()
    private val pending = ArrayDeque<Int>()
    private val expressions = ArrayDeque<PolynomialExpression>()
    private val formulas = ArrayDeque<PolynomialRealFormula>()
    private val visitedExpressions = HashSet<PolynomialExpression>()
    private val visitedFormulas = HashSet<PolynomialRealFormula>()
    private val visitedGuards = HashSet<NlEvaluationGuard>()

    fun visitNumber(number: NlNumericalExpression) {
        visitExpression(number.expression)
        visitDefinitions(number.definitions)
    }

    fun visitExpression(expression: PolynomialExpression) {
        if (visitedExpressions.add(expression)) expressions.addLast(expression)
    }

    fun visitFormula(formula: PolynomialRealFormula) {
        if (visitedFormulas.add(formula)) formulas.addLast(formula)
    }

    fun visitDefinitions(list: List<NlNumericalDefinition>) {
        for (definition in list) {
            stop.polynomialSourceCheckpoint(1L)
            definition.operands.forEach(::visitExpression)
            if (definition is NlNumericalDefinition.Partial) visitGuard(definition.activeWhen)
            when (definition) {
                is NlNumericalDefinition.Domain -> visitFormula(definition.condition)
                is NlNumericalDefinition.Selection -> visitFormula(definition.condition)
                is NlNumericalDefinition.Atan2 -> {
                    definition.negativeZeroOrdinate?.let(::visitFormula)
                    definition.negativeZeroAbscissa?.let(::visitFormula)
                }
                else -> Unit
            }
        }
    }

    private fun visitGuard(guard: NlEvaluationGuard?) {
        var current = guard
        while (current != null && visitedGuards.add(current)) {
            stop.polynomialSourceCheckpoint(1L)
            visitFormula(current.condition)
            current = current.parent
        }
    }

    fun finish(): Set<Int> {
        while (pending.isNotEmpty() || formulas.isNotEmpty() || expressions.isNotEmpty()) {
            while (pending.isNotEmpty()) definitions[pending.removeLast()]?.let(::visitNumber)
            drainFormulas()
            drainExpressions()
        }
        return required
    }

    private fun drainFormulas() {
        while (formulas.isNotEmpty()) {
            stop.polynomialSourceCheckpoint(1L)
            when (val node = formulas.removeLast()) {
                is PolynomialRealFormula.Constant -> Unit
                is PolynomialRealFormula.Not -> visitFormula(node.operand)
                is PolynomialRealFormula.And -> node.operands.forEach(::visitFormula)
                is PolynomialRealFormula.Or -> node.operands.forEach(::visitFormula)
                is PolynomialRealFormula.Atom -> {
                    visitExpression(node.left)
                    visitExpression(node.right)
                }
                is PolynomialDistinct -> node.operands.forEach(::visitExpression)
                else -> Unit
            }
        }
    }

    private fun drainExpressions() {
        while (expressions.isNotEmpty()) {
            stop.polynomialSourceCheckpoint(1L)
            when (val node = expressions.removeLast()) {
                is PolynomialExpression.Constant -> Unit
                is PolynomialExpression.Variable -> {
                    val id = node.id.index
                    if (id in definitions && required.add(id)) pending.addLast(id)
                }
                is PolynomialExpression.Power -> visitExpression(node.base)
                is PolynomialExpression.Product -> node.operands.forEach(::visitExpression)
                is PolynomialExpression.Sum -> node.operands.forEach(::visitExpression)
            }
        }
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

    sealed interface Partial : NlNumericalDefinition {
        val activeWhen: NlEvaluationGuard?
        fun guardedBy(guard: NlEvaluationGuard): Partial
    }

    data class Quotient(
        override val id: Int,
        val numerator: PolynomialExpression,
        val denominator: PolynomialExpression,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = listOf(numerator, denominator)
        override fun guardedBy(guard: NlEvaluationGuard): Partial = copy(activeWhen = guard)
    }

    data class PrincipalRoot(
        override val id: Int,
        val radicand: PolynomialExpression,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = listOf(radicand)
        override fun guardedBy(guard: NlEvaluationGuard): Partial = copy(activeWhen = guard)
    }

    data class Exponential(
        override val id: Int,
        val argument: PolynomialExpression,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = listOf(argument)
        override fun guardedBy(guard: NlEvaluationGuard): Partial = copy(activeWhen = guard)
    }

    data class Logarithm(
        override val id: Int,
        val argument: PolynomialExpression,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = listOf(argument)
        override fun guardedBy(guard: NlEvaluationGuard): Partial = copy(activeWhen = guard)
    }

    data class Circular(
        override val id: Int,
        val function: CircularFunction,
        val argument: PolynomialExpression,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = listOf(argument)
        override fun guardedBy(guard: NlEvaluationGuard): Partial = copy(activeWhen = guard)
    }

    data class Elementary(
        override val id: Int,
        val function: SourceElementaryFunction,
        val argument: PolynomialExpression,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = listOf(argument)
        override fun guardedBy(guard: NlEvaluationGuard): Partial = copy(activeWhen = guard)
    }

    data class Atan2(
        override val id: Int,
        val ordinate: PolynomialExpression,
        val abscissa: PolynomialExpression,
        val negativeZeroOrdinate: PolynomialRealFormula?,
        val negativeZeroAbscissa: PolynomialRealFormula?,
    ) : NlNumericalDefinition {
        override val operands: List<PolynomialExpression> get() = listOf(ordinate, abscissa)
    }

    data class Domain(
        override val id: Int,
        val condition: PolynomialRealFormula,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = emptyList()
        override fun guardedBy(guard: NlEvaluationGuard): Partial = copy(activeWhen = guard)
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

private fun LinearSourceExtension.Logical.withNonzeroTest(
    column: Int,
    implication: Boolean,
): LinearSourceExtension.Logical {
    val predicates = nodes.toMutableList()
    val condition = if (!implication) root else predicates.size.also { predicates += LinearSourcePredicate.Not(root) }
    val nonzero = predicates.size
    val operand = LinearSourcePredicate.Affine(listOf(LinearSourceTerm(column, SemanticRational.ONE)), BigFraction.ZERO)
    predicates += LinearSourcePredicate.Comparison(operand, PolynomialRelation.NE)
    val result = predicates.size
    predicates += LinearSourcePredicate.Junction(listOf(condition, nonzero), conjunction = !implication)
    return LinearSourceExtension.Logical(predicates, result)
}

private fun SemanticRational.subtract(value: BigFraction): SemanticRational =
    (BigFraction.of(numerator, denominator) - value).semantic()

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)
