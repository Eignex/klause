package com.eignex.klause.formats.nl

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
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
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class NlNumericalPolynomialSource(
    private val source: LinearSourceProblem,
    definitions: Map<Int, NlNumericalExpression>,
    bodies: Map<Int, NlNumericalExpression>,
    complementaryRows: Map<Int, NlComplementarity>,
    logicalRows: List<NlNumericalLogicalRow>,
    private val objective: NlNumericalExpression?,
    unconditionalDefinitions: Set<Int> = definitions.keys,
) : SourceSemanticsOwner {
    private val definitions = definitions.toMap()
    private val unconditionalDefinitions = unconditionalDefinitions.toSet()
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
        val commonValid = HashMap<Int, Int>()
        val shared = sharedGuards(stop)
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

        // Guarded-off operands need harmless, in-domain inputs for hard graph links.
        fun guardedOperand(
            definition: NlNumericalDefinition.Partial,
            operand: PolynomialExpression,
            inactive: () -> Int,
        ): Int {
            val coordinate = lifting.coordinate(capture(operand))
            return definition.activeWhen?.let { select(scopedPredicate(it), coordinate, inactive()) } ?: coordinate
        }

        fun recordValidity(
            guard: NlEvaluationGuard?,
            valid: LinearSourceExtension.Logical,
            collector: MutableList<LinearSourceExtension.Logical>,
        ) {
            collector += guard?.let { implyLogical(scopedPredicate(it), valid) } ?: valid
        }

        fun captureUnary(
            definition: NlNumericalDefinition.Unary,
            operation: NlUnaryOperation,
            validityCollector: MutableList<LinearSourceExtension.Logical>?,
        ): Int {
            if (validityCollector != null) {
                val argument = lifting.coordinate(capture(definition.argument))
                fun guarded(inDomain: LinearSourceExtension.Logical, safeDefault: Int): Int {
                    recordValidity(definition.activeWhen, inDomain, validityCollector)
                    return select(inDomain, argument, safeDefault)
                }
                return when (operation) {
                    NlUnaryOperation.PrincipalRoot ->
                        graph.principalRoot(guarded(columnComparison(argument, PolynomialRelation.GE), zero))
                    NlUnaryOperation.Exponential -> graph.exponential(argument)
                    NlUnaryOperation.Logarithm ->
                        graph.logarithm(guarded(columnComparison(argument, PolynomialRelation.GT), unit))
                    is NlUnaryOperation.Circular -> when (operation.function) {
                        CircularFunction.ASIN, CircularFunction.ACOS -> {
                            val inDomain = conjoinLogical(listOf(
                                columnComparison(argument, PolynomialRelation.GE, BigFraction.MINUS_ONE),
                                columnComparison(argument, PolynomialRelation.LE, BigFraction.ONE),
                            ))
                            graph.circular(operation.function, guarded(inDomain, zero))
                        }
                        CircularFunction.TAN -> {
                            val cosine = graph.circular(CircularFunction.COS, argument)
                            val inDomain = columnComparison(cosine, PolynomialRelation.NE)
                            graph.circular(CircularFunction.TAN, guarded(inDomain, zero))
                        }
                        CircularFunction.SIN, CircularFunction.COS, CircularFunction.ATAN ->
                            graph.circular(operation.function, argument)
                    }
                    is NlUnaryOperation.Elementary -> when (operation.function) {
                        SourceElementaryFunction.ACOSH -> {
                            val inDomain = columnComparison(argument, PolynomialRelation.GE, BigFraction.ONE)
                            graph.elementary(operation.function, guarded(inDomain, unit))
                        }
                        else -> graph.elementary(operation.function, argument)
                    }
                }
            }
            fun operand(inactive: () -> Int) = guardedOperand(definition, definition.argument, inactive)
            return when (operation) {
                NlUnaryOperation.PrincipalRoot -> graph.principalRoot(operand { zero })
                NlUnaryOperation.Exponential -> graph.exponential(operand { zero })
                NlUnaryOperation.Logarithm -> graph.logarithm(operand { unit })
                is NlUnaryOperation.Circular -> graph.circular(operation.function, operand { zero })
                is NlUnaryOperation.Elementary -> {
                    val argument = lifting.coordinate(capture(definition.argument))
                    val safeDefault = if (operation.function == SourceElementaryFunction.ACOSH) unit else zero
                    val selected = definition.activeWhen?.let { guard ->
                        select(scopedPredicate(guard), argument, safeDefault)
                    } ?: argument
                    graph.elementary(operation.function, selected)
                }
            }
        }

        fun captureDefinitions(
            definitions: List<NlNumericalDefinition>,
            validityCollector: MutableList<LinearSourceExtension.Logical>?,
        ) {
            for (definition in definitions) {
                stop.polynomialSourceCheckpoint(1L)
                captured.getOrPut(definition.id) {
                    when (definition) {
                        is NlNumericalDefinition.Quotient -> {
                            val numerator = capture(definition.numerator)
                            val denominator = lifting.coordinate(capture(definition.denominator))
                            // The reciprocal stays defined when the original branch is inactive.
                            val selected = if (validityCollector != null) {
                                val inDomain = columnComparison(denominator, PolynomialRelation.NE)
                                recordValidity(definition.activeWhen, inDomain, validityCollector)
                                select(inDomain, denominator, unit)
                            } else {
                                definition.activeWhen?.let { guard ->
                                    val condition = scopedPredicate(guard)
                                    extensions += condition.withNonzeroTest(denominator, implication = true)
                                    select(condition, denominator, unit)
                                } ?: denominator
                            }
                            val reciprocal = lifting.variable(graph.reciprocal(selected))
                            lifting.coordinate(lifting.multiply(numerator, reciprocal))
                        }

                        is NlNumericalDefinition.Unary ->
                            captureUnary(definition, definition.operation, validityCollector)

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
                            if (validityCollector != null) {
                                validityCollector += when {
                                    guard == null -> valid
                                    empty -> negateLogical(scopedPredicate(guard))
                                    else -> implyLogical(scopedPredicate(guard), valid)
                                }
                            } else if (guard == null) {
                                extensions += valid
                            } else {
                                val active = scopedPredicate(guard)
                                extensions += if (empty) {
                                    negateLogical(active)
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
        fun captureCommonUses(
            uses: List<NlCommonUse>,
            validityCollector: MutableList<LinearSourceExtension.Logical>?,
        ) {
            for (use in uses) {
                stop.polynomialSourceCheckpoint(1L)
                val validCol = commonValid[use.commonId] ?: continue
                val guard = use.activeWhen
                val obligation = if (guard == null) {
                    columnComparison(validCol, PolynomialRelation.NE)
                } else {
                    scopedPredicate(guard).withNonzeroTest(validCol, implication = true)
                }
                if (validityCollector != null) validityCollector += obligation else extensions += obligation
            }
        }
        fun captureNumber(
            number: NlNumericalExpression,
            terms: List<LinearSourceTerm> = emptyList(),
            validityCollector: MutableList<LinearSourceExtension.Logical>? = null,
        ): PolynomialQuadraticLifting.Affine {
            captureDefinitions(number.definitions, validityCollector)
            captureCommonUses(number.commonUses, validityCollector)
            return capture(combineNlTerms(number.expression, terms))
        }
        for ((id, definition) in definitions) {
            val obligations = if (id in unconditionalDefinitions) null else ArrayList<LinearSourceExtension.Logical>()
            captured[id] = lifting.coordinate(captureNumber(definition, validityCollector = obligations))
            if (!obligations.isNullOrEmpty()) {
                commonValid[id] = select(conjoinLogical(obligations), unit, zero)
            }
        }
        for (row in logicalRows) {
            captureDefinitions(row.definitions, validityCollector = null)
            captureCommonUses(row.commonUses, validityCollector = null)
        }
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

    private fun sharedGuards(stop: ExecutionControl): Set<NlEvaluationGuard> {
        val expressions = sequenceOf(
            definitions.values.asSequence(),
            bodies.values.asSequence(),
            objective?.let { sequenceOf(it) }.orEmpty(),
        ).flatten()
        val guards = sequenceOf(
            expressions.flatMap { expr ->
                expr.definitions.asSequence().mapNotNull { (it as? NlNumericalDefinition.Partial)?.activeWhen } +
                    expr.commonUses.asSequence().mapNotNull { it.activeWhen }
            },
            logicalRows.asSequence().flatMap { row ->
                row.definitions.asSequence().mapNotNull { (it as? NlNumericalDefinition.Partial)?.activeWhen } +
                    row.commonUses.asSequence().mapNotNull { it.activeWhen }
            },
        ).flatten()
        val visited = HashSet<NlEvaluationGuard>()
        val shared = HashSet<NlEvaluationGuard>()
        for (initial in guards) {
            stop.polynomialSourceCheckpoint(1L)
            var guard: NlEvaluationGuard? = initial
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

internal data class NlCommonUse(val commonId: Int, val activeWhen: NlEvaluationGuard?)

internal data class NlNumericalExpression(
    val expression: PolynomialExpression,
    val definitions: List<NlNumericalDefinition>,
    val commonUses: List<NlCommonUse> = emptyList(),
)

internal data class NlNumericalLogicalRow(
    val formula: PolynomialRealFormula,
    val definitions: List<NlNumericalDefinition>,
    val commonUses: List<NlCommonUse> = emptyList(),
)

internal sealed interface NlUnaryOperation {
    data object PrincipalRoot : NlUnaryOperation
    data object Exponential : NlUnaryOperation
    data object Logarithm : NlUnaryOperation
    data class Circular(val function: CircularFunction) : NlUnaryOperation
    data class Elementary(val function: SourceElementaryFunction) : NlUnaryOperation
}

internal sealed interface NlNumericalDefinition {
    val id: Int
    val operands: List<PolynomialExpression>
    val conditions: List<PolynomialRealFormula> get() = emptyList()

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

    data class Unary(
        override val id: Int,
        val operation: NlUnaryOperation,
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
        override val conditions get() = listOfNotNull(negativeZeroOrdinate, negativeZeroAbscissa)
    }

    data class Domain(
        override val id: Int,
        val condition: PolynomialRealFormula,
        override val activeWhen: NlEvaluationGuard? = null,
    ) : Partial {
        override val operands: List<PolynomialExpression> get() = emptyList()
        override val conditions get() = listOf(condition)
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
        override val conditions get() = listOf(condition)
    }
}

private fun columnComparison(
    column: Int,
    relation: PolynomialRelation,
    bound: BigFraction = BigFraction.ZERO,
): LinearSourceExtension.Logical {
    val operand = LinearSourcePredicate.Affine(
        listOf(LinearSourceTerm(column, SemanticRational.ONE)),
        bound.negated(),
    )
    return LinearSourceExtension.Logical(listOf(LinearSourcePredicate.Comparison(operand, relation)), 0)
}

private fun negateLogical(predicate: LinearSourceExtension.Logical): LinearSourceExtension.Logical =
    LinearSourceExtension.Logical(predicate.nodes + LinearSourcePredicate.Not(predicate.root), predicate.nodes.size)

private fun LinearSourceExtension.Logical.appendInto(target: MutableList<LinearSourcePredicate>): Int {
    val offset = target.size
    for (node in nodes) {
        target += when (node) {
            is LinearSourcePredicate.Fixed,
            is LinearSourcePredicate.Comparison,
            is LinearSourcePredicate.Distinct,
            -> node
            is LinearSourcePredicate.Not -> LinearSourcePredicate.Not(node.operand + offset)
            is LinearSourcePredicate.Junction -> LinearSourcePredicate.Junction(
                node.operands.map { it + offset }, node.conjunction,
            )
        }
    }
    return root + offset
}

private fun conjoinLogical(predicates: List<LinearSourceExtension.Logical>): LinearSourceExtension.Logical {
    if (predicates.size == 1) return predicates.single()
    val nodes = ArrayList<LinearSourcePredicate>()
    val roots = predicates.map { it.appendInto(nodes) }
    val root = nodes.size
    nodes += LinearSourcePredicate.Junction(roots, conjunction = true)
    return LinearSourceExtension.Logical(nodes, root)
}

private fun implyLogical(
    premise: LinearSourceExtension.Logical,
    conclusion: LinearSourceExtension.Logical,
): LinearSourceExtension.Logical {
    val nodes = ArrayList<LinearSourcePredicate>(premise.nodes.size + conclusion.nodes.size + 2)
    val premiseRoot = premise.appendInto(nodes)
    val negated = nodes.size
    nodes += LinearSourcePredicate.Not(premiseRoot)
    val conclusionRoot = conclusion.appendInto(nodes)
    val root = nodes.size
    nodes += LinearSourcePredicate.Junction(listOf(negated, conclusionRoot), conjunction = false)
    return LinearSourceExtension.Logical(nodes, root)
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
