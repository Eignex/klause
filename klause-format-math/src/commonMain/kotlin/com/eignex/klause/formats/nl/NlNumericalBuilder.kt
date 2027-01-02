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
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.PolynomialQuadraticLifting
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.liftLogicalSource
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.CircularFunction
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction

internal class NlNumericalBuilder(
    private val source: LinearSourceProblem,
    private val common: Map<Int, NlExpressionValue.Number>,
    private val checkAuxiliaries: Boolean,
    private val stop: ExecutionControl,
) {
    private val declared = source.variableValues.size
    private val required = IntHashSet()
    private val unconditional = IntHashSet()

    private class Guard(val condition: PolynomialRealFormula, val parent: Guard?) {
        var used = false
        var shared = false
    }

    private class Evaluation<T : NlExpressionValue>(val value: T) {
        val definitions = ArrayList<Pair<NlNumericalDefinition, Guard?>>()
        val references = ArrayList<Pair<Int, Guard?>>()
    }

    // A folded value can still require a domain check, and a sign predicate can be the only read of
    // a coordinate. Follow both the evaluated domains and the retained arithmetic before lifting.
    private fun <T : NlExpressionValue> plan(value: T, always: Boolean = true): Evaluation<T> {
        val evaluation = Evaluation(value)
        // Without private coordinates a polynomial has no dependencies to resolve before lifting.
        if (value is NlExpressionValue.Number && value.domain is NlDomain.Exact &&
            common.isEmpty() && !checkAuxiliaries
        ) {
            stop.polynomialSourceCheckpoint(1L)
            return evaluation
        }
        val work = ArrayDeque<Any>()
        val defined = IntHashSet()
        fun use(initial: Guard?) {
            var guard = initial
            while (guard != null) {
                stop.polynomialSourceCheckpoint(1L)
                if (guard.used) {
                    guard.shared = true
                    break
                }
                guard.used = true
                work.addLast(guard.condition)
                guard = guard.parent
            }
        }
        val pending = ArrayDeque<Pair<NlDomain, Guard?>>()
        val visited = HashSet<Pair<NlDomain, Guard?>>()
        pending.addLast(value.domain to null)
        while (pending.isNotEmpty()) {
            stop.polynomialSourceCheckpoint(1L)
            val scoped = pending.removeLast()
            if (!visited.add(scoped)) continue
            val (domain, active) = scoped
            when (domain) {
                is NlDomain.Exact -> check(domain.total)
                is NlDomain.All -> for (part in domain.parts.asReversed()) pending.addLast(part to active)
                is NlDomain.Branch -> {
                    pending.addLast(domain.whenFalse to Guard(not(domain.condition), active))
                    pending.addLast(domain.whenTrue to Guard(domain.condition, active))
                }
                is NlDomain.Reference -> {
                    required.add(domain.id)
                    if (always && active == null) unconditional.add(domain.id)
                    evaluation.references += domain.id to active
                    use(active)
                }
                is NlNumericalDefinition -> {
                    val guard = if (domain is NlNumericalDefinition.Partial) active else null
                    evaluation.definitions += domain to guard
                    defined.add(domain.id)
                    work.addAll(domain.operands)
                    work.addAll(domain.conditions)
                    use(guard)
                }
            }
        }
        when (value) {
            is NlExpressionValue.Number -> work.addLast(value.expression)
            is NlExpressionValue.Condition -> work.addLast(value.formula)
        }
        val seen = HashSet<Any>()
        while (work.isNotEmpty()) {
            stop.polynomialSourceCheckpoint(1L)
            val node = work.removeLast()
            if (!seen.add(node)) continue
            when (node) {
                is PolynomialRealFormula -> {
                    if (node is PolynomialRealFormula.BooleanVariable || node is PolynomialSelection) {
                        nlFormatError("unsupported numerical logical row")
                    }
                    work.addAll(node.children())
                    work.addAll(node.expressionChildren())
                }
                is PolynomialExpression.Variable -> {
                    val id = node.id.index
                    if (id < declared || id in defined) continue
                    if (id !in common) {
                        nlFormatError("conditionals and analytic functions require zero feasibility tolerance")
                    }
                    required.add(id)
                }
                is PolynomialExpression -> work.addAll(node.children())
            }
        }
        return evaluation
    }

    fun build(
        bodies: Map<Int, NlExpressionValue.Number>,
        bounds: List<NlBounds>,
        logical: List<NlExpressionValue.Condition>,
        objective: NlExpressionValue.Number?,
    ): QuadraticSourceProblem? {
        val logicalRows = logical.map {
            stop.polynomialSourceCheckpoint(1L)
            plan(it)
        }
        val rows = bounds.mapIndexed { index, sides ->
            stop.polynomialSourceCheckpoint(1L)
            if (sides.lower == null && sides.upper == null && sides.complementarity == null) null
            else bodies[index]?.let { plan(it) }
        }
        val cost = objective?.let { plan(it) }
        // References always point to earlier declarations. A reverse pass sees every caller before
        // classifying a common expression, and the graph still allocates columns in declaration order.
        val definitions = ArrayList<Pair<Int, Evaluation<NlExpressionValue.Number>>>()
        for ((id, value) in common.entries.toList().asReversed()) {
            stop.polynomialSourceCheckpoint(1L)
            if (id in required) definitions += id to plan(value, id in unconditional)
        }
        return try {
            capture(definitions.asReversed(), rows, bounds, logicalRows, cost)
        } catch (_: PolynomialSourceInterrupted) {
            null
        }
    }

    private fun capture(
        definitions: List<Pair<Int, Evaluation<NlExpressionValue.Number>>>,
        bodies: List<Evaluation<NlExpressionValue.Number>?>,
        bounds: List<NlBounds>,
        logicalRows: List<Evaluation<NlExpressionValue.Condition>>,
        objective: Evaluation<NlExpressionValue.Number>?,
    ): QuadraticSourceProblem {
        stop.polynomialSourceCheckpoint()
        val graph = QuadraticSourceBuilder(source)
        val lifting = PolynomialQuadraticLifting(graph, stop)
        val captured = HashMap<Int, Int>()
        val commonValid = HashMap<Int, Int>()
        val activations = HashMap<Guard, Int>()
        val retainedPredicates = HashMap<Guard, LinearSourceExtension.Logical>()
        val extensions = ArrayList<LinearSourceExtension>()
        val unit by lazy { lifting.coordinate(PolynomialQuadraticLifting.Affine(BigFraction.ONE)) }
        val zero by lazy { lifting.coordinate(PolynomialQuadraticLifting.Affine(BigFraction.ZERO)) }
        fun capture(expression: PolynomialExpression): PolynomialQuadraticLifting.Affine =
            lifting.capture(expression) { if (it < declared) it else captured.getValue(it) }
        fun isRealColumn(column: Int) = column >= declared || !source.variableValues[column].integer
        fun logical(condition: PolynomialRealFormula): LinearSourceExtension.Logical =
            listOf(condition).liftLogicalSource(::capture, ::isRealColumn, stop).single()
        fun scopedPredicate(scope: Guard): LinearSourceExtension.Logical = retainedPredicates.getOrPut(scope) {
            val pending = ArrayDeque<Guard>()
            var ancestor: Guard? = scope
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
                if (guard !== scope && guard.shared) {
                    val column = graph.selection(underParent(), unit, zero)
                    activations[guard] = column
                    parent = column
                    conditions.clear()
                }
            }
            underParent()
        }

        // Guarded-off operands need harmless, in-domain inputs for hard graph links.
        fun guardedOperand(
            guard: Guard?,
            operand: PolynomialExpression,
            inactive: () -> Int,
        ): Int {
            val coordinate = lifting.coordinate(capture(operand))
            if (guard == null) return coordinate
            return graph.selection(scopedPredicate(guard), coordinate, inactive())
        }

        fun captureUnary(
            definition: NlNumericalDefinition.Unary,
            guard: Guard?,
            validityCollector: MutableList<LinearSourceExtension.Logical>?,
        ): Int {
            fun operand(inactive: () -> Int) = guardedOperand(guard, definition.argument, inactive)
            fun masked(inDomain: (Int) -> LinearSourceExtension.Logical, inactive: () -> Int): Int {
                val active = operand(inactive)
                if (validityCollector == null) return active
                val valid = inDomain(active)
                validityCollector += valid
                return graph.selection(valid, active, inactive())
            }
            return when (val operation = definition.operation) {
                NlUnaryOperation.PrincipalRoot ->
                    graph.principalRoot(masked({ columnComparison(it, PolynomialRelation.GE) }, { zero }))
                NlUnaryOperation.Exponential -> graph.exponential(operand { zero })
                NlUnaryOperation.Logarithm ->
                    graph.logarithm(masked({ columnComparison(it, PolynomialRelation.GT) }, { unit }))
                is NlUnaryOperation.Circular -> when (operation.function) {
                    CircularFunction.ASIN, CircularFunction.ACOS -> graph.circular(
                        operation.function,
                        masked({ arg ->
                            conjoinLogical(listOf(
                                columnComparison(arg, PolynomialRelation.GE, BigFraction.MINUS_ONE),
                                columnComparison(arg, PolynomialRelation.LE, BigFraction.ONE),
                            ))
                        }, { zero }),
                    )
                    CircularFunction.TAN -> graph.circular(
                        CircularFunction.TAN,
                        masked({ arg ->
                            columnComparison(graph.circular(CircularFunction.COS, arg), PolynomialRelation.NE)
                        }, { zero }),
                    )
                    CircularFunction.SIN, CircularFunction.COS, CircularFunction.ATAN ->
                        graph.circular(operation.function, operand { zero })
                }
                is NlUnaryOperation.Elementary -> {
                    val selected = if (operation.function == SourceElementaryFunction.ACOSH) {
                        masked({ columnComparison(it, PolynomialRelation.GE, BigFraction.ONE) }, { unit })
                    } else {
                        operand { zero }
                    }
                    graph.elementary(operation.function, selected)
                }
            }
        }

        fun captureDefinitions(
            evaluation: Evaluation<*>,
            validityCollector: MutableList<LinearSourceExtension.Logical>?,
        ) {
            for ((definition, guard) in evaluation.definitions) {
                stop.polynomialSourceCheckpoint(1L)
                if (definition.id in captured) continue
                captured[definition.id] = when (definition) {
                    is NlNumericalDefinition.Quotient -> {
                        val numerator = capture(definition.numerator)
                        // The reciprocal stays defined when the original branch is inactive.
                        val selected = if (validityCollector != null) {
                            val active = guardedOperand(guard, definition.denominator) { unit }
                            val inDomain = columnComparison(active, PolynomialRelation.NE)
                            validityCollector += inDomain
                            graph.selection(inDomain, active, unit)
                        } else {
                            val denominator = lifting.coordinate(capture(definition.denominator))
                            guard?.let {
                                val condition = scopedPredicate(guard)
                                extensions += condition.withNonzeroTest(denominator, implication = true)
                                graph.selection(condition, denominator, unit)
                            } ?: denominator
                        }
                        val reciprocal = lifting.variable(graph.reciprocal(selected))
                        lifting.coordinate(lifting.multiply(numerator, reciprocal))
                    }

                    is NlNumericalDefinition.Unary ->
                        captureUnary(definition, guard, validityCollector)

                    is NlNumericalDefinition.Atan2 -> {
                        // Its operands carry their own evaluation guards, and the angle has no domain restriction.
                        fun negativeZero(sign: PolynomialRealFormula?): Int? = when (sign) {
                            null, PolynomialRealFormula.Constant(false) -> null
                            PolynomialRealFormula.Constant(true) -> unit
                            else -> graph.selection(logical(sign), unit, zero)
                        }
                        val ordinate = lifting.coordinate(capture(definition.ordinate))
                        val abscissa = lifting.coordinate(capture(definition.abscissa))
                        graph.atan2(ordinate, abscissa, negativeZero(definition.negativeZeroOrdinate),
                            negativeZero(definition.negativeZeroAbscissa))
                    }

                    is NlNumericalDefinition.Domain -> {
                        val valid = logical(definition.condition)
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
                                val truth = graph.selection(valid, unit, zero)
                                active.withNonzeroTest(truth, implication = true)
                            }
                        }
                        zero
                    }

                    is NlNumericalDefinition.Extremum -> {
                        val operands = definition.operands.map { lifting.coordinate(capture(it)) }
                        graph.extremum(operands, definition.maximum)
                    }

                    is NlNumericalDefinition.Selection -> graph.selection(logical(definition.condition),
                        lifting.coordinate(capture(definition.whenTrue)),
                        lifting.coordinate(capture(definition.whenFalse)))
                }
            }
            for ((commonId, guard) in evaluation.references) {
                stop.polynomialSourceCheckpoint(1L)
                val validCol = commonValid[commonId] ?: continue
                val obligation = if (guard == null) {
                    columnComparison(validCol, PolynomialRelation.NE)
                } else {
                    scopedPredicate(guard).withNonzeroTest(validCol, implication = true)
                }
                if (validityCollector != null) validityCollector += obligation else extensions += obligation
            }
        }
        fun captureNumber(
            number: Evaluation<NlExpressionValue.Number>,
            terms: List<LinearSourceTerm> = emptyList(),
            validityCollector: MutableList<LinearSourceExtension.Logical>? = null,
        ): PolynomialQuadraticLifting.Affine {
            captureDefinitions(number, validityCollector)
            return capture(combineNlTerms(number.value.expression, terms))
        }
        for ((id, definition) in definitions) {
            val obligations = if (id in unconditional) null else ArrayList<LinearSourceExtension.Logical>()
            captured[id] = lifting.coordinate(captureNumber(definition, validityCollector = obligations))
            if (!obligations.isNullOrEmpty()) {
                commonValid[id] = graph.selection(conjoinLogical(obligations), unit, zero)
            }
        }
        for (row in logicalRows) captureDefinitions(row, validityCollector = null)
        extensions += logicalRows.map { it.value.formula }.liftLogicalSource(::capture, ::isRealColumn, stop)
        val rows = source.rowValues.mapIndexed { index, row ->
            stop.polynomialSourceCheckpoint(1L + row.termValues.size)
            val body = bodies[index]
            val complementarity = bounds[index].complementarity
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
        val lifted = graph.finish(rows, cost, extensions = extensions)
        if (lifted.definitions.isNotEmpty()) return lifted
        return QuadraticSourceProblem(lifted.linearized, lifted.linearized, emptyList())
    }
}

internal sealed interface NlUnaryOperation {
    data object PrincipalRoot : NlUnaryOperation
    data object Exponential : NlUnaryOperation
    data object Logarithm : NlUnaryOperation
    data class Circular(val function: CircularFunction) : NlUnaryOperation
    data class Elementary(val function: SourceElementaryFunction) : NlUnaryOperation
}

internal sealed class NlNumericalDefinition(
    val id: Int,
    val operands: List<PolynomialExpression>,
    val conditions: List<PolynomialRealFormula> = emptyList(),
    total: Boolean = false,
) : NlDomain(total) {
    sealed class Partial(
        id: Int,
        operands: List<PolynomialExpression>,
        conditions: List<PolynomialRealFormula> = emptyList(),
    ) : NlNumericalDefinition(id, operands, conditions)

    class Quotient(id: Int, val numerator: PolynomialExpression, val denominator: PolynomialExpression) :
        Partial(id, listOf(numerator, denominator))

    class Unary(id: Int, val operation: NlUnaryOperation, val argument: PolynomialExpression) :
        Partial(id, listOf(argument))

    class Atan2(
        id: Int,
        val ordinate: PolynomialExpression,
        val abscissa: PolynomialExpression,
        val negativeZeroOrdinate: PolynomialRealFormula?,
        val negativeZeroAbscissa: PolynomialRealFormula?,
    ) : NlNumericalDefinition(id, listOf(ordinate, abscissa), listOfNotNull(negativeZeroOrdinate, negativeZeroAbscissa))

    class Domain(id: Int, val condition: PolynomialRealFormula) : Partial(id, emptyList(), listOf(condition))

    class Extremum(id: Int, operands: List<PolynomialExpression>, val maximum: Boolean) :
        NlNumericalDefinition(id, operands, total = true)

    class Selection(
        id: Int,
        val condition: PolynomialRealFormula,
        val whenTrue: PolynomialExpression,
        val whenFalse: PolynomialExpression,
    ) : NlNumericalDefinition(id, listOf(whenTrue, whenFalse), listOf(condition), total = true)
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
    val nonzero = columnComparison(column, PolynomialRelation.NE)
    return if (implication) implyLogical(this, nonzero) else conjoinLogical(listOf(this, nonzero))
}

private fun SemanticRational.subtract(value: BigFraction): SemanticRational =
    (fraction() - value).semantic()
