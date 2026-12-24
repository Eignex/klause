package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.unaryMinus

// Link working coordinates after source tolerances have been applied to declarations and row sides.
internal fun lowerQuadraticSource(
    source: QuadraticSourceProblem,
    working: LinearSourceProblem,
    settings: ProblemSettings,
    stop: ExecutionControl,
    allowBooleanIndicators: Boolean = true,
): LinearSourceView? {
    if (stop()) return null
    val columns = working.variableValues.toMutableList()
    val names = columns.mapTo(HashSet()) { it.name }
    val needsRanges = source.functions.any { it is SourceRationalPower } || source.definitions.any {
        it is QuadraticSourceDefinition.Reciprocal || it is QuadraticSourceDefinition.PrincipalRoot ||
            it is QuadraticSourceDefinition.Extremum || it is QuadraticSourceDefinition.Selection ||
            it is QuadraticSourceDefinition.Logarithm || it is QuadraticSourceDefinition.Circular ||
            it is QuadraticSourceDefinition.Atan2 || it is QuadraticSourceDefinition.Elementary
    }
    val nonlinearRanges = if (needsRanges) QuadraticSourceRanges(columns) else null
    for (function in source.functions) {
        if (function is SourceRationalPower && function.logarithmic && !columns[function.input].integer) {
            stop.charge(1L)
            if (stop()) return null
            nonlinearRanges?.seedColumn(function.input)
        }
    }
    fun realColumn(): Int {
        val id = columns.size
        var name = "_quadratic$id"
        while (!names.add(name)) name += "_"
        columns += LinearSourceVariable(name, integer = false)
        return id
    }
    val unit by lazy {
        val id = realColumn()
        columns[id] = columns[id].copy(lower = SemanticRational.ONE, upper = SemanticRational.ONE)
        nonlinearRanges?.seedColumn(id)
        id
    }
    val links = ArrayList<LinearSourceRow>()
    val integers = HashMap<Int, Int>()
    fun realOperand(id: Int): Int {
        if (!columns[id].integer) return id
        return integers.getOrPut(id) {
            val real = realColumn()
            nonlinearRanges?.seedColumn(real, id)
            val terms = listOf(LinearSourceTerm(id, SemanticRational.ONE), LinearSourceTerm(real, NEGATIVE_ONE))
            links += LinearSourceRow(terms, SemanticRational.ZERO, SemanticRational.ZERO)
            real
        }
    }
    fun link(target: Int, terms: List<LinearSourceTerm>, constant: SemanticRational) {
        val bound = SemanticRational.of(-constant.numerator, constant.denominator)
        links += LinearSourceRow(terms + LinearSourceTerm(target, NEGATIVE_ONE), bound, bound)
    }
    val products = ArrayList<QuadraticSourceDefinition.Product>()
    val exponentials = ArrayList<QuadraticSourceDefinition.Exponential>()
    val circulars = ArrayList<QuadraticSourceDefinition.Circular>()
    val angles = ArrayList<QuadraticSourceDefinition.Atan2>()
    val elementaries = ArrayList<QuadraticSourceDefinition.Elementary>()
    val hardExtensions = ArrayList<LinearSourceExtension>()
    for (definition in source.definitions) {
        stop.charge(1L)
        if (stop()) return null
        nonlinearRanges?.seed(definition, stop)
        when (definition) {
            is QuadraticSourceDefinition.Product -> products += definition.copy(
                left = realOperand(definition.left), right = realOperand(definition.right),
            )
            is QuadraticSourceDefinition.Affine -> {
                val boundedLiteral = definition.terms.isEmpty() && source.semantics.relaxesFeasibility &&
                    nonlinearRanges?.projected?.containsKey(definition.result) == true
                if (!boundedLiteral) link(definition.result, definition.terms, definition.constant)
            }
            is QuadraticSourceDefinition.PrincipalRoot -> {
                val root = definition.result
                links += LinearSourceRow(listOf(LinearSourceTerm(root, SemanticRational.ONE)),
                    SemanticRational.ZERO, null)
                products += QuadraticSourceDefinition.Product(root, root, realOperand(definition.radicand))
            }

            is QuadraticSourceDefinition.Reciprocal -> products += QuadraticSourceDefinition.Product(
                realOperand(definition.argument), definition.result, unit,
            )

            is QuadraticSourceDefinition.Exponential -> exponentials += definition.copy(
                argument = realOperand(definition.argument),
            )

            is QuadraticSourceDefinition.Logarithm -> exponentials += QuadraticSourceDefinition.Exponential(
                definition.result, realOperand(definition.argument),
            )

            is QuadraticSourceDefinition.Circular -> circulars += definition.copy(
                argument = realOperand(definition.argument),
            )

            is QuadraticSourceDefinition.Elementary -> elementaries += definition.copy(
                argument = realOperand(definition.argument),
            )

            is QuadraticSourceDefinition.Atan2 -> angles += definition.copy(
                ordinate = realOperand(definition.ordinate), abscissa = realOperand(definition.abscissa),
            )

            is QuadraticSourceDefinition.Selection -> {
                stop.charge(definition.condition.nodes.size.toLong())
                if (stop()) return null
                hardExtensions += definition.logicalLink()
            }

            is QuadraticSourceDefinition.Extremum -> {
                val operands = definition.operands.map {
                    stop.charge(1L)
                    if (stop()) return null
                    LinearSourceExtension.Extremum.Operand(it)
                }
                hardExtensions += LinearSourceExtension.Extremum(definition.result, operands, null, definition.maximum)
            }
        }
    }
    for (function in source.functions) {
        if (function !is SourceLogisticFunction) continue
        stop.charge(1L)
        if (stop()) return null
        nonlinearRanges?.seedLogistic(function, stop)
    }
    val argumentsByImage = HashMap<Int, Int>()
    for (definition in exponentials) {
        stop.charge(1L)
        if (stop()) return null
        val first = argumentsByImage.getOrPut(definition.result) { definition.argument }
        if (first != definition.argument) {
            // Equal exponential images imply equal arguments even when the image is below the float range.
            link(definition.argument, listOf(LinearSourceTerm(first, SemanticRational.ONE)), SemanticRational.ZERO)
        }
    }
    val objectiveColumn = working.objective?.let { objective ->
        val id = realColumn()
        link(id, objective.termValues, objective.constant)
        id
    }
    val linked = LinearSourceProblem(columns, working.rowValues + source.hardRows + links, null, working.semantics,
        working.binaryColumns, working.extensions)
    val view = lowerLinearSource(linked, settings, numerical = false, stop, allowIntegralRealBounds = false,
        projectedRealBounds = nonlinearRanges?.projected.orEmpty(), hardExtensions = hardExtensions,
        allowBooleanIndicators = allowBooleanIndicators, sourceRowCount = working.rowValues.size) ?: return null
    fun real(id: Int): Int = Term.realVar(view.columns[id])
    val factors = products.map { product ->
        stop.charge(1L)
        if (stop()) return null
        Product.real(real(product.left), real(product.right), real(product.result))
    }
    val objective = objectiveColumn?.let { column ->
        val id = real(column)
        LinearObjectiveSpec(realCoefficients = DoubleArray(view.model.numRealVars) { if (it == id) 1.0 else 0.0 })
    }
    val model = view.model.withFactors(view.model.factors.toList() + factors)
    return LinearSourceView(view.source, model, objective, view.columns, view.sourceIntegerCoordinates,
        view.sourceRealCoordinates, view.exact, view.constraintsExact, BigFraction.ONE, model.numFactors,
        exponentials.map { it.copy(argument = real(it.argument), result = real(it.result)) },
        circulars.map { it.copy(argument = real(it.argument), result = real(it.result)) },
        angles.map {
            it.copy(ordinate = real(it.ordinate), abscissa = real(it.abscissa),
                negativeZeroOrdinate = it.negativeZeroOrdinate?.let(::real),
                negativeZeroAbscissa = it.negativeZeroAbscissa?.let(::real), result = real(it.result))
        },
        elementaries.map { it.copy(argument = real(it.argument), result = real(it.result)) },
        sourceRowByFactor = view.sourceRowByFactor)
}

private val NEGATIVE_ONE = SemanticRational.ofLong(-1L)
