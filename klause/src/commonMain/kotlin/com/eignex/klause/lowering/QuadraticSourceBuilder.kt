package com.eignex.klause.lowering

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.ir.SourceFunctionResult
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// Appends a free real column whose name is added to `names`, the names already taken.
internal fun MutableList<LinearSourceVariable>.addRealColumn(names: MutableSet<String>): Int {
    val id = size
    var name = "_quadratic$id"
    while (!names.add(name)) name += "_"
    this += LinearSourceVariable(name, integer = false)
    return id
}

internal class QuadraticSourceBuilder(private val source: LinearSourceProblem) {
    private val columns = source.variableValues.toMutableList()
    private val indices = columns.mapIndexed { index, column -> column.name to index }.toMap()
    private val names = columns.mapTo(HashSet()) { it.name }
    private val products = HashMap<Pair<Int, Int>, Int>()
    private val definitions = ArrayList<QuadraticSourceDefinition>()
    private val hardRows = ArrayList<LinearSourceRow>()

    fun column(name: String): Int? = indices[name]

    fun columnLower(column: Int): SemanticRational? = columns.getOrNull(column)?.lower

    fun singletonDeclarations(stop: ExecutionControl): SingletonSourceDeclarations =
        SingletonSourceDeclarations(source, stop)

    fun numericalDeclaration(column: Int): LinearSourceVariable {
        val tolerance = checkNotNull(source.semantics.effective.feasibilityTolerance)
        return source.variableValues[column].numericalDeclarationBand(
            BigFraction.of(tolerance.absolute.numerator, tolerance.absolute.denominator),
            BigFraction.of(tolerance.relative.numerator, tolerance.relative.denominator),
            column in source.binaryColumns,
        )
    }

    private val binaryTolerance: Boolean =
        source.semantics.effective.feasibilityTolerance?.let {
            it.absolute < SemanticRational.ONE && it.relative < SemanticRational.ONE
        } ?: true

    private fun isBinaryColumn(column: Int): Boolean {
        if (column in source.binaryColumns) return true
        if (!binaryTolerance || column !in source.variableValues.indices) return false
        val variable = source.variableValues[column]
        if (!variable.integer) return false
        val lo = variable.lower ?: return false
        val hi = variable.upper ?: return false
        return lo >= SemanticRational.ZERO && hi <= SemanticRational.ONE
    }

    fun product(left: Int, right: Int): Int {
        if (left == right && isBinaryColumn(left)) return left
        val pair = minOf(left, right) to maxOf(left, right)
        return products.getOrPut(pair) { add(QuadraticSourceDefinition.Product(left, right, columns.size)) }
    }

    fun affine(terms: List<LinearSourceTerm>, constant: SemanticRational): Int =
        add(QuadraticSourceDefinition.Affine(columns.size, terms, constant))

    fun principalRoot(radicand: Int): Int = add(QuadraticSourceDefinition.PrincipalRoot(radicand, columns.size))

    fun reciprocal(argument: Int): Int = add(QuadraticSourceDefinition.Reciprocal(argument, columns.size))

    fun exponential(argument: Int): Int = add(QuadraticSourceDefinition.Exponential(argument, columns.size))

    fun logarithm(argument: Int): Int = add(QuadraticSourceDefinition.Logarithm(argument, columns.size))

    fun circular(function: CircularFunction, argument: Int): Int =
        add(QuadraticSourceDefinition.Circular(function, argument, columns.size))

    fun elementary(function: SourceElementaryFunction, argument: Int): Int =
        add(QuadraticSourceDefinition.Elementary(function, argument, columns.size))

    fun atan2(ordinate: Int, abscissa: Int, negativeZeroOrdinate: Int?, negativeZeroAbscissa: Int?): Int =
        add(QuadraticSourceDefinition.Atan2(
            ordinate, abscissa, negativeZeroOrdinate, negativeZeroAbscissa, columns.size,
        ))

    fun selection(condition: LinearSourceExtension.Logical, whenTrue: Int, whenFalse: Int): Int =
        if (whenTrue == whenFalse) whenTrue
        else add(QuadraticSourceDefinition.Selection(condition, whenTrue, whenFalse, columns.size))

    fun extremum(operands: List<Int>, maximum: Boolean): Int =
        operands.singleOrNull() ?: add(QuadraticSourceDefinition.Extremum(columns.size, operands, maximum))

    private fun add(definition: QuadraticSourceDefinition): Int {
        definitions += definition
        return realColumn()
    }

    fun realColumn(): Int = columns.addRealColumn(names)

    fun constrain(column: Int, lower: SemanticRational?, upper: SemanticRational? = null) {
        hardRows += LinearSourceRow(listOf(LinearSourceTerm(column, SemanticRational.ONE)), lower, upper)
    }

    fun equate(left: Int, right: Int) {
        val terms = listOf(LinearSourceTerm(left, SemanticRational.ONE),
            LinearSourceTerm(right, SemanticRational.ofLong(-1L)))
        hardRows += LinearSourceRow(terms, SemanticRational.ZERO, SemanticRational.ZERO)
    }

    fun finish(
        rows: List<LinearSourceRow>,
        objective: LinearSourceObjective?,
        original: QuadraticSourceProblem? = null,
        functions: List<SourceNumericalFunction> = emptyList(),
        extensions: List<LinearSourceExtension> = source.extensions,
        functionResults: List<SourceFunctionResult> = original?.functionResults.orEmpty(),
    ): QuadraticSourceProblem {
        val lifted = LinearSourceProblem(columns, rows, objective, source.semantics, source.binaryColumns,
            extensions)
        return QuadraticSourceProblem(source, original?.linearized ?: lifted, definitions, lifted, functions, hardRows,
            functionResults)
    }
}
