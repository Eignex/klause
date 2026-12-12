package com.eignex.klause.lowering

import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceNumericalFunction

internal class QuadraticSourceBuilder(private val source: LinearSourceProblem) {
    private val columns = source.variableValues.toMutableList()
    private val indices = columns.mapIndexed { index, column -> column.name to index }.toMap()
    private val names = columns.mapTo(HashSet()) { it.name }
    private val products = HashMap<Pair<Int, Int>, Int>()
    private val definitions = ArrayList<QuadraticSourceDefinition>()

    fun column(name: String): Int? = indices[name]

    fun product(left: Int, right: Int): Int {
        val pair = minOf(left, right) to maxOf(left, right)
        return products.getOrPut(pair) { add(QuadraticSourceDefinition.Product(left, right, columns.size)) }
    }

    fun affine(terms: List<LinearSourceTerm>, constant: SemanticRational): Int =
        add(QuadraticSourceDefinition.Affine(columns.size, terms, constant))

    fun principalRoot(radicand: Int): Int = add(QuadraticSourceDefinition.PrincipalRoot(radicand, columns.size))

    private fun add(definition: QuadraticSourceDefinition): Int {
        val id = definition.result
        var name = "_quadratic$id"
        while (!names.add(name)) name += "_"
        columns += LinearSourceVariable(name, integer = false)
        definitions += definition
        return id
    }

    fun finish(
        rows: List<LinearSourceRow>,
        objective: LinearSourceObjective?,
        original: QuadraticSourceProblem? = null,
        functions: List<SourceNumericalFunction> = emptyList(),
    ): QuadraticSourceProblem {
        val lifted = LinearSourceProblem(columns, rows, objective, source.semantics, source.binaryColumns,
            source.extensions)
        return QuadraticSourceProblem(source, original?.linearized ?: lifted, definitions, lifted, functions)
    }
}
