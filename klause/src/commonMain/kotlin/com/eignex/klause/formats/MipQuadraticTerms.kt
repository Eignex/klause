package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.lowering.QuadraticSourceActivities
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.QuadraticSourceTerm
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter

// Resolve terms as the activity visits them so named matrices need no second, indexed copy.
internal class MipQuadraticTerms<T>(
    val objective: List<T>,
    val row: (Int) -> List<T>?,
    val resolve: QuadraticSourceBuilder.(row: Int?, term: T) -> QuadraticSourceTerm?,
)

internal fun <T> LinearSourceProblem.captureMipQuadratics(
    terms: MipQuadraticTerms<T>,
    stop: ExecutionControl,
    foldDeclarations: Boolean,
    functions: List<MipFunctionalConstraint> = emptyList(),
    expressions: MipExpressionSections? = null,
): QuadraticSourceProblem? {
    if (stop()) return null
    val expansion = QuadraticSourceBuilder(this)
    val activities = QuadraticSourceActivities(this, expansion, stop, foldDeclarations)
    val rows = rowValues.mapIndexed { index, row ->
        if (stop.stoppedAfter()) return null
        val products = terms.row(index) ?: return@mapIndexed row
        activities.row(row, products) { terms.resolve(expansion, index, it) } ?: return null
    }
    val cost = objective?.let { original ->
        activities.objective(original, terms.objective) { terms.resolve(expansion, null, it) } ?: return null
    }
    return expansion.finishMipFunctionSource(rows, cost, extensions, functions, stop, expressions)
        ?.takeUnless { stop() }
}

internal inline fun <T> List<LinearSourceVariable>.mapMipColumns(
    coordinates: IntArray,
    stop: ExecutionControl,
    transform: (String, Int) -> T,
): List<T>? {
    return mapIndexed { index, variable ->
        if (stop.stoppedAfter()) return null
        transform(variable.name, coordinates[index])
    }
}
