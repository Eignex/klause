package com.eignex.klause.lp.optimization

import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.lp.cut.SourceModelCuts
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.rows.sortedRowColumns

internal class LinearAuthorityTemplate private constructor(
    private val source: SourceProofContext,
    val numeric: SourceProofContext,
    val coordinates: List<SourceCoordinate>,
    val indices: Map<SourceCoordinate, Int>,
    val rows: List<ExactRationalInequality>,
    val cuts: SourceModelCuts?,
) {
    fun matches(other: SourceProofContext): Boolean = source.scope.revision == other.scope.revision &&
        source.scope.objective == other.scope.objective &&
        source.scope.condition.bools == other.scope.condition.bools && source.hasSameLinearData(other)

    companion object {
        fun prepare(
            source: SourceProofContext,
            cancellation: ExecutionControl,
            cuts: Boolean = false,
            onCutWork: (Long) -> Unit = {},
        ): LinearAuthorityTemplate? {
            val numeric = source.numericContext()
            val coordinates = source.numericCoordinates()
            val indices = coordinates.withIndex().associate { it.value to it.index }
            val rows = ArrayList<ExactRationalInequality>()
            for (premise in numeric.premises.values) {
                if (cancellation()) return null
                rows += premise.inequality.row(coordinates, indices)
            }
            val separated = if (cuts) {
                SourceModelCuts.prepare(numeric, cancellation, onWork = onCutWork) ?: return null
            } else null
            return LinearAuthorityTemplate(source, numeric, coordinates, indices, rows, separated)
        }
    }
}

internal fun SourceInequality.row(
    coordinates: List<SourceCoordinate>,
    indices: Map<SourceCoordinate, Int>,
): ExactRationalInequality {
    val terms = coefficients
    val columns = sortedRowColumns(terms, columnOf = { indices.getValue(it) })
    return ExactRationalInequality(
        columns,
        List(columns.size) { terms.getValue(coordinates[columns[it]]) },
        rhs,
        strict,
    )
}
