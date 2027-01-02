package com.eignex.klause.solver.theory
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.SourceRealCoordinate
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchExactAlgebraicRealValue
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealExpressionValue
import com.eignex.klause.solver.search.SearchExactRealValue

internal class SourceWitnessAssembler(
    private val source: Problem,
    private val originalSource: Problem = source,
) {
    fun assemble(model: AssembledSearchModel, mapping: SourceMapping): OpenTheoryAssignment? {
        if (mapping.target !== source || mapping.source !== originalSource ||
            mapping.source.numBoolVars != source.numBoolVars ||
            mapping.source.numIntVars != source.numIntVars || mapping.source.numRealVars != source.numRealVars ||
            !model.numericCoordinatesFit(source.numIntVars, source.numRealVars)
        ) return null
        val bools = BooleanArray(source.numBoolVars) { model.valueOf(SearchBoolValue(it)) ?: return null }
        val ints = Array(source.numIntVars) {
            model.valueOf(SearchExactIntValue(SourceIntId(it))) ?: return null
        }
        val reals = List(source.numRealVars) { variable ->
            val rational = model.valueOf(SearchExactRealValue(SourceRealId(variable)))
            val algebraic = model.valueOf(SearchExactAlgebraicRealValue(SourceRealId(variable)))
            val expression = model.valueOf(SearchExactRealExpressionValue(SourceRealId(variable)))
            var representations = 0
            if (rational != null) representations++
            if (algebraic != null) representations++
            if (expression != null) representations++
            if (representations != 1) return null
            when {
                rational != null -> SourceRealCoordinate.Rational(rational)
                algebraic != null -> SourceRealCoordinate.Algebraic(algebraic)
                else -> SourceRealCoordinate.Expression(requireNotNull(expression))
            }
        }
        return mapping.lift(SourceCoordinateWitness(bools, ints, reals))
    }
}
