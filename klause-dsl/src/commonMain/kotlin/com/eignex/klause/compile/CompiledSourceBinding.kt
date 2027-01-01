package com.eignex.klause.compile

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.FloatRepresentation
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.affineObjectiveOrNull
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec

@InternalKlauseApi
class CompiledSourceBinding internal constructor(
    val originalProblem: Problem,
    integerNames: Map<String, Int>,
    realNames: Map<String, Int>,
    representations: Map<String, FloatRepresentation> = emptyMap(),
) {
    internal val integerNames = integerNames.toMap()
    internal val realNames = realNames.toMap()
    private val declaredRepresentations = representations.toMap()

    internal fun floatRepresentations(): Map<String, FloatRepresentation> = declaredRepresentations.toMap()

    internal fun isOriginal(sample: Sample): Boolean {
        val frame = sample.coordinateFrame
        if (frame === originalProblem) return true
        require(frame == null) {
            "assignment belongs to a different compiled coordinate frame"
        }
        return false
    }

    internal fun paired(objective: LinearObjective): LinearObjective {
        val integers = List<QuadraticVariable?>(originalProblem.numIntVars) { QuadraticVariable.Int(SourceIntId(it)) }
        val reals = List<QuadraticVariable?>(originalProblem.numRealVars) { QuadraticVariable.Real(SourceRealId(it)) }
        val booleans = List<QuadraticVariable?>(originalProblem.numBoolVars) {
            QuadraticVariable.Bool(SourceBoolId(it))
        }
        return objective.paired(CompiledObjectivePairing.capture(this, booleans, integers, reals, objective))
    }

    fun originalObjective(objective: LinearObjective): QuadraticObjectiveSpec {
        val pairing = objective.sourcePairing
        if (pairing != null) {
            require(pairing.owner === this) { "objective belongs to a different compiled source" }
            return pairing.original(objective)
        }
        require(objective.boolWeightValues.size <= originalProblem.numBoolVars &&
            objective.intCoefficientValues.size <= originalProblem.numIntVars &&
            objective.realCoefficientValues.size <= originalProblem.numRealVars) {
            "unbound objective does not use original source coordinates"
        }
        return objective.toQuadraticObjectiveSpec()
    }

    fun openObjective(objective: LinearObjective): LinearObjective? {
        val original = originalObjective(objective)
        if (objective.sourcePairing == null) return objective
        return with(originalProblem) { original.affineObjectiveOrNull(numBoolVars, numIntVars, numRealVars) }
            ?.toLinearObjective()
    }
}
