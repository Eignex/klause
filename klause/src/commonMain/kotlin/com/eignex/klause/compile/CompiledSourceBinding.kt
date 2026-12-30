package com.eignex.klause.compile

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.FloatRepresentation
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.affineObjectiveOrNull
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.validation.finite.verifyOpenWitness
import com.eignex.klause.util.ExecutionControl

internal class CompiledSourceBinding(
    val originalProblem: Problem,
    integerNames: Map<String, Int>,
    realNames: Map<String, Int>,
    representations: Map<String, FloatRepresentation> = emptyMap(),
) {
    val integerNames = integerNames.toMap()
    val realNames = realNames.toMap()
    private val declaredRepresentations = representations.toMap()

    fun attachment(): SourceAttachment = SourceAttachment(originalProblem)

    fun floatRepresentations(): Map<String, FloatRepresentation> = declaredRepresentations.toMap()

    fun isOriginal(sample: Sample): Boolean {
        val frame = sample.coordinateFrame
        if (frame === originalProblem) return true
        require(frame == null) {
            "assignment belongs to a different compiled coordinate frame"
        }
        return false
    }

    fun bindOriginalSample(sample: Sample, cancellation: ExecutionControl): Sample? {
        val frame = sample.coordinateFrame
        require(frame == null || frame === originalProblem) { "source assignment retains a foreign coordinate frame" }
        if (cancellation()) return null
        if (verifyOpenWitness(originalProblem, sample, cancellation) !is Verification.Accepted) return null
        if (cancellation()) return null
        return sample.withCoordinateFrame(originalProblem)
    }

    fun paired(objective: LinearObjective): LinearObjective {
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
