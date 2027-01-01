package com.eignex.klause.solver.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.QuadraticEngineSource
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective

@InternalKlauseApi
class QuadraticEngineInvocation(
    val source: QuadraticEngineSource,
    val objective: QuadraticObjectiveSpec,
    val sense: ObjectiveSense,
    val condition: SourceCondition,
    val affineObjective: LinearObjective? = null,
) {
    fun matches(other: QuadraticEngineInvocation): Boolean = sameSourceObjective(other) && condition == other.condition

    fun sameSourceObjective(other: QuadraticEngineInvocation): Boolean = when (val original = source) {
        is QuadraticEngineSource.ExactIr ->
            (other.source as? QuadraticEngineSource.ExactIr)?.problem === original.problem
        is QuadraticEngineSource.Polynomial ->
            (other.source as? QuadraticEngineSource.Polynomial)?.problem === original.problem
        is QuadraticEngineSource.NonlinearInteger ->
            (other.source as? QuadraticEngineSource.NonlinearInteger)?.problem === original.problem
    } && objective === other.objective && affineObjective === other.affineObjective && sense == other.sense

    fun matchesModel(model: ModelIdentity): Boolean = when (val original = source) {
        is QuadraticEngineSource.ExactIr -> model.matches(ModelIdentity.of(original.problem, objective))
        is QuadraticEngineSource.Polynomial -> model.matches(ModelIdentity.of(original.problem, objective))
        is QuadraticEngineSource.NonlinearInteger -> model.matches(ModelIdentity.of(original.problem, objective))
    }
}
