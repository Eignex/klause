package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.plan.SourcePlanView

@InternalKlauseApi
class SourceWorkerBinding(
    val model: ModelIdentity,
    val invocation: EngineInvocation? = null,
    val sharingInvocation: EngineInvocation? = null,
    val scope: SourceScope? = invocation?.scope,
    val provesResults: Boolean = true,
    val preparedPlan: SourcePlanView? = invocation?.preparedPlan,
    val quadraticInvocation: QuadraticEngineInvocation? = null,
) {
    constructor(
        invocation: EngineInvocation,
        sharingInvocation: EngineInvocation? = null,
        provesResults: Boolean = true,
    ) : this(invocation.model, invocation, sharingInvocation, provesResults = provesResults)

    init {
        val quadratic = quadraticInvocation
        if (quadratic != null) {
            require(invocation == null) { "worker has incompatible execution bindings" }
            require(quadratic.matchesModel(model)) { "quadratic producer differs from the worker model" }
            val plan = requireNotNull(preparedPlan) { "quadratic producer has another source plan" }
            require(quadratic.matchesModel(ModelIdentity.of(plan.originalSource, quadratic.objective))) {
                "quadratic producer has another source plan"
            }
            require(plan.quadraticObjective == null || (plan.quadraticObjective === quadratic.objective &&
                plan.quadraticSense == quadratic.sense)) {
                "quadratic producer has another source objective or direction"
            }
        }
        require(sharingInvocation == null || invocation != null) { "sharing requires an actual producer invocation" }
        require(invocation == null || model.matches(invocation.model)) { "producer differs from the worker model" }
        require(invocation == null || scope == invocation.scope) { "producer has another source scope" }
        require(invocation == null || preparedPlan?.samePlan(invocation.preparedPlan) == true) {
            "producer has another source plan"
        }
        require(sharingInvocation == null || model.matches(sharingInvocation.model)) {
            "sharing differs from the worker model"
        }
        require(sharingInvocation == null || preparedPlan?.samePlan(sharingInvocation.preparedPlan) == true) {
            "sharing has another source plan"
        }
    }

    fun matches(other: SourceWorkerBinding): Boolean = model.matches(other.model) &&
        ((preparedPlan == null && other.preparedPlan == null) || preparedPlan?.samePlan(other.preparedPlan) == true) &&
        scope == other.scope && provesResults == other.provesResults &&
        invocation.sameAs(other.invocation) && sharingInvocation.sameAs(other.sharingInvocation) &&
        (if (quadraticInvocation == null) other.quadraticInvocation == null else
            other.quadraticInvocation?.let(quadraticInvocation::matches) == true)

    private fun EngineInvocation?.sameAs(other: EngineInvocation?): Boolean =
        if (this == null) other == null else other != null && matches(other)
}
