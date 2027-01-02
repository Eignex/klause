package com.eignex.klause.solver.source

import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.independentFactorGroups
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.theory.OpenTheoryRequest
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.ExecutionControl

internal class IndependentOpenComponent(
    val projection: IndependentSourceProjection,
    val request: OpenTheoryRequest,
)

internal fun PreparedFactorProjections.independentOpenComponents(
    stop: ExecutionControl,
    acceptsFactor: (Int) -> Boolean = { true },
): List<IndependentOpenComponent>? {
    val connected = independentFactorGroups(stop) ?: return null
    if (connected.isEmpty()) return emptyList()
    val groups = connected.filter { indices -> indices.all { !stop() && acceptsFactor(it) } }
    if (stop()) return null
    if (groups.isEmpty()) return emptyList()
    val projections = projectBlocks(groups, stop, includeUnused = false) ?: return null
    val requests = ArrayList<IndependentOpenComponent>()
    for (component in projections) {
        if (stop()) return null
        val model = component.selection.problem
        val plan = model.componentPlan(component.selection, cancellation = stop)
        if (plan.encodingDecline == EncoderDecline.RESOURCE || stop()) return null
        if (plan.hasTheoryComponent) {
            requests += IndependentOpenComponent(component,
                OpenTheoryRequest(model, componentPlan = plan, presolveCancellation = stop))
        }
    }
    return requests
}
