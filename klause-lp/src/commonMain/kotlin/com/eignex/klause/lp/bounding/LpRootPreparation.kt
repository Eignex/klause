package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
fun LpEngine.harvestRootRelaxation(token: ExecutionControl): CpToLpRelaxation? {
    rootBoundBeforeSchedulingCuts = null
    val relaxer = lpRelaxer ?: return null
    val gomory = params.lpPlan.gomoryEnabled
    val mir = params.lpPlan.mirEnabled
    if (params.lpPlan.rootCutHarvest && (lpSeparators.isNotEmpty() || gomory || mir)) {
        val session = PropagationSession(problem, token)
        cutPool.addAll(harvestRootCuts(relaxer, session, lpSeparators, gomory, mir, token))
        primalPropagationWork += session.work
        sink.lp.observeCuts(lpGlobalCuts.size)
    }
    return relaxer
}
