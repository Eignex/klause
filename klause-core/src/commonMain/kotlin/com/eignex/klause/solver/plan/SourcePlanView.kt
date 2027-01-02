package com.eignex.klause.solver.plan

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solver.objective.LinearObjective

@InternalKlauseApi
class SourcePlanView(
    val planIdentity: Any,
    val originalSource: Any,
    val model: Problem? = null,
    val objective: LinearObjective? = null,
    val sourceLinearObjective: LinearSourceObjective? = null,
    val quadraticObjective: QuadraticObjectiveSpec? = null,
    val quadraticSense: ObjectiveSense? = null,
    val maximize: Boolean = false,
    val sourceBoolCount: Int = 0,
    val sourceIntCount: Int = 0,
    val sourceRealCount: Int = 0,
) {
    fun samePlan(other: SourcePlanView?): Boolean = other != null && planIdentity === other.planIdentity
}
