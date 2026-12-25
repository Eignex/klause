package com.eignex.klause.solver.source

import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solver.objective.LinearObjective

/** Original objective captured by this source operation. */
val PreparedSourceInvocation.sourceObjective: LinearObjective? get() = request.objective

internal val PreparedSourceInvocation.sourceQuadraticObjective: QuadraticObjectiveSpec?
    get() = request.quadraticObjective

internal val PreparedSourceInvocation.workingLinearObjective: LinearObjective?
    get() = linearSource?.objective ?: factorQuadratic?.linearObjective ?: request.objective

/** Original direction captured independently of the engine's minimized objective. */
val PreparedSourceInvocation.maximizeSourceObjective: Boolean get() = request.maximize
