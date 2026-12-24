package com.eignex.klause.solver.source

import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solver.objective.LinearObjective

/** Original objective captured by this source operation. */
val PreparedSourceInvocation.sourceObjective: LinearObjective? get() = request.objective

/** Original exact quadratic objective captured by this source operation. */
val PreparedSourceInvocation.sourceQuadraticObjective: QuadraticObjectiveSpec? get() = request.quadraticObjective

/** Original rational affine objective, before a working scale or private defining column. */
val PreparedSourceInvocation.sourceLinearObjective: LinearSourceObjective? get() =
    (source.originalSource as? com.eignex.klause.ir.LinearSourceProblem)?.objective

internal val PreparedSourceInvocation.workingLinearObjective: LinearObjective?
    get() = linearSource?.objective ?: factorQuadratic?.linearObjective ?: request.objective

/** Original direction captured independently of the engine's minimized objective. */
val PreparedSourceInvocation.maximizeSourceObjective: Boolean get() = request.maximize
