package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.realProblem
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.neighborhood.JointLinearRepair
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertNotNull

// An integer column from zero to `integerUpper` and a real column, joined by the row `integer - real op 0`.
internal fun joinedColumns(
    op: LinearOp,
    integerUpper: Long,
    realLower: Double,
    realUpper: Double,
    numBoolVars: Int = 0,
): Problem = realProblem(
    Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), op, 0.0),
    numBoolVars = numBoolVars,
    intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(integerUpper), null, null),
    realLower = doubleArrayOf(realLower),
    realUpper = doubleArrayOf(realUpper),
)

internal fun Problem.minimizedSource(objective: LinearObjective): SourceProofContext =
    assertNotNull(linearAuthorityContext(objective, ObjectiveSense.MINIMIZE, ExecutionControl.Never))

// Checks `condition` and repeats a paused check up to 64 times.
internal fun JointLinearRepair.checkRepeatedly(
    condition: ExactNeighborhoodCondition,
    cancellation: ExecutionControl = ExecutionControl.Never,
): ExactNeighborhoodResult {
    var result = check(condition, cancellation)
    repeat(64) { if (result == ExactNeighborhoodResult.Paused) result = check(condition, cancellation) }
    return result
}
