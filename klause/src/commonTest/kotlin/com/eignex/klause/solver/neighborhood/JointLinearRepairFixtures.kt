package com.eignex.klause.solver.neighborhood

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.check
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertEquals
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
    condition: NeighborhoodCondition,
    cancellation: ExecutionControl = ExecutionControl.Never,
): NeighborhoodResult {
    var result = check(condition, cancellation)
    repeat(64) { if (result == NeighborhoodResult.Paused) result = check(condition, cancellation) }
    return result
}

internal val unrestricted = NeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())

internal fun pinned(vararg pins: Pair<Int, BigFraction>): NeighborhoodCondition =
    mapOf(*pins).let { NeighborhoodCondition(emptyMap(), it, it) }

internal fun coupledBinaries(reals: Int): Problem = realProblem(
    Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
    Linear(intArrayOf(1), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
    intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(1, 1), null, null),
    realLower = DoubleArray(reals) { 0.5 },
    realUpper = DoubleArray(reals) { 1.0 },
)

internal fun disjointPairs(count: Int, op: LinearOp, realLower: Double): Problem = realProblem(
    *Array(count) { Linear(intArrayOf(it), doubleArrayOf(1.0), intArrayOf(it), doubleArrayOf(-1.0), op, 0.0) },
    intBounds = IntBounds.fromModelBounds(LongArray(count), LongArray(count) { 1L }, null, null),
    realLower = DoubleArray(count) { realLower },
    realUpper = DoubleArray(count) { 1.0 },
)

internal fun NeighborhoodAlns.minimizeToEnd(work: Long): MinimizeResult = use {
    while (!it.advance(ExecutionControl.Never, work)) Unit
    it.minimizeResult(TerminationReason.BudgetExhausted)
}

internal fun SourceProofContext.assertWitness(sample: Sample) =
    assertEquals(SourceEvidenceCheck.Checked, check(SourceClaim.Witness(sample), SourceDerivation.SourceWitness))
