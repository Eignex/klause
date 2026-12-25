package com.eignex.klause.count

import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl

// count is the number of distinct projections observed, capped at cap + 1; capped means more than cap were found.
// complete means enumeration certified exhaustion; otherwise the count is only a lower bound. indeterminate marks a
// cell whose search exhausted with an undecided leaf rather than hitting a budget or cap. representatives holds one
// decoded sample per distinct projection, which UniGen draws from.
internal data class CellResult(
    val count: Int,
    val capped: Boolean,
    val representatives: List<Sample>,
    val complete: Boolean,
    val indeterminate: Boolean = false,
)

internal fun cellCount(
    ctx: CellContext,
    hashes: List<Xor>,
    cap: Int,
    cancellation: ExecutionControl = ExecutionControl.Never,
): CellResult = ctx.countCell(hashes, cap, cancellation = cancellation)

internal fun Problem.allBoolVars(): IntArray = IntArray(numBoolVars) { it }
