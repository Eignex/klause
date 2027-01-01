package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective

/** A presolve transformation together with its solution reconstruction. */
class Presolved(
    /** The transformed model. */
    val problem: BakedProblem,
    /** Reconstructs a transformed-model sample in the original variable space. */
    val reconstruct: (Sample) -> Sample,
    /** Problem-stage passes that changed the model, in first-fire order. */
    val passesFired: List<PresolvePass> = emptyList(),
    /** Whether presolve proved the input infeasible. */
    val infeasible: Boolean = false,
) {
    /** Objective over [problem], when a pass substituted an objective coordinate. */
    var objective: LinearObjective? = null
        internal set

    @InternalKlauseApi
    var mapping: SourceMapping =
        SourceMapping(problem, problem, TransformationGuarantees.IDENTITY, lift = reconstruct)
}

@InternalKlauseApi
class SourcePresolved(
    // The input itself when no pass fired.
    val problem: Problem,
    // In first-fire order.
    val passesFired: List<PresolvePass> = emptyList(),
    val infeasible: Boolean = false,
    // Recovers eliminated columns in reverse transformation order.
    val rebuild: SourceRebuilds = SourceRebuilds.NONE,
    val objective: LinearObjective? = null,
    // Constant objective shift accumulated by numerical real-column substitution.
    val objectiveAdjustment: ObjectiveAdjustment = ObjectiveAdjustment(),
    // For each surviving factor index in [problem], its originating factor index in the input, or -1 if synthesized.
    val sourceFactorIds: IntArray? = null,
)

@InternalKlauseApi
fun IntDomain.narrowedTo(lower: Long, upper: Long): IntDomain? {
    if (lower <= min && upper >= max) return this
    if (lower > upper || lower > max || upper < min) return null
    val raised = withMinAtLeast(lower)
    return if (raised.min > upper) null else raised.withMaxAtMost(upper)
}
