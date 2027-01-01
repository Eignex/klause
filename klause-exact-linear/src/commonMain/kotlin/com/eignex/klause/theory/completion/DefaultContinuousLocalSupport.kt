package com.eignex.klause.theory.completion

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.relaxation.LpContinuousShiftSolver
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.search.ContinuousLocalSupport
import com.eignex.klause.solver.search.ContinuousShiftLpSolver
import com.eignex.klause.solver.search.HeldRealCompleter
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
object DefaultContinuousLocalSupport : ContinuousLocalSupport {
    override val supportsHeldCompletion: Boolean get() = true

    override fun createShiftSolver(problem: Problem): ContinuousShiftLpSolver =
        LpContinuousShiftSolver(problem)

    override fun openHeldCompletion(
        problem: Problem,
        held: (ExecutionControl) -> IntArray?,
        selection: PreparedFactorProjections?,
    ): HeldRealCompleter =
        HeldRealCompletion(problem, held, selection ?: problem.selectedEncoderProjections())
}
