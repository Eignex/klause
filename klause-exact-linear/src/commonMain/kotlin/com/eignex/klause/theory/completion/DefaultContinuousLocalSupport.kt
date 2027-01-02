package com.eignex.klause.theory.completion

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.relaxation.LpContinuousShiftSolver
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.search.ContinuousLocalSupport
import com.eignex.klause.solver.search.ContinuousShiftLpSolver
import com.eignex.klause.solver.search.HeldRealCompleter
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
open class DefaultContinuousLocalSupport(
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
) : ContinuousLocalSupport {
    override val supportsHeldCompletion: Boolean get() = true

    override fun createShiftSolver(problem: Problem): ContinuousShiftLpSolver =
        LpContinuousShiftSolver(problem)

    override fun openHeldCompletion(
        problem: Problem,
        held: (ExecutionControl) -> IntArray?,
        selection: PreparedFactorProjections?,
    ): HeldRealCompleter = HeldRealCompletion(
        problem,
        held,
        selection ?: problem.selectedEncoderProjections(),
        realArithmetic = realArithmetic,
    )

    @InternalKlauseApi
    companion object : DefaultContinuousLocalSupport()
}
