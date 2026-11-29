package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertIs

class AnchoredTourSeedTest {

    @Test
    fun `completes a fixed tour with many native auxiliary choices`() {
        val pairs = 66
        val factors = Array<Factor>(pairs) { pair ->
            Clause(intArrayOf(Lit.make(pair * 2, true), Lit.make(pair * 2 + 1, true)))
        }
        val problem = Problem.of(pairs * 2, 1, arrayOf(IntDomain(0, 20)), factors).bake()
        val pins = Assumptions.None.withInt(0, 10)
        val budget = TourSeedWork(ExecutionControl.Never, NodeBudget(10_000))

        val completed = completeWorkingTour(BacktrackSolver(problem), PropagationProblem(problem), pins, 0, budget)

        assertIs<SolveResult.Sat>(completed)
    }
}
