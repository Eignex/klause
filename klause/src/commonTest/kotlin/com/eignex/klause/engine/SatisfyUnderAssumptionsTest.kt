package com.eignex.klause.engine

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SatisfyResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SatisfyUnderAssumptionsTest {

    @Test
    fun `generic core minimization should retain pins shadowing parameter restrictions`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 2),
        ).bake()
        val delegate = BacktrackSolver(problem)
        val solver = object : Solver<BacktrackParams> by delegate {}
        val assumptions = Assumptions(ints = mapOf(0 to 1L, 1 to 0L))
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions.None.withTightenedMin(0, 3L))

        val result = solver.satisfyUnderAssumptions(assumptions, params, minimizeCore = true)

        val core = assertIs<SatisfyResult.UnsatUnderAssumptions>(result).core
        assertIs<SolveResult.Unsat>(delegate.solve(BacktrackParams(randomSeed = 0L, assumptions = core)))
    }

    @Test
    fun `bounds without exact pins should qualify infeasibility`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val assumptions = Assumptions.None.withTightenedMin(0, 2L)

        val result = BacktrackSolver(problem.bake()).satisfyUnderAssumptions(assumptions,
            BacktrackParams(randomSeed = 0L))

        assertEquals(assumptions, assertIs<SatisfyResult.UnsatUnderAssumptions>(result).core)
    }

    @Test
    fun `satisfy should return sat under consistent assumptions`() {
        val problem = Problem(numBoolVars = 2, numIntVars = 0, intDomains = emptyArray(), factors = emptyArray())
        val r = BacktrackSolver(problem.bake()).satisfyUnderAssumptions(
            Assumptions(bools = mapOf(0 to true)),
            BacktrackParams(randomSeed = 0L),
        )
        val sat = assertIs<SatisfyResult.Sat>(r)
        assertEquals(true, sat.sample.bools[0])
    }

    @Test
    fun `satisfy should project a seed conflict onto the conflicting assumptions`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, positive = true))))
        val r = BacktrackSolver(problem.bake()).satisfyUnderAssumptions(
            Assumptions(bools = mapOf(0 to false, 2 to true)),
            BacktrackParams(randomSeed = 0L),
        )
        val unsat = assertIs<SatisfyResult.UnsatUnderAssumptions>(r)
        val core = unsat.core
        assertTrue(0 in core.boolKeys.toList())
        assertEquals(false, core.boolValueOrNull(0))
        assertTrue(2 !in core.boolKeys.toList())
    }

    @Test
    fun `satisfy should return globally unsat without assumptions`() {
        val problem = boolProblem(
            1,
            Clause(intArrayOf(Lit.make(0, positive = true))),
            Clause(intArrayOf(Lit.make(0, positive = false))),
        )
        val r = BacktrackSolver(problem.bake()).satisfyUnderAssumptions(
            Assumptions.None,
            BacktrackParams(randomSeed = 0L),
        )
        assertIs<SatisfyResult.GloballyUnsat>(r)
    }

    @Test
    fun `solve should populate the assumption core from the failing pins`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))))
        val r = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(
                randomSeed = 0L,
                assumptions = Assumptions(bools = mapOf(0 to true, 1 to true, 2 to true)),
            ),
        )
        val unsat = assertIs<SolveResult.Unsat>(r)
        val ac = unsat.assumptionCore
        assertTrue(ac != null && !ac.isEmpty)
        assertEquals(true, ac.boolValueOrNull(0))
        assertEquals(true, ac.boolValueOrNull(1))
        assertTrue(2 !in ac.boolKeys.toList())
    }

    @Test
    fun `core minimization should drop the last unnecessary bool pin on an unconditionally unsat model`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
        ).bake()

        val result = StatelessSession(BacktrackSolver(problem)).use { session ->
            session.satisfyUnderAssumptions(
                Assumptions(bools = mapOf(2 to true)),
                BacktrackParams(randomSeed = 0L),
                minimizeCore = true,
            )
        }

        assertIs<SatisfyResult.GloballyUnsat>(result)
    }

    @Test
    fun `core minimization should drop the last unnecessary int pin on an unconditionally unsat model`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            ),
        ).bake()

        val result = StatelessSession(BacktrackSolver(problem)).use { session ->
            session.satisfyUnderAssumptions(
                Assumptions(ints = mapOf(0 to 0L)),
                BacktrackParams(randomSeed = 0L),
                minimizeCore = true,
            )
        }

        assertIs<SatisfyResult.GloballyUnsat>(result)
    }
}
