package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.portfolio.problemClassOf
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SymmetryBreakingClausalTest {
    private fun rowSymmetricBoolMatrix(rows: Int, cols: Int): Problem {
        val clauses = ArrayList<Clause>()
        for (r in 0 until rows) {
            clauses.add(Clause(IntArray(cols) { c -> pos(r * cols + c) }))
            if (cols >= 2) {
                clauses.add(Clause(intArrayOf(Lit.make(r * cols, false), Lit.make(r * cols + 1, false))))
            }
            if (cols >= 3) {
                clauses.add(Clause(intArrayOf(Lit.make(r * cols + 1, false), pos(r * cols + 2))))
            }
            if (cols >= 4) {
                clauses.add(Clause(intArrayOf(Lit.make(r * cols + 2, false), pos(r * cols + 3))))
            }
        }
        return Problem(rows * cols, 0, emptyArray(), clauses)
    }

    private fun cycle3Clauses(): Problem {
        // 3-cycle symmetry 0 -> 1 -> 2 -> 0 without single-variable transpositions (directed 3-cycle).
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, false), pos(1), pos(3))),
            Clause(intArrayOf(Lit.make(1, false), pos(2), pos(4))),
            Clause(intArrayOf(Lit.make(2, false), pos(0), pos(5))),
            Clause(intArrayOf(pos(0), pos(1), pos(2))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(4, false), Lit.make(5, false))),
        )
        return Problem(6, 0, emptyArray(), clauses)
    }

    private fun phpClauses(pigeons: Int, holes: Int): Problem {
        val clauses = ArrayList<Clause>()
        for (p in 0 until pigeons) {
            clauses.add(Clause(IntArray(holes) { h -> pos(p * holes + h) }))
        }
        for (h in 0 until holes) {
            for (p1 in 0 until pigeons) {
                for (p2 in p1 + 1 until pigeons) {
                    clauses.add(Clause(intArrayOf(Lit.make(p1 * holes + h, false), Lit.make(p2 * holes + h, false))))
                }
            }
        }
        return Problem(pigeons * holes, 0, emptyArray(), clauses)
    }

    @Test
    fun `composite clausal symmetry breaking should keep Sat profile native SAT eligibility and witness bijection`() {
        val problem = rowSymmetricBoolMatrix(rows = 2, cols = 4)

        val presolved = Presolver.run(problem.bake(), symConfig)
        val reduced = presolved.problem

        assertTrue(presolved.passesFired.isNotEmpty())
        assertTrue(reduced.isClausal())
        assertEquals(ProblemClass.Sat, problemClassOf(reduced))
        assertTrue(PropagationProblem(reduced).isNativeSatEligible)
        assertTrue(reduced.factors.none { it is SymmetryHandling })
        assertTrue(reduced.numBoolVars > problem.numBoolVars)

        val original = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        val representatives = BacktrackSolver(reduced).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertTrue(representatives.size in 1 until original.size)

        val lifted = representatives.map(presolved.reconstruct)
        assertEquals(representatives.size, lifted.map { it.bools.toList() }.toSet().size)
        for (sample in lifted) {
            assertEquals(problem.numBoolVars, sample.numBoolVars)
            assertTrue(problem.factors.all { clause ->
                (clause as Clause).literals.any { lit -> Lit.evaluate(lit, sample.boolValue(Lit.variable(lit))) }
            })
        }
    }

    @Test
    fun `single variable Boolean swaps on clausal models should emit only binary clauses without auxiliaries`() {
        val problem = Problem(4, 0, emptyArray(), listOf(Clause(intArrayOf(pos(0), pos(1), pos(2), pos(3)))))

        val presolved = Presolver.run(problem.bake(), symConfig)
        val reduced = presolved.problem

        assertTrue(reduced.isClausal())
        assertEquals(ProblemClass.Sat, problemClassOf(reduced))
        assertTrue(PropagationProblem(reduced).isNativeSatEligible)
        assertEquals(problem.numBoolVars, reduced.numBoolVars)
        assertTrue(reduced.factors.none { it is SymmetryHandling })
        assertEquals(4, countFeasible(reduced))
    }

    @Test
    fun `cyclic composite clausal symmetries should break soundly without tautologies`() {
        val problem = cycle3Clauses()

        val presolved = Presolver.run(problem.bake(), symConfig)
        val reduced = presolved.problem

        assertTrue(reduced.isClausal())
        assertTrue(reduced.factors.none { it is SymmetryHandling })
        assertTrue(reduced.factors.all { !(it as Clause).tautological })
        val originalCount = countFeasible(problem)
        val reducedCount = countFeasible(reduced)
        assertTrue(reducedCount in 1 until originalCount)
        val representatives = BacktrackSolver(reduced).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        val lifted = representatives.map(presolved.reconstruct)
        assertEquals(reducedCount, lifted.map { it.bools.toList() }.toSet().size)
        for (sample in lifted) {
            assertTrue(problem.factors.all { clause ->
                (clause as Clause).literals.any { lit -> Lit.evaluate(lit, sample.boolValue(Lit.variable(lit))) }
            })
        }
    }

    @Test
    fun `clausal objective symmetry breaking should stay clausal and preserve every attainable cost`() {
        val problem = rowSymmetricBoolMatrix(rows = 2, cols = 3)
        val objective = LinearObjective(boolWeights = longArrayOf(3L, 1L, 0L, 3L, 1L, 0L), constant = -4L)
        val context = PresolveContext.of(objective, transformObjective = true)

        val presolved = Presolver.run(problem.bake(), objSymConfig, context)
        val reduced = presolved.problem

        assertTrue(reduced.isClausal())
        assertEquals(ProblemClass.Sat, problemClassOf(reduced))
        assertTrue(PropagationProblem(reduced).isNativeSatEligible)
        assertTrue(reduced.factors.none { it is SymmetryHandling })

        val original = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        val representatives = BacktrackSolver(reduced).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertTrue(representatives.size in 1 until original.size)
        assertEquals(
            original.map(objective::evaluateLong).toSet(),
            representatives.map { objective.evaluateLong(presolved.reconstruct(it)) }.toSet(),
        )
    }

    @Test
    fun `pigeonhole clauses should remain clausal and unsatisfiable under default presolve`() {
        val problem = phpClauses(pigeons = 4, holes = 3)

        val outcome = PresolvePipeline.run(
            problem,
            linearObjective = null,
            config = PresolveConfig.DEFAULT,
            solutionSetSensitive = false,
        )

        if (!outcome.stats.infeasible) {
            assertTrue(outcome.problem.isClausal())
            assertEquals(ProblemClass.Sat, problemClassOf(outcome.problem))
            assertTrue(PropagationProblem(outcome.problem).isNativeSatEligible)
            assertTrue(outcome.problem.factors.none { it is SymmetryHandling })
            assertEquals(0, countFeasible(outcome.problem))
        }
    }

    @Test
    fun `one shot guard should prevent re-emitting clausal symmetry breaks across rounds`() {
        val base = rowSymmetricBoolMatrix(rows = 2, cols = 3)
        // Add a symmetric redundant clause so symmetry fires in round 1 before SUBSUME_CLAUSES mutates the matrix.
        val withRedundant = Problem(
            base.numBoolVars,
            0,
            emptyArray(),
            base.factors.toList() + Clause(IntArray(6) { pos(it) }),
        )

        val oneRound = Presolver.run(
            withRedundant.bake(),
            PresolveConfig.parse("off,+symmetry,+clause-subsume").withEffort(maxRounds = 1),
        ).problem
        val multiRound = Presolver.run(
            withRedundant.bake(),
            PresolveConfig.parse("off,+symmetry,+clause-subsume").withEffort(maxRounds = 4),
        ).problem

        assertTrue(oneRound.numBoolVars > base.numBoolVars)
        assertTrue(multiRound.isClausal())
        assertEquals(oneRound.numBoolVars, multiRound.numBoolVars)
        assertEquals(oneRound.factors.size, multiRound.factors.size)
    }

    @Test
    fun `clausal symmetry breaking should respect tight presolve work budgets without partial auxiliaries`() {
        val problem = rowSymmetricBoolMatrix(rows = 2, cols = 4).bake()
        val fundedMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val fundedBudget = PresolveBudget(Long.MAX_VALUE)

        val funded = SymmetryBreaking.breakOnMatrix(
            fundedMatrix,
            fundedMatrix.newCursor(),
            isFinite = true,
            control = fundedBudget.orSpent(ExecutionControl.Never),
        )
        assertTrue(funded.changed)
        assertTrue(funded.postedClausalSymmetry)
        assertTrue(fundedMatrix.numBoolVars > problem.numBoolVars)

        val tightLimit = fundedBudget.spent() - 10L
        val tightMatrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val tightBudget = PresolveBudget(tightLimit)
        val tight = SymmetryBreaking.breakOnMatrix(
            tightMatrix,
            tightMatrix.newCursor(),
            isFinite = true,
            control = tightBudget.orSpent(ExecutionControl.Never),
        )

        assertFalse(tight.changed)
        assertTrue(tight.interrupted)
        assertEquals(problem.numBoolVars, tightMatrix.numBoolVars)
        assertTrue(tightBudget.spent() <= tightLimit)
    }

    @Test
    fun `nonclausal Boolean models should still post SymmetryHandling`() {
        val problem = Problem(
            6,
            0,
            emptyArray(),
            listOf(
                PseudoBoolean(longArrayOf(1, 2, 4), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 5L),
                PseudoBoolean(longArrayOf(1, 2, 4), intArrayOf(pos(3), pos(4), pos(5)), PbOp.LE, 5L),
            ),
        )

        val reduced = Presolver.run(problem.bake(), symConfig).problem

        assertEquals(1, reduced.factors.count { it is SymmetryHandling })
    }
}
