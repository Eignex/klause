package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.factor.symmetry.SymmetryHandling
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
    @Test
    fun `composite clausal symmetry breaking should keep Sat profile native SAT eligibility and witness bijection`() {
        val problem = boolProblem(
            8,
            clause(pos(0), pos(1), pos(2), pos(3)),
            clause(neg(0), neg(1)),
            clause(neg(1), pos(2)),
            clause(neg(2), pos(3)),
            clause(pos(4), pos(5), pos(6), pos(7)),
            clause(neg(4), neg(5)),
            clause(neg(5), pos(6)),
            clause(neg(6), pos(7)),
        )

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
            assertTrue(clausesHold(problem.factors, sample.bools))
        }
    }

    @Test
    fun `single variable Boolean swaps on clausal models should emit only binary clauses without auxiliaries`() {
        val problem = boolProblem(4, clause(pos(0), pos(1), pos(2), pos(3)))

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
        val problem = boolProblem(
            6,
            clause(neg(0), pos(1), pos(3)),
            clause(neg(1), pos(2), pos(4)),
            clause(neg(2), pos(0), pos(5)),
            clause(pos(0), pos(1), pos(2)),
            clause(neg(3), neg(4), neg(5)),
        )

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
        for (sample in lifted) assertTrue(clausesHold(problem.factors, sample.bools))
    }

    @Test
    fun `clausal objective symmetry breaking should stay clausal and preserve every attainable cost`() {
        val problem = boolProblem(
            6,
            clause(pos(0), pos(1), pos(2)),
            clause(neg(0), neg(1)),
            clause(neg(1), pos(2)),
            clause(pos(3), pos(4), pos(5)),
            clause(neg(3), neg(4)),
            clause(neg(4), pos(5)),
        )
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
        val pigeons = 4
        val holes = 3
        val clauses = buildList {
            for (p in 0 until pigeons) add(Clause(IntArray(holes) { h -> pos(p * holes + h) }))
            for (h in 0 until holes) {
                for (p1 in 0 until pigeons) {
                    for (p2 in p1 + 1 until pigeons) add(clause(neg(p1 * holes + h), neg(p2 * holes + h)))
                }
            }
        }
        val problem = boolProblem(pigeons * holes, *clauses.toTypedArray())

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
        val problem = boolProblem(
            6,
            clause(pos(0), pos(1), pos(2)),
            clause(neg(0), neg(1)),
            clause(neg(1), pos(2)),
            clause(pos(3), pos(4), pos(5)),
            clause(neg(3), neg(4)),
            clause(neg(4), pos(5)),
            clause(pos(0), pos(1), pos(2), pos(3), pos(4), pos(5)),
        )

        val oneRound = Presolver.run(
            problem.bake(),
            PresolveConfig.parse("off,+symmetry,+clause-subsume").withEffort(maxRounds = 1),
        ).problem
        val multiRound = Presolver.run(
            problem.bake(),
            PresolveConfig.parse("off,+symmetry,+clause-subsume").withEffort(maxRounds = 4),
        ).problem

        assertTrue(oneRound.numBoolVars > problem.numBoolVars)
        assertTrue(multiRound.isClausal())
        assertEquals(oneRound.numBoolVars, multiRound.numBoolVars)
        assertEquals(oneRound.factors.size, multiRound.factors.size)
    }

    @Test
    fun `clausal symmetry breaking should respect tight presolve work budgets without partial auxiliaries`() {
        val problem = boolProblem(
            8,
            clause(pos(0), pos(1), pos(2), pos(3)),
            clause(neg(0), neg(1)),
            clause(neg(1), pos(2)),
            clause(neg(2), pos(3)),
            clause(pos(4), pos(5), pos(6), pos(7)),
            clause(neg(4), neg(5)),
            clause(neg(5), pos(6)),
            clause(neg(6), pos(7)),
        ).bake()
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
    fun `vertex transitive pigeonhole clauses should emit clausal symmetry breaks without exhausting stage 2 budget`() {
        val pigeons = 7
        val holes = 6
        val clauses = buildList {
            for (p in 0 until pigeons) add(Clause(IntArray(holes) { h -> pos(p * holes + h) }))
            for (h in 0 until holes) {
                for (p1 in 0 until pigeons) {
                    for (p2 in p1 + 1 until pigeons) add(clause(neg(p1 * holes + h), neg(p2 * holes + h)))
                }
            }
        }
        val problem = boolProblem(pigeons * holes, *clauses.toTypedArray()).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val budget = PresolveBudget(600_000L)

        val result = SymmetryBreaking.breakOnMatrix(
            matrix,
            matrix.newCursor(),
            isFinite = true,
            control = budget.orSpent(ExecutionControl.Never),
        )

        assertFalse(result.interrupted)
        assertTrue(result.changed)
        assertTrue(result.postedClausalSymmetry)
        assertTrue(matrix.numBoolVars > problem.numBoolVars)
    }

    @Test
    fun `nonclausal Boolean models should still post SymmetryHandling`() {
        val problem = boolProblem(
            6,
            PseudoBoolean(longArrayOf(1, 2, 4), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 5L),
            PseudoBoolean(longArrayOf(1, 2, 4), intArrayOf(pos(3), pos(4), pos(5)), PbOp.LE, 5L),
        )

        val reduced = Presolver.run(problem.bake(), symConfig).problem

        assertEquals(1, reduced.factors.count { it is SymmetryHandling })
    }
}
