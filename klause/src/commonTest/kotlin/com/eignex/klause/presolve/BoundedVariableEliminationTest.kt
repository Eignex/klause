package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.Bits
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BoundedVariableEliminationTest {
    private fun pos(v: Int) = Lit.make(v, true)
    private fun neg(v: Int) = Lit.make(v, false)
    private fun clause(vararg lits: Int) = Clause(lits)

    private fun sat(factors: Array<Factor>, a: BooleanArray): Boolean =
        factors.filterIsInstance<Clause>().all { c -> c.literals.any { Lit.evaluate(it, a[Lit.variable(it)]) } }

    private fun checkBve(numBool: Int, clauses: List<Clause>, objectiveBoolVars: Set<Int> = emptySet()): Problem {
        val problem = Problem(numBool, 0, emptyArray(), clauses).bake()
        val presolved = Presolver.run(
            problem,
            PresolveConfig.parse("off,+bve").withEffort(maxRounds = 1),
            PresolveContext(objectiveBoolCoeffs = objectiveBoolVars.associateWith { 1L }),
        )
        val reduced = presolved.problem
        var origSat = false
        var reducedSat = false
        for (mask in 0 until (1 shl numBool)) {
            val a = BooleanArray(numBool) { (mask shr it) and 1 == 1 }
            val orig = sat(problem.factors, a)
            val red = sat(reduced.factors, a)
            if (orig) {
                origSat = true
                assertTrue(red, "reduced problem rejected the projection of an original solution (mask $mask)")
            }
            if (red) {
                reducedSat = true
                val recon = presolved.reconstruct(Sample(a.copyOf(), LongArray(0))).bools
                assertTrue(
                    sat(problem.factors, recon),
                    "reconstruct produced an invalid original solution (mask $mask)",
                )
            }
        }
        assertEquals(origSat, reducedSat, "BVE changed satisfiability")
        return reduced
    }

    private fun mentions(problem: Problem, v: Int): Boolean =
        problem.factors.filterIsInstance<Clause>().any { c -> c.literals.any { Lit.variable(it) == v } }

    @Test
    fun `empty resolvents should refute contradictory units and the four binary clauses in both lanes`() {
        val contradictions = listOf(
            listOf(clause(pos(0)), clause(neg(0))),
            listOf(
                clause(pos(0), pos(1)), clause(pos(0), neg(1)),
                clause(neg(0), pos(1)), clause(neg(0), neg(1)),
            ),
        )
        for (clauses in contradictions) {
            val problem = Problem(2, 0, emptyArray(), clauses)
            val matrix = assertNotNull(
                PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
            )

            val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor())

            assertTrue(result.infeasible)
            assertTrue(matrix.infeasible)
            val budget = PresolveBudget(Long.MAX_VALUE)
            val prepared = Presolver.runSource(
                problem, PresolveConfig.parse("off,+bve"), PresolveContext(presolveBudget = budget),
                budget.orSpent(ExecutionControl.Never),
            )
            assertTrue(prepared.infeasible)
            assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
            assertTrue(PresolvePipeline.run(problem, null, PresolveConfig.parse("off,+bve"), false).stats.infeasible)
        }
    }

    @Test
    fun `a completed empty resolvent should survive cancellation at the next poll`() {
        val problem = Problem(1, 0, emptyArray(), listOf(clause(pos(0)), clause(neg(0))))
        val full = PresolveBudget(Long.MAX_VALUE)
        val probeMatrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        assertTrue(
            BoundedVariableElimination.eliminateOnMatrix(
                probeMatrix, probeMatrix.newCursor(), control = full.orSpent(ExecutionControl.Never),
            ).infeasible,
        )
        val matrixBudget = PresolveBudget(full.spent())
        val matrixToken = matrixBudget.orSpent(ExecutionControl.Never)
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), control = matrixToken)

        assertTrue(result.infeasible)
        assertTrue(matrixToken())
        assertEquals(matrixBudget.allowance, matrixBudget.spent())
        val fullRun = PresolveBudget(Long.MAX_VALUE)
        assertTrue(
            Presolver.runSource(
                problem,
                PresolveConfig.parse("off,+bve"),
                PresolveContext(presolveBudget = fullRun),
                fullRun.orSpent(ExecutionControl.Never),
            ).infeasible,
        )
        val budget = PresolveBudget(fullRun.spent())
        val token = budget.orSpent(ExecutionControl.Never)

        val prepared = Presolver.runSource(
            problem, PresolveConfig.parse("off,+bve"), PresolveContext(presolveBudget = budget), token,
        )

        assertTrue(prepared.infeasible)
        assertTrue(token())
        assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
    }

    @Test
    fun `interruption before an empty resolvent is complete should publish no refutation`() {
        val clauses = listOf(clause(pos(0))) + List(251) { clause(neg(0)) }
        val problem = Problem(1, 0, emptyArray(), clauses)
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        val budget = PresolveBudget(100L)
        val token = budget.orSpent(ExecutionControl.Never)

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), control = token)

        assertFalse(result.infeasible)
        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertFalse(matrix.infeasible)
        assertTrue(token())
        assertTrue(budget.spent() >= budget.allowance)
        val fresh = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        assertTrue(BoundedVariableElimination.eliminateOnMatrix(fresh, fresh.newCursor()).infeasible)
    }

    @Test
    fun `elimination should discard tautological resolvents`() {
        val reduced = checkBve(2, listOf(clause(pos(0), pos(1)), clause(neg(0), neg(1))))
        assertTrue(!mentions(reduced, 0))
    }

    @Test
    fun `elimination should not apply when resolution would grow the clause count`() {
        val reduced = checkBve(
            6,
            listOf(
                clause(pos(0), pos(1)),
                clause(pos(0), pos(2)),
                clause(neg(0), pos(3)),
                clause(neg(0), pos(4)),
                clause(neg(0), pos(5)),
            ),
            objectiveBoolVars = setOf(1, 2, 3, 4, 5),
        )
        assertTrue(mentions(reduced, 0))
    }

    @Test
    fun `four width three clauses should not expand into sixteen resolvent literals`() {
        for (duplicates in listOf(false, true)) {
            val clauses = listOf(
                clause(pos(0), pos(1), pos(2)),
                clause(pos(0), pos(3), pos(4)),
                clause(neg(0), pos(5), pos(6)),
                clause(neg(0), pos(7), pos(8)),
            ).map { if (duplicates) Clause(it.literals + it.literals) else it }
            val problem = Problem(9, 0, emptyArray(), clauses)
            val protected = (1..8).toSet()
            val matrix = assertNotNull(
                PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
            )

            val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), protected)
            val finite = Presolver.run(
                problem.bake(),
                PresolveConfig.parse("off,+bve").withEffort(maxRounds = 1),
                PresolveContext(objectiveBoolCoeffs = protected.associateWith { 1L }),
            )

            assertFalse(result.changed)
            assertTrue(finite.passesFired.isEmpty())
        }
    }

    @Test
    fun `resolvent width should be capped even when literal volume shrinks`() {
        for (width in listOf(64, 65)) {
            val clauses = listOf(
                Clause(intArrayOf(pos(0)) + (1..32).map(::pos)),
                Clause(intArrayOf(neg(0)) + (33..width).map(::pos)),
            )
            val problem = Problem(width + 1, 0, emptyArray(), clauses)
            val matrix = assertNotNull(
                PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
            )

            val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), (1..width).toSet())

            assertEquals(width > 64, !result.changed)
            if (width == 64) {
                assertFalse(matrix.isLive(0))
                assertFalse(matrix.isLive(1))
                val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
                assertEquals(64, (reduced.factors.single() as Clause).literals.size)
            }
        }
    }

    @Test
    fun `duplicate literals and resolvents should count once in an accepted pivot`() {
        val clauses = listOf(
            clause(pos(0), pos(0), pos(1), pos(1)),
            clause(pos(1), pos(0)),
            clause(pos(0), pos(1)),
            clause(neg(0), neg(0), pos(2), pos(2)),
            clause(pos(2), neg(0)),
            clause(neg(0), pos(2)),
        )
        val problem = Problem(3, 0, emptyArray(), clauses)
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), setOf(1, 2))

        assertTrue(result.changed)
        for (slot in 0..5) assertFalse(matrix.isLive(slot))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(setOf(pos(1), pos(2)), (reduced.factors.single() as Clause).literals.toSet())
        val rebuild = matrix.composedRebuilds()
        for (mask in 0 until 8) {
            val solved = BooleanArray(3) { (mask shr it) and 1 == 1 }
            if (!sat(reduced.factors, solved)) continue
            rebuild.rebuildInto(solved)
            assertTrue(sat(problem.factors, solved))
        }
    }

    @Test
    fun `resolution work should be capped despite duplicate resolvents and a bounded pair count`() {
        val positive = Clause(intArrayOf(pos(0)) + (1..32).map(::pos))
        val negative = Clause(intArrayOf(neg(0)) + (33..64).map(::pos))
        val problem = Problem(65, 0, emptyArray(), List(32) { positive } + List(32) { negative })
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        var charged = 0L
        val meter = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), (1..64).toSet(), meter)

        assertFalse(result.changed)
        assertTrue(charged >= 655_360L)
    }

    @Test
    fun `unused candidates should charge work and stop on the phase allowance`() {
        val problem = Problem(64, 0, emptyArray(), emptyArray())
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = charged >= 30L
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), control = stop)

        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertTrue(charged >= 30L)
    }

    @Test
    fun `candidate collection and sorting should stop before eliminating any clause`() {
        val problem = Problem(4, 0, emptyArray(), listOf(clause(pos(0))))
        for (extra in listOf(10L, 20L)) {
            val matrix = assertNotNull(
                PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
            )
            val budget = PresolveBudget(extra)

            val result = BoundedVariableElimination.eliminateOnMatrix(
                matrix,
                matrix.newCursor(),
                control = budget.orSpent(ExecutionControl.Never),
            )

            assertFalse(result.changed)
            assertTrue(result.interrupted)
            assertTrue(budget.spent() >= extra)
        }
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        val productive = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor())
        assertTrue(productive.changed)
        assertFalse(matrix.isLive(0))
        val solved = BooleanArray(4)
        matrix.composedRebuilds().rebuildInto(solved)
        assertTrue(sat(problem.factors, solved))
    }

    @Test
    fun `a rejected later pivot should retain a completed elimination`() {
        val problem = Problem(
            12,
            0,
            emptyArray(),
            listOf(
                clause(pos(0), pos(2)),
                clause(neg(0), pos(3)),
                clause(pos(1), pos(4), pos(5)),
                clause(pos(1), pos(6), pos(7)),
                clause(neg(1), pos(8), pos(9)),
                clause(neg(1), pos(10), pos(11)),
            ),
        )
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), (2..11).toSet())

        assertTrue(result.changed)
        assertFalse(matrix.isLive(0))
        assertFalse(matrix.isLive(1))
        for (slot in 2..5) assertTrue(matrix.isLive(slot))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(5, reduced.factors.size)
        assertTrue(reduced.factors.any { it is Clause && it.literals.toSet() == setOf(pos(2), pos(3)) })
        val reconstructed = BooleanArray(12) { it == 3 || it == 4 || it == 6 }
        assertTrue(sat(reduced.factors, reconstructed))
        matrix.composedRebuilds().rebuildInto(reconstructed)
        assertTrue(sat(problem.factors, reconstructed))
    }

    @Test
    fun `interruption during resolution should publish only completed earlier pivots`() {
        val positive = clause(pos(1), pos(2), pos(3))
        val negative = clause(neg(1), pos(4), pos(5))
        val problem = Problem(
            6,
            0,
            emptyArray(),
            listOf(clause(pos(0))) + List(16) { positive } + List(16) { negative },
        )
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        val limit = 2_600L
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = charged >= limit
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), (2..5).toSet(), stop)

        assertTrue(result.changed)
        assertTrue(result.interrupted)
        assertFalse(matrix.isLive(0))
        assertEquals(32, matrix.liveSlotCount)
        assertTrue(charged >= limit)
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val rebuild = matrix.composedRebuilds()
        for (mask in 0 until 64) {
            val solved = BooleanArray(6) { (mask shr it) and 1 == 1 }
            if (!sat(reduced.factors, solved)) continue
            rebuild.rebuildInto(solved)
            assertTrue(sat(problem.factors, solved))
        }
    }

    @Test
    fun `cancellation after pivot analysis should decline the complete uncommitted pivot`() {
        val problem = Problem(2, 0, emptyArray(), listOf(clause(pos(0), pos(1))))
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false),
        )
        val preparation = 30L
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = charged > preparation
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), setOf(1), stop)

        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertTrue(matrix.isLive(0))
        assertTrue(charged > preparation)
    }

    @Test
    fun `chained eliminations should reconstruct in reverse order`() {
        checkBve(
            5,
            listOf(
                clause(pos(0), pos(1)),
                clause(neg(0), pos(2)),
                clause(pos(1), pos(3)),
                clause(neg(1), pos(4)),
            ),
        )
    }

    @Test
    fun `an eliminated variable should be recovered on a model with an open column`() {
        val open = Bits(1).also { it.set(0) }
        val problem = Problem(
            numBoolVars = 3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), null, open),
            factors = arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
                clause(pos(0), pos(1)),
                clause(neg(0), pos(2)),
            ),
        )

        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+bve").withEffort(maxRounds = 1))

        val reduced = presolved.problem
        assertTrue(!presolved.rebuild.isEmpty)
        for (mask in 0 until (1 shl problem.numBoolVars)) {
            val solved = BooleanArray(problem.numBoolVars) { ((mask shr it) and 1) == 1 }
            if (!sat(reduced.factors, solved)) continue
            val lifted = solved.copyOf().also { presolved.rebuild.rebuildInto(it) }
            assertTrue(sat(problem.factors, lifted), "rebuild produced ${lifted.toList()}, not a solution")
        }
    }

    @Test
    fun `a boolean read by an integer row should not be eliminated`() {
        val open = Bits(1).also { it.set(0) }
        val problem = Problem(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), null, open),
            factors = arrayOf<Factor>(
                ReifiedLinear(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
                clause(pos(0), pos(1)),
            ),
        )

        val reduced = Presolver.runSource(problem, PresolveConfig.parse("off,+bve").withEffort(maxRounds = 1)).problem

        assertTrue(reduced.factors.any { f -> f.boolVars.any { it == 0 } })
    }
}
