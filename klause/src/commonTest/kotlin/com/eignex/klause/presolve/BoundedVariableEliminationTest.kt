package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BoundedVariableEliminationTest {
    private fun checkBve(numBool: Int, clauses: List<Clause>, objectiveBoolVars: Set<Int> = emptySet()): Problem =
        checkClauseElimination("bve", numBool, clauses, objectiveBoolVars)

    // The matrix with unit clauses left as rows, so elimination itself has to consume them.
    private fun unseededMatrix(problem: Problem): PresolveMatrix =
        assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false, seedUnitClauses = false))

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
            val matrix = unseededMatrix(problem)

            val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor())

            assertTrue(result.infeasible)
            assertTrue(matrix.infeasible)
            val budget = PresolveBudget(Long.MAX_VALUE)
            assertTrue(budget.presolveSource(problem, "off,+bve").infeasible)
            assertEquals(PresolveInvocationOutcome.REFUTED, budget.invocations.single().outcome)
            assertTrue(PresolvePipeline.run(problem, null, PresolveConfig.parse("off,+bve"), false).stats.infeasible)
        }
    }

    @Test
    fun `a completed empty resolvent should survive cancellation at the next poll`() {
        val problem = Problem(1, 0, emptyArray(), listOf(clause(pos(0)), clause(neg(0))))
        val full = PresolveBudget(Long.MAX_VALUE)
        val probeMatrix = unseededMatrix(problem)
        assertTrue(
            BoundedVariableElimination.eliminateOnMatrix(
                probeMatrix, probeMatrix.newCursor(), control = full.orSpent(ExecutionControl.Never),
            ).infeasible,
        )
        val matrixBudget = PresolveBudget(full.spent())
        val matrixToken = matrixBudget.orSpent(ExecutionControl.Never)
        val matrix = unseededMatrix(problem)

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), control = matrixToken)

        assertTrue(result.infeasible)
        assertTrue(matrixToken())
        assertEquals(matrixBudget.allowance, matrixBudget.spent())
        val fullRun = PresolveBudget(Long.MAX_VALUE)
        assertTrue(fullRun.presolveSource(problem, "off,+bve").infeasible)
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
        val matrix = unseededMatrix(problem)
        val budget = PresolveBudget(100L)
        val token = budget.orSpent(ExecutionControl.Never)

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), control = token)

        assertFalse(result.infeasible)
        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertFalse(matrix.infeasible)
        assertTrue(token())
        assertTrue(budget.spent() >= budget.allowance)
        val fresh = unseededMatrix(problem)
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
            val matrix = unseededMatrix(problem)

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
    fun `wide resolvents beyond 64 literals should be eliminated when funded and volume shrinks`() {
        for (width in listOf(64, 65)) {
            val clauses = listOf(
                Clause(intArrayOf(pos(0)) + (1..32).map(::pos)),
                Clause(intArrayOf(neg(0)) + (33..width).map(::pos)),
            )
            val problem = Problem(width + 1, 0, emptyArray(), clauses)
            val matrix = unseededMatrix(problem)

            val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), (1..width).toSet())

            assertTrue(result.changed)
            assertFalse(matrix.isLive(0))
            assertFalse(matrix.isLive(1))
            val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
            assertEquals(width, (reduced.factors.single() as Clause).literals.size)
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
        val matrix = unseededMatrix(problem)

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), setOf(1, 2))

        assertTrue(result.changed)
        for (slot in 0..5) assertFalse(matrix.isLive(slot))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(setOf(pos(1), pos(2)), (reduced.factors.single() as Clause).literals.toSet())
        val rebuild = matrix.composedRebuilds()
        for (mask in 0 until 8) {
            val solved = boolPoint(mask, 3)
            if (!clausesHold(reduced.factors, solved)) continue
            rebuild.rebuildInto(solved)
            assertTrue(clausesHold(problem.factors, solved))
        }
    }

    @Test
    fun `high product pivots should eliminate when funded and stop cleanly under tight budget`() {
        val positive = Clause(intArrayOf(pos(0)) + (1..32).map(::pos))
        val negative = Clause(intArrayOf(neg(0)) + (33..64).map(::pos))
        val problem = Problem(65, 0, emptyArray(), List(32) { positive } + List(32) { negative })

        val tightMatrix = unseededMatrix(problem)
        val tightBudget = PresolveBudget(5_000L)
        val stopped = BoundedVariableElimination.eliminateOnMatrix(
            tightMatrix, tightMatrix.newCursor(), (1..64).toSet(), tightBudget.orSpent(ExecutionControl.Never),
        )
        assertFalse(stopped.changed)
        assertTrue(stopped.interrupted)

        val fundedMatrix = unseededMatrix(problem)
        val funded = BoundedVariableElimination.eliminateOnMatrix(
            fundedMatrix, fundedMatrix.newCursor(), (1..64).toSet(),
        )
        assertTrue(funded.changed)
        assertFalse(funded.interrupted)
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(fundedMatrix))
        assertEquals(1, reduced.factors.size)
        assertEquals(64, (reduced.factors.single() as Clause).literals.size)
    }

    @Test
    fun `unused candidates should charge work and stop on the phase allowance`() {
        val problem = Problem(64, 0, emptyArray(), emptyArray())
        val matrix = unseededMatrix(problem)
        var charged = 0L
        val stop = ExecutionControl({ charged >= 30L }, WorkMeter { charged += it })

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), control = stop)

        assertFalse(result.changed)
        assertTrue(result.interrupted)
        assertTrue(charged >= 30L)
    }

    @Test
    fun `candidate collection and sorting should stop before eliminating any clause`() {
        val problem = Problem(4, 0, emptyArray(), listOf(clause(pos(0))))
        for (extra in listOf(10L, 20L)) {
            val matrix = unseededMatrix(problem)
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
        val matrix = unseededMatrix(problem)
        val productive = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor())
        assertTrue(productive.changed)
        assertFalse(matrix.isLive(0))
        val solved = BooleanArray(4)
        matrix.composedRebuilds().rebuildInto(solved)
        assertTrue(clausesHold(problem.factors, solved))
    }

    @Test
    fun `a rejected later pivot should retain a completed elimination`() {
        val problem = boolProblem(
            12,
            clause(pos(0), pos(2)),
            clause(neg(0), pos(3)),
            clause(pos(1), pos(4), pos(5)),
            clause(pos(1), pos(6), pos(7)),
            clause(neg(1), pos(8), pos(9)),
            clause(neg(1), pos(10), pos(11)),
        )
        val matrix = unseededMatrix(problem)

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), (2..11).toSet())

        assertTrue(result.changed)
        assertFalse(matrix.isLive(0))
        assertFalse(matrix.isLive(1))
        for (slot in 2..5) assertTrue(matrix.isLive(slot))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(5, reduced.factors.size)
        assertTrue(reduced.factors.any { it is Clause && it.literals.toSet() == setOf(pos(2), pos(3)) })
        val reconstructed = BooleanArray(12) { it == 3 || it == 4 || it == 6 }
        assertTrue(clausesHold(reduced.factors, reconstructed))
        matrix.composedRebuilds().rebuildInto(reconstructed)
        assertTrue(clausesHold(problem.factors, reconstructed))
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
        val matrix = unseededMatrix(problem)
        val limit = 2_600L
        var charged = 0L
        val stop = ExecutionControl({ charged >= limit }, WorkMeter { charged += it })

        val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), (2..5).toSet(), stop)

        assertTrue(result.changed)
        assertTrue(result.interrupted)
        assertFalse(matrix.isLive(0))
        assertEquals(32, matrix.liveSlotCount)
        assertTrue(charged >= limit)
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val rebuild = matrix.composedRebuilds()
        for (mask in 0 until 64) {
            val solved = boolPoint(mask, 6)
            if (!clausesHold(reduced.factors, solved)) continue
            rebuild.rebuildInto(solved)
            assertTrue(clausesHold(problem.factors, solved))
        }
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
        val problem = openColumnProblem(
            3,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
            clause(pos(0), pos(1)),
            clause(neg(0), pos(2)),
        )

        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+bve").withEffort(maxRounds = 1))

        assertTrue(!presolved.rebuild.isEmpty)
        assertRebuildsSatisfyClauses(problem, presolved)
    }

    @Test
    fun `a boolean read by an integer row should not be eliminated`() {
        val problem = openColumnProblem(
            2,
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
            clause(pos(0), pos(1)),
        )

        val reduced = Presolver.runSource(problem, PresolveConfig.parse("off,+bve").withEffort(maxRounds = 1)).problem

        assertTrue(reduced.factors.any { f -> f.boolVars.any { it == 0 } })
    }

    @Test
    fun `interrupted bve after eliminating an early candidate should not skip the next candidate`() {
        val problem = Problem(
            6,
            0,
            emptyArray(),
            listOf(
                clause(pos(0), pos(3)),
                clause(neg(0), pos(4)),
                clause(pos(1), pos(4)),
                clause(neg(1), pos(5)),
                clause(pos(2), pos(3)),
                clause(neg(2), pos(5)),
            ),
        )
        val protected = setOf(3, 4, 5)
        val matrix = unseededMatrix(problem)
        val cursor = matrix.newCursor()
        val resume = BveResume()

        val full = PresolveBudget(Long.MAX_VALUE)
        val probeMatrix = unseededMatrix(problem)
        BoundedVariableElimination.eliminateOnMatrix(
            probeMatrix, probeMatrix.newCursor(), protected, full.orSpent(ExecutionControl.Never),
        )
        // Pick an allowance that eliminates at least one variable and interrupts before finishing the rest.
        var sawPartial = false
        for (step in 1..20) {
            val m = unseededMatrix(problem)
            val c = m.newCursor()
            val r = BveResume()
            val b = PresolveBudget(full.spent() * step / 21)
            val first = BoundedVariableElimination.eliminateOnMatrix(
                m, c, protected, b.orSpent(ExecutionControl.Never), r,
            )
            if (first.changed && first.interrupted) {
                sawPartial = true
                val second = BoundedVariableElimination.eliminateOnMatrix(
                    m, c, protected, ExecutionControl.Never, r,
                )
                assertFalse(second.interrupted)
                val mat = assertNotNull(PresolveMatrixCodec.materialize(m))
                assertFalse(mentions(mat, 0))
                assertFalse(mentions(mat, 1))
                assertFalse(mentions(mat, 2))
                break
            }
        }
        assertTrue(sawPartial)
        assertFalse(matrix.infeasible)
        assertEquals(0, resume.nextIndex)
    }

    @Test
    fun `short grants should resume column eligibility and candidate ordering for disjoint bve`() {
        val count = 64
        val clauses = List(count) { i -> clause(pos(2 * i), pos(2 * i + 1)) }
        val problem = Problem(2 * count, 0, emptyArray(), clauses)
        val matrix = unseededMatrix(problem)
        val cursor = matrix.newCursor()
        val resume = BveResume()

        var finished = false
        for (grant in 0 until 128) {
            val res = BoundedVariableElimination.eliminateOnMatrix(
                matrix,
                cursor,
                control = PresolveBudget(640L).orSpent(ExecutionControl.Never),
                resume = resume,
            )
            if (!res.interrupted) {
                finished = true
                break
            }
        }
        assertTrue(finished)
        assertEquals(0, matrix.liveSlotCount)
        val solved = BooleanArray(2 * count)
        matrix.composedRebuilds().rebuildInto(solved)
        assertTrue(clausesHold(problem.factors, solved))
    }

    @Test
    fun `external matrix edits between short grants should invalidate cached bve eligibility`() {
        val clauses = List(8) { i -> clause(pos(2 * i), pos(2 * i + 1)) }
        val problem = openColumnProblem(
            16,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
            *clauses.toTypedArray(),
        )
        val matrix = unseededMatrix(problem)
        val cursor = matrix.newCursor()
        val resume = BveResume()

        val first = BoundedVariableElimination.eliminateOnMatrix(
            matrix,
            cursor,
            control = PresolveBudget(120L).orSpent(ExecutionControl.Never),
            resume = resume,
        )
        assertTrue(first.interrupted)

        matrix.addFactor(Linear.reified(Lit.make(14, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3))
        matrix.addFactor(Linear.reified(Lit.make(15, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 5))

        val resumed = BoundedVariableElimination.eliminateOnMatrix(
            matrix, cursor, control = ExecutionControl.Never, resume = resume,
        )
        assertFalse(resumed.interrupted)
        assertTrue(matrix.isLive(clauses.size))
    }

    @Test
    fun `bve should eliminate candidates in stable ascending degree order across dense and sparse degrees`() {
        val cases = listOf(
            intArrayOf(2, 2, 2, 2),
            intArrayOf(3, 1, 3, 2, 1, 2),
            intArrayOf(20, 2, 15, 2, 20, 15),
        )
        for (degrees in cases) {
            val guard = degrees.size
            val clauses = ArrayList<Clause>()
            for (v in degrees.indices) {
                repeat(degrees[v]) { clauses.add(clause(pos(v), pos(guard))) }
            }
            val problem = Problem(guard + 1, 0, emptyArray(), clauses)
            val expected = degrees.indices.sortedWith(compareBy({ degrees[it] }, { it }))

            val matrix = unseededMatrix(problem)
            val result = BoundedVariableElimination.eliminateOnMatrix(matrix, matrix.newCursor(), setOf(guard))
            assertTrue(result.changed)
            assertFalse(result.interrupted)
            val actual = matrix.composedRebuilds().steps.asReversed()
                .map { (it as RebuildStep.SatisfyClauses).variable }
            assertEquals(expected, actual)

            // Resuming across short grants inside bucket sorting must yield the exact same stable order.
            val resumedMatrix = unseededMatrix(problem)
            val resumedCursor = resumedMatrix.newCursor()
            val resume = BveResume()
            var completed = false
            for (grant in 0 until 256) {
                val slice = BoundedVariableElimination.eliminateOnMatrix(
                    resumedMatrix,
                    resumedCursor,
                    setOf(guard),
                    PresolveBudget(120L).orSpent(ExecutionControl.Never),
                    resume,
                )
                if (!slice.interrupted) {
                    completed = true
                    break
                }
            }
            assertTrue(completed)
            val resumedActual = resumedMatrix.composedRebuilds().steps.asReversed()
                .map { (it as RebuildStep.SatisfyClauses).variable }
            assertEquals(expected, resumedActual)
        }
    }

    @Test
    fun `bve candidate ordering should fit a linear work budget on wide models`() {
        val count = 2048
        val guard = count
        val clauses = ArrayList<Clause>(count * 2)
        for (v in 0 until count) {
            val deg = if (v and 1 == 0) 2 else 1
            repeat(deg) { clauses.add(clause(pos(v), pos(guard))) }
        }
        val problem = Problem(guard + 1, 0, emptyArray(), clauses)
        val matrix = unseededMatrix(problem)
        // Clean-clause scan (~31k) plus linear bucket sort (~61k) fits well inside 130k, leaving budget to
        // eliminate candidates, whereas an O(n log n) merge sort (~220k total) would stop before any pivot.
        val budget = PresolveBudget(130_000L)

        val result = BoundedVariableElimination.eliminateOnMatrix(
            matrix,
            matrix.newCursor(),
            setOf(guard),
            budget.orSpent(ExecutionControl.Never),
        )

        assertTrue(result.changed)
        assertTrue(matrix.liveSlotCount < clauses.size)
    }
}
