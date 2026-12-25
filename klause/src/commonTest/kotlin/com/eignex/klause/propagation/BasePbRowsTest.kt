package com.eignex.klause.propagation

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BasePbRowsTest {
    private fun pos(vararg vars: Int) = IntArray(vars.size) { Lit.make(vars[it], true) }

    @Test
    fun `base PB GE LE and EQ rows should propagate and restore slack across backtracking`() {
        // f0: 3*x0 + 2*x1 + 2*x2 >= 4  (GE)
        // f1: 2*x1 + 3*x3 + 1*x4 <= 3  (LE)
        // f2: 2*x0 + 2*x2 + 1*x4 = 3   (EQ)
        val problem = boolProblem(
            5,
            PseudoBoolean(longArrayOf(3, 2, 2), pos(0, 1, 2), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 3, 1), pos(1, 3, 4), PbOp.LE, 3),
            PseudoBoolean(longArrayOf(2, 2, 1), pos(0, 2, 4), PbOp.EQ, 3),
        )
        val session = PropagationSession(problem, nativeSat = false)
        assertNotNull(session.explanationState.basePbRows)

        // x0 = false -> f0 forces x1 = true and x2 = true; f2 (GE) forces x4 = true; f1 forces x3 = false.
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(listOf(false, true, true, false, true), (0..4).map(session::boolValue))

        // Backtrack to root and test the LE side of f2: x0 = true, x2 = true -> 2 + 2 = 4 > 3 -> conflict!
        session.popToLevel(0)
        assertEquals(listOf(null, null, null, null, null), (0..4).map(session::boolValue))
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Unsat>(session.pinBool(2, true))

        // Backtrack to level 1 (x0 = true) and verify f2 (LE) forces x4 = false when x2 is still open,
        // and pinning x2 = false forces x4 = true via f2 (GE).
        session.popToLevel(1)
        assertIs<PropagationResult.Implied>(session.pinBool(2, false))
        assertEquals(true, session.boolValue(4))
        assertNull(session.boolValue(3))

        // Pin x3 = true at level 3 -> f1 (2*x1 + 3 + 1 <= 3) conflicts immediately.
        assertIs<PropagationResult.Unsat>(session.pinBool(3, true))
    }

    @Test
    fun `base PB rows with negative weights and opposite polarity aliases should propagate soundly`() {
        // 1*x0 + 3*(~x0) + 4*x1 - 2*x2 >= 4  <=>  3 - 2*x0 + 4*x1 - 2*x2 >= 4  <=>  2*(~x0) + 4*x1 + 2*(~x2) >= 5
        val factor = PseudoBoolean(
            longArrayOf(1, 3, 4, -2),
            intArrayOf(Lit.make(0, true), Lit.make(0, false), Lit.make(1, true), Lit.make(2, true)),
            PbOp.GE,
            4,
        )
        val session = PropagationSession(boolProblem(3, factor), nativeSat = false)

        // Root-tight: maxSum = 7, limit = 3, weight(x1) = 4 > 3 -> x1 = true at root!
        assertEquals(true, session.boolValue(1))
        assertNull(session.boolValue(0))
        assertNull(session.boolValue(2))

        // x0 = true drops slack 3 -> 1 -> weight(~x2) = 2 > 1 -> forces x2 = false.
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertEquals(false, session.boolValue(2))

        // Backtrack and falsify ~x2 (x2 = true) -> forces x0 = false.
        session.popToLevel(0)
        assertEquals(true, session.boolValue(1))
        assertIs<PropagationResult.Implied>(session.pinBool(2, true))
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `base PB rows should handle root tight root infeasible and tautological constraints`() {
        val tight = boolProblem(2, PseudoBoolean(longArrayOf(5, 1), pos(0, 1), PbOp.GE, 5))
        val tightSession = PropagationSession(tight, nativeSat = false)
        assertEquals(true, tightSession.boolValue(0))
        assertNull(tightSession.boolValue(1))

        val infeasible = boolProblem(2, PseudoBoolean(longArrayOf(2, 1), pos(0, 1), PbOp.GE, 4))
        assertIs<PropagationResult.Unsat>(PropagationSession(infeasible, nativeSat = false).rootResult)

        val cancelledInfeasible = boolProblem(
            1,
            PseudoBoolean(longArrayOf(3, -3), intArrayOf(Lit.make(0, true), Lit.make(0, true)), PbOp.EQ, 1),
        )
        assertIs<PropagationResult.Unsat>(PropagationSession(cancelledInfeasible, nativeSat = false).rootResult)

        val tautology = boolProblem(
            2,
            PseudoBoolean(longArrayOf(2, 2), pos(0, 1), PbOp.GE, 0),
            PseudoBoolean(longArrayOf(2, 2), pos(0, 1), PbOp.LE, 5),
        )
        val tautSession = PropagationSession(tautology, nativeSat = false)
        assertNull(tautSession.explanationState.basePbRows)
        assertIs<PropagationResult.Implied>(tautSession.pinBool(0, false))
        assertIs<PropagationResult.Implied>(tautSession.pinBool(1, false))
    }

    @Test
    fun `base PB lazy explanations and conflict clauses should be entailed across operators`() {
        val coeffs = longArrayOf(4L, -3L, 2L, -5L, 1L)
        val lits = IntArray(5) { Lit.make(it, it % 2 == 0) }
        for (op in PbOp.entries) {
            val factor = PseudoBoolean(coeffs, lits, op, 2L)
            val problem = boolProblem(5, factor)
            val solutions = enumerateBoolSolutions(5) { assignment ->
                var sum = 0L
                for (i in lits.indices) {
                    if (Lit.evaluate(lits[i], assignment[Lit.variable(lits[i])])) sum += coeffs[i]
                }
                when (op) {
                    PbOp.GE -> sum >= 2L
                    PbOp.LE -> sum <= 2L
                    PbOp.EQ -> sum == 2L
                }
            }
            val session = PropagationSession(problem, nativeSat = false)
            val state = session.explanationState
            for (first in 0..4) {
                for (firstVal in listOf(false, true)) {
                    session.popToLevel(0)
                    val r1 = session.pinBool(first, firstVal)
                    assertAllReasonsEntailed(state, solutions, r1)
                    if (r1 !is PropagationResult.Implied) continue
                    val second = (first + 1) % 5
                    if (session.boolValue(second) != null) continue
                    for (secondVal in listOf(false, true)) {
                        session.popToLevel(1)
                        val r2 = session.pinBool(second, secondVal)
                        assertAllReasonsEntailed(state, solutions, r2)
                    }
                }
            }
        }
    }

    @Test
    fun `base PB store should prove exact optima and unsat with both pure CDCL and PB learning`() {
        // Coupled weighted PB optimization model.
        val factors = listOf(
            PseudoBoolean(longArrayOf(3, 2, 2, 1), pos(0, 1, 2, 3), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(2, 3, 2, 1), pos(1, 2, 3, 4), PbOp.GE, 4),
            PseudoBoolean(longArrayOf(3, 2, 2, 1), pos(2, 3, 4, 5), PbOp.LE, 5),
            PseudoBoolean(longArrayOf(2, 2, 3, 1), pos(0, 3, 4, 5), PbOp.EQ, 4),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(5, false))),
        )
        val problem = Problem(6, 0, emptyArray(), factors)
        val objective = LinearObjective(longArrayOf(4, 2, 5, 3, 6, 1), longArrayOf())

        val cdcl = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(problem.bake()).minimize(objective, BacktrackParams(pbLearning = false, randomSeed = 1L)),
        )
        val pb = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(problem.bake()).minimize(objective, BacktrackParams(pbLearning = true, randomSeed = 1L)),
        )
        assertEquals(cdcl.objective, pb.objective)

        // Pigeonhole 4 pigeons into 3 holes encoded as PB rows (UNSAT).
        val php = ArrayList<PseudoBoolean>()
        for (p in 0 until 4) {
            php.add(PseudoBoolean(LongArray(3) { 1L }, IntArray(3) { Lit.make(p * 3 + it, true) }, PbOp.GE, 1))
        }
        for (h in 0 until 3) {
            php.add(PseudoBoolean(LongArray(4) { 1L }, IntArray(4) { Lit.make(it * 3 + h, true) }, PbOp.LE, 1))
        }
        val phpProblem = Problem(12, 0, emptyArray(), php)
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(phpProblem).solve(BacktrackParams(pbLearning = false, randomSeed = 1L)),
        )
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(phpProblem).solve(BacktrackParams(pbLearning = true, randomSeed = 1L)),
        )
    }

    @Test
    fun `staged root propagation over base PB rows should resume cleanly across pause slices`() {
        // Chain of 80 PB implications: 3*x0 + x1 >= 3 forces x0=true, then 3*x_{i+1} + 2*(~x_i) + x_{i+1} >= 3
        // cascades x0=true -> x1=true -> ... -> x79=true.
        val n = 80
        val factors = ArrayList<PseudoBoolean>(n)
        factors.add(PseudoBoolean(longArrayOf(3, 1), pos(0, 1), PbOp.GE, 3))
        for (i in 0 until n - 1) {
            factors.add(
                PseudoBoolean(
                    longArrayOf(2, 2, 1),
                    intArrayOf(Lit.make(i, false), Lit.make(i + 1, true), Lit.make((i + 2) % n, true)),
                    PbOp.GE,
                    3,
                ),
            )
        }
        val problem = Problem(n, 0, emptyArray(), factors)
        var polls = 0
        var allowPause = false
        val pauseControl = object : ExecutionControl() {
            override val stopPolling = StopPolling(1)
            override fun isCancelled(): Boolean {
                if (!allowPause) return false
                return (++polls % 3) == 0
            }
        }
        val prep = PropagationPreparation(problem, pauseControl, propagationCancelFloor = 0, pbLearning = false)
        var session: PropagationSession? = null
        var steps = 0
        while (session == null) {
            allowPause = prep.rootStarted
            session = prep.advance()
            steps++
            assertTrue(steps < 5000, "staged preparation failed to complete")
        }
        assertTrue(polls > 0, "expected pause polling during staged root propagation")
        for (v in 0 until n) assertEquals(true, session.boolValue(v), "x$v should be forced true")
    }

    private fun enumerateBoolSolutions(numVars: Int, satisfies: (BooleanArray) -> Boolean): List<BooleanArray> {
        val out = ArrayList<BooleanArray>()
        val assignment = BooleanArray(numVars)
        for (mask in 0 until (1 shl numVars)) {
            for (v in 0 until numVars) assignment[v] = ((mask ushr v) and 1) != 0
            if (satisfies(assignment)) out.add(assignment.copyOf())
        }
        return out
    }

    private fun assertAllReasonsEntailed(
        state: PropagationState,
        solutions: List<BooleanArray>,
        result: PropagationResult,
    ) {
        when (result) {
            is PropagationResult.Implied -> {
                for (b in 0 until state.problem.numBoolVars) {
                    val value = state.boolValues[b] ?: continue
                    val raw = state.booleanReasons.antecedentsAt(b) ?: continue
                    val clause = state.reasonOf(raw) ?: continue
                    for (sol in solutions) {
                        val ok = sol[b] == value || clause.any { lit -> Lit.evaluate(lit, sol[Lit.variable(lit)]) }
                        assertTrue(ok, "deduction b$b=$value not implied by ${clause.toList()}")
                    }
                }
            }

            is PropagationResult.Unsat -> {
                val conflict = checkNotNull(state.factorAt(0).conflictReason(state, 0))
                for (sol in solutions) {
                    val ok = conflict.any { lit -> Lit.evaluate(lit, sol[Lit.variable(lit)]) }
                    assertTrue(ok, "conflict clause ${conflict.toList()} refuted a valid solution")
                }
            }

            is PropagationResult.BudgetCapped -> error("unexpected budget cap")
        }
    }
}
