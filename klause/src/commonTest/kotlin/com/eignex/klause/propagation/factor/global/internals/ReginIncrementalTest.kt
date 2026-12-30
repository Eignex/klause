package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ReginIncrementalTest {

    @Test
    fun `permutation AllDifferent should certify fixpoint via fast path after broken matched edges`() {
        val n = 8
        val vars = IntArray(n) { it }
        val problem = Problem(0, n, Array(n) { IntDomain(0, (n - 1).toLong()) }, listOf(AllDifferent(vars)))
        val state = rootPropagatedState(problem)
        val cache = state.refPayload[0] as ReginCache
        val inc = assertNotNull(cache.existingIncremental(vars))
        assertEquals(n, inc.valueCap)
        assertEquals(1, inc.labelsValid.value)
        val root = state.mark()

        // Force variable 0 to a value held by another variable, breaking two matched edges (direct swap).
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        val target = (inc.matchVar[0] + 1) % n
        val targetVal = assertNotNull(cache.sourceValueForRowOrNull(0, target))
        val displaced = inc.matchVal[target]
        check(state.setInt(0, targetVal))
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(0, inc.labelsValid.value)
        assertEquals(target, inc.matchVar[0])
        assertTrue(targetVal !in state.intDomains[displaced])

        // Exclude variable 0's old value from the next displaced variable so repair requires a 2-hop relay.
        state.undoTo(root)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        val oldVal0 = inc.matchVar[0]
        val oldRaw0 = assertNotNull(cache.sourceValueForRowOrNull(0, oldVal0))
        val val1 = (oldVal0 + 1) % n
        val raw1 = assertNotNull(cache.sourceValueForRowOrNull(0, val1))
        val holder1 = inc.matchVal[val1]
        check(state.excludeIntValue(holder1, oldRaw0))
        check(state.setInt(0, raw1))
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(0, inc.labelsValid.value)
        assertEquals(val1, inc.matchVar[0])
        // Every variable retains a distinct, live matched value after 2-hop repair.
        val matched = HashSet<Int>()
        for (i in 0 until n) {
            val m = inc.matchVar[i]
            val raw = assertNotNull(cache.sourceValueForRowOrNull(i, m))
            assertTrue(m in 0 until n && matched.add(m))
            assertTrue(raw in state.intDomains[i])
        }
    }

    @Test
    fun `permutation AllDifferent should fall back to Tarjan pruning and keep Hall reasons sound`() {
        val n = 6
        val vars = IntArray(n) { it }
        val problem = Problem(0, n, Array(n) { IntDomain(0, (n - 1).toLong()) }, listOf(AllDifferent(vars)))

        // Restricting x0 and x1 to {0, 1} creates a Hall pair that splits the permutation SCC.
        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "perm-hall-deduction") { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        // Restricting three variables to {0, 1} creates a Hall conflict.
        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "perm-hall-conflict") { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.tightenIntMax(2, 1)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `permutation AllDifferent should restore matching and pruning cleanly across sibling branches`() {
        val n = 6
        val vars = IntArray(n) { it }
        val problem = Problem(0, n, Array(n) { IntDomain(0, (n - 1).toLong()) }, listOf(AllDifferent(vars)))
        val session = PropagationSession(problem)

        assertIs<PropagationResult.Implied>(session.pinInt(0, 2))
        assertIs<PropagationResult.Implied>(session.pinInt(1, 4))
        assertTrue(2L !in session.intDomain(3) && 4L !in session.intDomain(3))
        session.popToLevel(0)

        assertIs<PropagationResult.Implied>(session.pinInt(0, 5))
        assertTrue(2L in session.intDomain(3) && 4L in session.intDomain(3) && 5L !in session.intDomain(3))
    }

    @Test
    fun `blocked n-queens with permutation and diagonal AllDifferent should match exact solution count`() {
        val n = 6
        val vars = IntArray(n) { it }
        val domains = Array(n) { i ->
            if (i == 0) IntDomain(0, (n - 1).toLong()).excludeValue(1) else IntDomain(0, (n - 1).toLong())
        }
        fun diagonal(sign: Long): AllDifferent = AllDifferent(
            List(n) { i ->
                AllDifferent.Operand(
                    intArrayOf(Term.ofIntVar(i)),
                    listOf(BigFraction.ONE),
                    BigFraction.ofLong(sign * i.toLong()),
                )
            },
        )
        val problem = Problem(
            0,
            n,
            domains,
            arrayOf<Factor>(AllDifferent(vars), diagonal(1L), diagonal(-1L)),
        )

        val solutions = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        // Standard 6-queens has 4 solutions, one of which has q[0] = 1; excluding q[0] = 1 leaves 3.
        assertEquals(3, solutions.size)
        for (sol in solutions) {
            assertEquals(n, sol.ints.toSet().size)
            assertEquals(n, (0 until n).map { sol.ints[it] + it }.toSet().size)
            assertEquals(n, (0 until n).map { sol.ints[it] - it }.toSet().size)
        }
    }
}
