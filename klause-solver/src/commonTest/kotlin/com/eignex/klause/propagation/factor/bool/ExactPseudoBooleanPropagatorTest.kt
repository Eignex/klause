package com.eignex.klause.propagation.factor.bool

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ExactPseudoBooleanPropagatorTest {

    private val scale = parseBigInt("100000000000000000000")

    private fun pos(vararg vars: Int) = IntArray(vars.size) { Lit.make(vars[it], true) }

    @Test
    fun `watched exact PB should preserve watch weight invariant after heavy-to-light failure and backtrack`() {
        // 100·S·x0 + 100·S·x1 + 1·S·x2 + 1·S·x3 >= 100·S: watchTarget = 200·S, initially watching {x0, x1}.
        val weights = arrayOf(bigIntOf(100) * scale, bigIntOf(100) * scale, scale, scale)
        val problem = boolProblem(4, PseudoBoolean(weights, pos(0, 1, 2, 3), PbOp.GE, bigIntOf(100) * scale))
        val session = PropagationSession(problem, nativeSat = false)

        // Falsifying x0 cannot reach watchTarget with {x1, x2, x3}, so it pins x1=true without dropping x0's watch.
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(true, session.boolValue(1))

        // After backtracking to root, falsifying x0 again must still wake and pin x1=true.
        session.popToLevel(0)
        assertNull(session.boolValue(0))
        assertNull(session.boolValue(1))
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(true, session.boolValue(1))

        // Backtrack and falsify x1: must wake and pin x0=true.
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `watched exact PB should handle watch replacement growth shrink and LE EQ forms`() {
        // f0: 4·S·x0 + 4·S·x1 + 2·S·x2 + 2·S·x3 + 2·S·x4 >= 4·S (watchTarget = 8·S)
        // f1: 3·S·x0 + 3·S·x1 + 2·S·x2 <= 5·S
        // f2: 2·S·x3 + 2·S·x4 == 2·S
        val f0 = PseudoBoolean(
            arrayOf(
                bigIntOf(4) * scale,
                bigIntOf(4) * scale,
                bigIntOf(2) * scale,
                bigIntOf(2) * scale,
                bigIntOf(2) * scale,
            ),
            pos(0, 1, 2, 3, 4),
            PbOp.GE,
            bigIntOf(4) * scale,
        )
        val f1 = PseudoBoolean(
            arrayOf(bigIntOf(3) * scale, bigIntOf(3) * scale, bigIntOf(2) * scale),
            pos(0, 1, 2),
            PbOp.LE,
            bigIntOf(5) * scale,
        )
        val f2 = PseudoBoolean(
            arrayOf(bigIntOf(2) * scale, bigIntOf(2) * scale),
            pos(3, 4),
            PbOp.EQ,
            bigIntOf(2) * scale,
        )
        val session = PropagationSession(boolProblem(5, f0, f1, f2), nativeSat = false)

        // Falsifying x0 replaces one heavy watch with two lighter watches {x2, x3}, leaving no pins yet.
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertNull(session.boolValue(1))

        // Setting x3=true forces x4=false via f2 (EQ LE side).
        assertIs<PropagationResult.Implied>(session.pinBool(3, true))
        assertEquals(false, session.boolValue(4))

        // Setting x1=false and x2=false violates f0 (only x3=true gives 2·S < 4·S).
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertIs<PropagationResult.Unsat>(session.pinBool(2, false))

        // Backtrack and test f1 (LE): x0=true forces x1=false.
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertEquals(false, session.boolValue(1))
    }

    @Test
    fun `watched exact PB solver should decide satisfiable and unsatisfiable wide models soundly`() {
        val w = arrayOf(bigIntOf(2) * scale, bigIntOf(2) * scale, bigIntOf(2) * scale)
        val unsat = boolProblem(
            3,
            PseudoBoolean(w, pos(0, 1, 2), PbOp.GE, bigIntOf(4) * scale),
            PseudoBoolean(w, pos(0, 1, 2), PbOp.LE, bigIntOf(2) * scale),
        )
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(unsat.bake()).solve(BacktrackParams(pbLearning = true, randomSeed = 1L)),
        )
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(unsat.bake()).solve(BacktrackParams(pbLearning = false, randomSeed = 1L)),
        )

        val sat = boolProblem(
            3,
            PseudoBoolean(w, pos(0, 1, 2), PbOp.EQ, bigIntOf(4) * scale),
            PseudoBoolean(arrayOf(scale, scale), pos(0, 1), PbOp.LE, scale),
        )
        val solved = assertIs<SolveResult.Sat>(
            BacktrackSolver(sat.bake()).solve(BacktrackParams(pbLearning = true, randomSeed = 1L)),
        )
        assertTrue(solved.assignment.boolValue(2))
        assertTrue(solved.assignment.boolValue(0) != solved.assignment.boolValue(1))
    }

    @Test
    fun `watched exact PB should subscribe outside candidates when replacement falls short of target`() {
        // 4S·x0 + 4S·x1 + S·x2 + S·x3 + S·x4 + S·x5 >= 5S: initial watches are {x0, x1, x2} (sum 9S).
        // Falsifying x0 forces x1=true without reaching 9S; falsifying x2..x4 must still wake and force x5=true.
        val weights = arrayOf(bigIntOf(4) * scale, bigIntOf(4) * scale, scale, scale, scale, scale)
        val problem = boolProblem(6, PseudoBoolean(weights, pos(0, 1, 2, 3, 4, 5), PbOp.GE, bigIntOf(5) * scale))
        val session = PropagationSession(problem, nativeSat = false)

        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(true, session.boolValue(1))
        assertIs<PropagationResult.Implied>(session.pinBool(2, false))
        assertIs<PropagationResult.Implied>(session.pinBool(3, false))
        assertNull(session.boolValue(5))
        assertIs<PropagationResult.Implied>(session.pinBool(4, false))
        assertEquals(true, session.boolValue(5))

        session.popToLevel(2)
        assertIs<PropagationResult.Implied>(session.pinBool(3, false))
        assertIs<PropagationResult.Implied>(session.pinBool(5, false))
        assertEquals(true, session.boolValue(4))
    }
}
