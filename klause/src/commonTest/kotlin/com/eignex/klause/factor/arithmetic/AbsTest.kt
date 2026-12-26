package com.eignex.klause.factor.arithmetic

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AbsTest {
    @Test
    fun `finite solutions should agree with the source absolute value over domains with holes`() {
        val source = intProblem(Abs(0, 1), IntDomain(-4, 4).excludeValue(-2), IntDomain(0, 4).excludeValue(3))

        val solutions = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints.toList() }.toSet()

        assertEquals(
            setOf(
                listOf(-4L, 4L),
                listOf(-1L, 1L),
                listOf(0L, 0L),
                listOf(1L, 1L),
                listOf(2L, 2L),
                listOf(4L, 4L),
            ),
            solutions,
        )
    }

    @Test
    fun `inverse filtering should remove unsupported signs and magnitudes`() {
        val source = Problem(0, 2, arrayOf(IntDomain(-5, 5).excludeValue(4), IntDomain(3, 4)), arrayOf(Abs(0, 1)))
        val session = PropagationSession(source)

        assertEquals(setOf(-4L, -3L, 3L), (-5L..5L).filter { it in session.intDomain(0) }.toSet())
    }

    @Test
    fun `minimum signed operand should have no finite absolute value`() {
        val source = intProblem(Abs(0, 1), IntDomain(Long.MIN_VALUE, Long.MIN_VALUE), IntDomain(0L, Long.MAX_VALUE))

        assertTrue(PropagationSession(source).isUnsatAtRoot)
    }

    @Test
    fun `maximum magnitude should remain representable`() {
        val source = intProblem(Abs(0, 1), IntDomain(-Long.MAX_VALUE, -Long.MAX_VALUE), IntDomain(0L, Long.MAX_VALUE))
        val session = PropagationSession(source)

        assertFalse(session.isUnsatAtRoot)
        assertEquals(Long.MAX_VALUE, session.intDomain(1).min)
    }

    @Test
    fun `result aliases should retain precisely the nonnegative solutions`() {
        val source = Problem(0, 1, arrayOf(IntDomain(-2, 2)), arrayOf(Abs(0, 0)))

        val solutions = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints.single() }.toSet()

        assertEquals(setOf(0L, 1L, 2L), solutions)
    }

    @Test
    fun `noninjective remapping should keep both semantic roles`() {
        val source = Abs(0, 1)
        val mapping = VarRemap(intArrayOf(), intArrayOf(2, 2))
        val mapped = source.remap(mapping)

        assertContentEquals(intArrayOf(2), mapped.intVars)
        assertEquals(Abs(2, 2).structuralKey(), mapped.structuralKey())
        assertEquals(mapped.structuralKey().hashCode(), source.remapStructuralHash(mapping))
    }

    @Test
    fun `Abs deductions should be implied by their reasons across bounds and holes`() {
        val problem = intProblem(Abs(0, 1), IntDomain(-3, 3), IntDomain(0, 3))

        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-result-max") { state ->
                state.tightenIntMax(1, 2L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-positive-range") { state ->
                state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 2L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-negative-range") { state ->
                state.tightenIntMin(0, -2L) && state.tightenIntMax(0, -1L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-holes-around-zero") { state ->
                state.excludeIntValue(0, -1L) && state.excludeIntValue(0, 0L) && state.excludeIntValue(0, 1L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-nonnegative-reverse") { state ->
                state.tightenIntMin(0, 0L) && state.tightenIntMin(1, 2L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-nonpositive-reverse") { state ->
                state.tightenIntMax(0, 0L) && state.tightenIntMin(1, 2L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-result-hole") { state ->
                state.excludeIntValue(1, 2L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-operand-holes") { state ->
                state.excludeIntValue(0, -2L) && state.excludeIntValue(0, 2L) && state.excludeIntValue(0, 0L)
            },
        )

        val rootHole = intProblem(Abs(0, 1), IntDomain(-3, 3), IntDomain(0, 3).excludeValue(2L))
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(rootHole, "abs-root-hole-edge") { state ->
                state.tightenIntMin(0, 2L)
            },
        )
    }

    @Test
    fun `Abs conflicts should carry sound explanations`() {
        val problem = intProblem(Abs(0, 1), IntDomain(-3, 3), IntDomain(-2, 3))

        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-negative-result") { state ->
                state.tightenIntMax(1, -1L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-operand-too-high") { state ->
                state.tightenIntMin(0, 3L) && state.tightenIntMax(1, 2L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-operand-too-low") { state ->
                state.tightenIntMax(0, -3L) && state.tightenIntMax(1, 2L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-gap-conflict") { state ->
                state.excludeIntValue(0, -1L) && state.excludeIntValue(0, 0L) &&
                    state.excludeIntValue(0, 1L) && state.tightenIntMax(1, 1L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-upper-conflict") { state ->
                state.tightenIntMin(0, -1L) && state.tightenIntMax(0, 1L) && state.tightenIntMin(1, 2L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-operand-exclusion-conflict") { state ->
                state.setInt(0, 2L) && state.excludeIntValue(1, 2L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "abs-result-exclusion-conflict") { state ->
                state.setInt(1, 2L) && state.excludeIntValue(0, -2L) && state.excludeIntValue(0, 2L)
            },
        )

        val aliased = intProblem(Abs(0, 0), IntDomain(-2, 2))
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(aliased, "abs-aliased-conflict") { state ->
                state.tightenIntMax(0, -1L)
            },
        )
    }
}
