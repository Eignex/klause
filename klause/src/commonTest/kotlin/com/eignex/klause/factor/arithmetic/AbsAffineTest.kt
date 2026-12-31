package com.eignex.klause.factor.arithmetic

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.assertGrades
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.evidence.absSourceWitnessContext
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.unaryMinus
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class AbsAffineTest : RuntimeInitializedTest() {
    @Test
    fun `finite wide absolute value should retain digit coordinates and the native relation`() {
        val magnitude = parseBigInt("9223372036854775808")
        val source = intProblem(
            Abs(WideAffineInt(mapOf(0 to magnitude), BIG_ZERO), WideAffineInt(emptyMap(), magnitude)),
            IntDomain(-2, 2),
        )
        assertNotNull(source.factors.filterIsInstance<Abs>().singleOrNull { it.isAffine })

        val values = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) }.toSet()

        assertEquals(setOf(-1L, 1L), values)
    }

    @Test
    fun `wide source witnesses should preserve magnitudes beyond signed word coordinates`() {
        val magnitude = parseBigInt("9223372036854775808")
        val doubled = parseBigInt("18446744073709551616")
        val openInt = SourceIntDomains.ofBounds(
            IntBounds.fromFiniteBounds(
                longArrayOf(0L),
                longArrayOf(0L),
                openLo = booleanArrayOf(true),
                openHi = booleanArrayOf(true),
                packedOpenLo = null,
                packedOpenHi = null,
            ),
        )
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            declaredIntDomains = openInt,
            factors = arrayOf(
                Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, magnitude),
                Abs(WideAffineInt(mapOf(0 to BIG_ONE), magnitude), WideAffineInt(emptyMap(), doubled)),
            ),
        )
        val context = assertNotNull(source.absSourceWitnessContext(LinearObjective(), ExecutionControl.Never))

        val result = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source)
            .solve(BacktrackParams(randomSeed = 0L)))
        val sample = result.assignment.toSample(source)

        assertEquals("9223372036854775808", result.assignment.intValue(0))
        assertTrue(assertNotNull(sample.exactInts).any { !it.fitsLong() })
        assertTrue(source.factors.filterIsInstance<Abs>().single { it.isAffine }.isSatisfied(sample::exactIntValue))
        assertEquals(
            SourceEvidenceCheck.Checked,
            assertNotNull(context.semanticsChecker).witness(sample, context.scope, ExecutionControl.Never),
        )
    }

    @Test
    fun `affine absolute value aliases should retain only nonnegative expression values`() {
        val expression = WideAffineInt(mapOf(0 to parseBigInt("9223372036854775808")), BIG_ZERO)
        val source = Problem(0, 1, arrayOf(IntDomain(-2, 2)), arrayOf(Abs(expression, expression)))

        val values = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) }.toSet()

        assertEquals(setOf(0L, 1L, 2L), values)
    }

    @Test
    fun `affine absolute value should filter the magnitude of a constant outside signed word range`() {
        val magnitude = parseBigInt("9223372036854775808")
        val source = intProblem(
            Abs(
                WideAffineInt(emptyMap(), -magnitude),
                WideAffineInt(mapOf(0 to magnitude), BIG_ZERO),
            ),
            IntDomain(0, 2),
        )

        val values = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) }.toList()

        assertEquals(listOf(1L), values)
    }

    @Test
    fun `affine absolute value remapping should coalesce every aliased expression term`() {
        val relation = Abs(
            WideAffineInt(mapOf(0 to BIG_ONE, 1 to -BIG_ONE), bigIntOf(-2)),
            WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
        )
        val mapping = VarRemap(intArrayOf(), intArrayOf(0, 0, 1))

        val remapped = relation.remap(mapping) as Abs

        assertEquals(emptyMap(), checkNotNull(remapped.affineOperand).coefficients)
        assertEquals(relation.remapStructuralHash(mapping), remapped.structuralKey().hashCode())
        assertTrue(remapped.isSatisfied { bigIntOf(if (it == 1) 2 else 99) })
        assertTrue(remapped.variables.ints.contentEquals(intArrayOf(1)))
    }

    @Test
    fun `affine absolute value bound deductions should carry sound explanations`() {
        val sumAbs = affineSumAbsProblem()
        val cases = listOf<Pair<String, (PropagationState) -> Boolean>>(
            "affine-abs-lower" to { state -> state.tightenIntMin(0, 1L) && state.tightenIntMin(1, 1L) },
            "affine-abs-upper" to { state ->
                state.tightenIntMin(0, -1L) && state.tightenIntMax(0, 1L) &&
                    state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L)
            },
        )

        for ((label, narrow) in cases) {
            assertEquals(Outcome.DEDUCTION, PropagationReasonOracle.assertReasonsImply(sumAbs, label, narrow = narrow))
        }
    }

    @Test
    fun `affine absolute value bound conflicts should carry sound explanations`() {
        val sumAbs = affineSumAbsProblem()
        val cases = listOf<Pair<String, (PropagationState) -> Boolean>>(
            "affine-abs-lower-conflict" to { state ->
                state.tightenIntMin(0, 1L) && state.tightenIntMin(1, 1L) && state.tightenIntMax(2, 1L)
            },
            "affine-abs-upper-conflict" to { state ->
                state.tightenIntMin(0, -1L) && state.tightenIntMax(0, 1L) &&
                    state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L) && state.tightenIntMin(2, 3L)
            },
        )

        for ((label, narrow) in cases) {
            assertEquals(Outcome.CONFLICT, PropagationReasonOracle.assertReasonsImply(sumAbs, label, narrow = narrow))
        }
    }

    @Test
    fun `affine absolute value sign-selected branch deductions should carry sound explanations`() {
        val sumAbs = affineSumAbsProblem()
        val shared = affineSharedAbsProblem()
        val cases = listOf<Triple<String, Problem, (PropagationState) -> Boolean>>(
            Triple("affine-abs-positive-sign", sumAbs) { state ->
                state.tightenIntMin(0, 1L) && state.tightenIntMin(1, 0L) && state.tightenIntMax(2, 2L)
            },
            Triple("affine-abs-negative-sign", sumAbs) { state ->
                state.tightenIntMax(0, -1L) && state.tightenIntMax(1, 0L) && state.tightenIntMax(2, 2L)
            },
            Triple("affine-abs-refuted-negative-branch", shared) { state ->
                state.tightenIntMin(0, 0L) && state.tightenIntMax(0, 2L) && state.tightenIntMin(1, -1L)
            },
            Triple("affine-abs-refuted-positive-branch", shared) { state ->
                state.tightenIntMin(0, -2L) && state.tightenIntMax(0, 1L) &&
                    state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L)
            },
        )

        for ((label, problem, narrow) in cases) {
            assertEquals(Outcome.DEDUCTION, PropagationReasonOracle.assertReasonsImply(problem, label, narrow = narrow))
        }
    }

    @Test
    fun `affine absolute value branch conflicts should carry sound explanations`() {
        val shared = affineSharedAbsProblem()
        val cases = listOf<Pair<String, (PropagationState) -> Boolean>>(
            "affine-abs-both-branches-refuted" to { state ->
                state.tightenIntMin(0, 0L) && state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L)
            },
            "affine-abs-branch-parity-conflict" to { state ->
                state.tightenIntMin(0, -1L) && state.tightenIntMax(0, 0L) && state.setInt(1, -1L)
            },
        )

        for ((label, narrow) in cases) {
            assertEquals(Outcome.CONFLICT, PropagationReasonOracle.assertReasonsImply(shared, label, narrow = narrow))
        }
    }

    @Test
    fun `wide affine absolute value deductions should carry sound explanations`() {
        val wideProblem = wideAffineAbsProblem()

        val outcome = PropagationReasonOracle.assertReasonsImply(wideProblem, "affine-abs-wide-deduction") { state ->
            state.tightenIntMin(0, 1L) && state.tightenIntMax(1, 1L)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `wide affine absolute value conflicts should carry sound explanations`() {
        val wideProblem = wideAffineAbsProblem()

        val outcome = PropagationReasonOracle.assertReasonsImply(wideProblem, "affine-abs-wide-conflict") { state ->
            state.tightenIntMin(0, 2L) && state.tightenIntMax(1, 1L)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    private fun affineSumAbsProblem(): Problem = intProblem(
        Abs(
            WideAffineInt(mapOf(0 to BIG_ONE, 1 to BIG_ONE), BIG_ZERO),
            WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
        ),
        IntDomain(-2, 2),
        IntDomain(-2, 2),
        IntDomain(0, 4),
    )

    private fun affineSharedAbsProblem(): Problem = intProblem(
        Abs(
            WideAffineInt(mapOf(0 to BIG_ONE, 1 to BIG_ONE), BIG_ZERO),
            WideAffineInt(mapOf(0 to BIG_ONE), bigIntOf(2)),
        ),
        IntDomain(-3, 3),
        IntDomain(-3, 3),
    )

    private fun wideAffineAbsProblem(): Problem {
        val wide = parseBigInt("9223372036854775808")
        return intProblem(
            Abs(
                WideAffineInt(mapOf(0 to wide), BIG_ZERO),
                WideAffineInt(mapOf(1 to wide), BIG_ZERO),
            ),
            IntDomain(-2, 2),
            IntDomain(0, 2),
        )
    }

    @Test
    fun `overlapping affine absolute value roles should replace every occurrence in move grading`() {
        val wide = parseBigInt("9223372036854775808")
        val source = intProblem(
            Abs(
                WideAffineInt(mapOf(0 to wide, 2 to BIG_ONE), BIG_ONE),
                WideAffineInt(mapOf(1 to wide, 2 to BIG_ONE), BIG_ONE),
            ),
            *Array(3) { IntDomain(-2, 2) },
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        for (variable in 0..2) {
            state.assignment.setInt(variable, -1L)
            state.recompute()
            state.assertGrades(Move.IntSet(variable, 1L))
        }
    }
}
