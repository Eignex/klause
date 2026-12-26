package com.eignex.klause.factor.arithmetic

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.assertGrades
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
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

class AffineAbsTest : RuntimeInitializedTest() {
    @Test
    fun `finite wide absolute value should retain digit coordinates and the native relation`() {
        val input = admitSmt(
            "(declare-const x Int) (assert (<= (- 2) x 2)) " +
                "(assert (= (abs (* 9223372036854775808 x)) 9223372036854775808))",
        )
        val source = input.model
        assertNotNull(source.factors.filterIsInstance<Abs>().singleOrNull { it.isAffine })
        val operand = input.intVarNames.getValue("x")

        val values = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(operand) }.toSet()

        assertEquals(setOf(-1L, 1L), values)
    }

    @Test
    fun `wide source witnesses should preserve magnitudes beyond signed word coordinates`() {
        val input = admitSmt(
            "(declare-const x Int) (assert (= x 9223372036854775808)) " +
                "(assert (= (abs (+ 9223372036854775808 x)) 18446744073709551616))",
        )
        val source = input.model
        val context = assertNotNull(source.absSourceWitnessContext(LinearObjective(), ExecutionControl.Never))

        val result = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(source)
            .solve(BacktrackParams(randomSeed = 0L)))
        val sample = result.assignment.toSample(source)

        assertEquals("9223372036854775808", result.assignment.intValue(input.intVarNames.getValue("x")))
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
    fun `affine absolute value deductions and conflicts should carry sound explanations`() {
        val sumAbs = intProblem(
            Abs(
                WideAffineInt(mapOf(0 to BIG_ONE, 1 to BIG_ONE), BIG_ZERO),
                WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
            ),
            IntDomain(-2, 2),
            IntDomain(-2, 2),
            IntDomain(0, 4),
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(sumAbs, "affine-abs-lower") { state ->
                state.tightenIntMin(0, 1L) && state.tightenIntMin(1, 1L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(sumAbs, "affine-abs-lower-conflict") { state ->
                state.tightenIntMin(0, 1L) && state.tightenIntMin(1, 1L) && state.tightenIntMax(2, 1L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(sumAbs, "affine-abs-upper") { state ->
                state.tightenIntMin(0, -1L) && state.tightenIntMax(0, 1L) &&
                    state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(sumAbs, "affine-abs-upper-conflict") { state ->
                state.tightenIntMin(0, -1L) && state.tightenIntMax(0, 1L) &&
                    state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L) && state.tightenIntMin(2, 3L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(sumAbs, "affine-abs-positive-sign") { state ->
                state.tightenIntMin(0, 1L) && state.tightenIntMin(1, 0L) && state.tightenIntMax(2, 2L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(sumAbs, "affine-abs-negative-sign") { state ->
                state.tightenIntMax(0, -1L) && state.tightenIntMax(1, 0L) && state.tightenIntMax(2, 2L)
            },
        )
    }

    @Test
    fun `affine absolute value branch refutations and wide coefficients should carry sound explanations`() {
        val shared = intProblem(
            Abs(
                WideAffineInt(mapOf(0 to BIG_ONE, 1 to BIG_ONE), BIG_ZERO),
                WideAffineInt(mapOf(0 to BIG_ONE), bigIntOf(2)),
            ),
            IntDomain(-3, 3),
            IntDomain(-3, 3),
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(shared, "affine-abs-both-branches-refuted") { state ->
                state.tightenIntMin(0, 0L) && state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(shared, "affine-abs-refuted-negative-branch") { state ->
                state.tightenIntMin(0, 0L) && state.tightenIntMax(0, 2L) && state.tightenIntMin(1, -1L)
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(shared, "affine-abs-refuted-positive-branch") { state ->
                state.tightenIntMin(0, -2L) && state.tightenIntMax(0, 1L) &&
                    state.tightenIntMin(1, -1L) && state.tightenIntMax(1, 1L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(shared, "affine-abs-branch-parity-conflict") { state ->
                state.tightenIntMin(0, -1L) && state.tightenIntMax(0, 0L) && state.setInt(1, -1L)
            },
        )

        val wide = parseBigInt("9223372036854775808")
        val wideProblem = intProblem(
            Abs(
                WideAffineInt(mapOf(0 to wide), BIG_ZERO),
                WideAffineInt(mapOf(1 to wide), BIG_ZERO),
            ),
            IntDomain(-2, 2),
            IntDomain(0, 2),
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(wideProblem, "affine-abs-wide-deduction") { state ->
                state.tightenIntMin(0, 1L) && state.tightenIntMax(1, 1L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(wideProblem, "affine-abs-wide-conflict") { state ->
                state.tightenIntMin(0, 2L) && state.tightenIntMax(1, 1L)
            },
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
            for (old in -1L..1L) {
                for (target in -1L..1L) {
                    state.assignment.setInt(variable, old)
                    state.recompute()
                    state.assertGrades(Move.IntSet(variable, target))
                }
            }
        }
    }
}
