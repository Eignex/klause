package com.eignex.klause.factor.arithmetic

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lowering.wideDivModRows
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class DivModWideTest {
    @Test
    fun `aliased affine roles should agree with private equivalent rows`() {
        val source = DivMod(
            WideAffineInt(mapOf(0 to BIG_ONE), bigIntOf(7)),
            bigIntOf(3),
            WideAffineInt(mapOf(1 to BIG_ONE), BIG_ZERO),
            WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
        )
        val mapped = source.remap(VarRemap(intArrayOf(), intArrayOf(0, 0, 1))) as DivMod
        val domains = arrayOf(IntDomain(-3, 3), IntDomain(0, 2))
        for (factors in listOf(arrayOf<Factor>(mapped), wideDivModRows(mapped).toTypedArray<Factor>())) {
            val problem = Problem(0, 2, domains, factors)
            val assignments = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(
                randomSeed = 0L,
                maxDecisions = 100,
            ))
                .map { it.intValue(0) to it.intValue(1) }.toSet()

            assertEquals(setOf(3L to 1L), assignments)
        }
    }

    @Test
    fun `wide truncating division should solve negative dividends toward zero`() {
        val cases = listOf(
            Triple(-7L, 3L, -2L to -1L),
            Triple(-7L, -3L, 2L to -1L),
            Triple(7L, -3L, -2L to 1L),
            Triple(7L, 3L, 2L to 1L),
        )
        val codecs = FactorCodecs.builtin
        for ((dividend, divisor, expected) in cases) {
            val raw = DivMod(
                WideAffineInt(emptyMap(), bigIntOf(dividend)),
                bigIntOf(divisor),
                WideAffineInt(mapOf(0 to BIG_ONE), BIG_ZERO),
                WideAffineInt(mapOf(1 to BIG_ONE), BIG_ZERO),
                DivisionConvention.TRUNCATING,
            )
            val decoded = codecs.decodeFromJsonElement(codecs.encodeToJsonElement(raw))
            for (factor in listOf(raw, decoded)) {
                val problem = Problem(0, 2, arrayOf(IntDomain(-5, 5), IntDomain(-3, 3)), arrayOf(factor))
                val solver = BacktrackSolver(problem.bake())
                val assignments = solver.enumerate(BacktrackParams(randomSeed = 0L, maxDecisions = 100))
                    .map { it.intValue(0) to it.intValue(1) }.toSet()

                assertEquals(setOf(expected), assignments, "$dividend / $divisor")
                val fixed = assertIs<SolveResult.Sat>(
                    solver.solve(
                        BacktrackParams(
                            randomSeed = 0L,
                            assumptions = Assumptions(ints = mapOf(0 to expected.first)),
                        ),
                    ),
                )
                assertEquals(expected.second, fixed.assignment.intValue(1))
            }
        }
    }

    @Test
    fun `wide truncating sign deductions and conflicts should carry sound explanations`() {
        val factor = DivMod(
            WideAffineInt(mapOf(0 to BIG_ONE), BIG_ZERO),
            bigIntOf(3),
            WideAffineInt(mapOf(1 to BIG_ONE), BIG_ZERO),
            WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
            DivisionConvention.TRUNCATING,
        )
        val problem = Problem(0, 3, arrayOf(IntDomain(-7, 7), IntDomain(-3, 3), IntDomain(-2, 2)), arrayOf(factor))

        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "wide-truncating-neg-dividend") { state ->
                state.tightenIntMax(0, -1L)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "wide-truncating-sign-conflict") { state ->
                state.setInt(0, -7L) && state.setInt(1, -3L) && state.setInt(2, 2L)
            },
        )
    }
}
