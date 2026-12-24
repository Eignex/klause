package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class FlatZincSetDifferenceTest {
    @Test
    fun `set difference should reject uncancelled members outside the result universe`() {
        val cases = listOf("set_diff" to "{1}", "fzn_set_diff" to "1..2")
        for ((predicate, rightUniverse) in cases) {
            val program = parseFlatZinc(
                """
                var set of {2}: left = {2};
                var set of $rightUniverse: right = {1};
                var set of {1}: result;
                constraint $predicate(left, right, result);
                solve satisfy;
                """.trimIndent(),
            )

            val result = BacktrackSolver(program.problem.bake()).solve(BacktrackParams(randomSeed = 0L))

            assertIs<SolveResult.Unsat>(result, predicate)
        }
    }

    @Test
    fun `set difference should allow an excluded member cancelled by the right input`() {
        val program = parseFlatZinc(
            """
            var set of {1}: result :: output_var;
            constraint set_diff({1, 2}, {2, 3}, result);
            solve satisfy;
            """.trimIndent(),
        )

        val result = BacktrackSolver(program.problem.bake()).solve(BacktrackParams(randomSeed = 0L))

        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals("result = {1};", writeFlatZincSolution(program, sat.assignment).lineSequence().first())
    }
}
