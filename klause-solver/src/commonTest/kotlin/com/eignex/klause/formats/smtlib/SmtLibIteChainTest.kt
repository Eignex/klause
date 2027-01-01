package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.table.Element
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibIteChainTest {

    private companion object {
        // Wider than the arm constants.
        const val SEL_LO = 0
        const val SEL_HI = 25

        // 16 keys is the shortest chain the collapse accepts.
        const val KEY_LO = 5
        const val KEY_HI = 20

        val KEYS = (KEY_LO..KEY_HI).toList()
    }

    private fun chain(default: String, arm: (Int) -> String): String =
        KEYS.foldRight(default) { k, rest -> "(ite (= s $k) ${arm(k)} $rest)" }

    private fun model(body: String, extraDecls: String = ""): String =
        """
        (declare-const s Int) (declare-const r Int)
        $extraDecls
        (assert (>= s $SEL_LO)) (assert (<= s $SEL_HI))
        (assert (>= r (- 10000))) (assert (<= r 10000))
        (assert (= r $body))
        (check-sat)
        """.trimIndent()

    private fun resultPerSelector(body: String): List<Long> = (SEL_LO..SEL_HI).map { v ->
        val parsed = admitSmt(model(body, "(assert (= s $v))"))
        val r = parsed.intVarNames.getValue("r")
        val solved = BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0L))
        assertIs<OpenTheoryResult.Sat>(solved, "no solution for s = $v").assignment.intValue(r).toLong()
    }

    @Test
    fun `a chain on an unbounded selector should keep source bounds open`() {
        val text = """
            (declare-const s Int) (declare-const r Int)
            (assert (= r ${chain("s") { "${it * 10}" }}))
            (check-sat)
        """.trimIndent()

        val parsed = admitSmt(text)
        val selector = parsed.intVarNames.getValue("s")
        val selections = parsed.model.factors.filterIsInstance<Element>()

        assertFalse(parsed.model.intBounds.hasLower(selector))
        assertFalse(parsed.model.intBounds.hasUpper(selector))
        assertTrue(selections.isEmpty())
    }

    @Test
    fun `a chain repeating an arm constant should keep the first arm that matches`() {
        val body = "(ite (= s 7) 1 ${chain("s") { if (it == 7) "2" else "${it * 10}" }})"
        val expected = (SEL_LO..SEL_HI).map {
            when {
                it == 7 -> 1L
                it in KEYS -> it * 10L
                else -> it.toLong()
            }
        }

        assertEquals(expected, resultPerSelector(body))
    }
}
