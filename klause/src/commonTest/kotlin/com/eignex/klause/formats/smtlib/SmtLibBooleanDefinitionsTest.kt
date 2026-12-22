package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibBooleanDefinitionsTest {
    @Test
    fun `cancelled empty Boolean definitions should not emit a constant`() {
        for (conjunction in listOf(false, true)) {
            val builder = Compiler.Builder(DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI,
                sourceCancellation = ExecutionControl { true })

            assertFailsWith<PolynomialSourceInterrupted> {
                if (conjunction) builder.reifyAnd(emptyList()) else builder.reifyOr(emptyList())
            }

            assertTrue(builder.factors.isEmpty())
            assertEquals(0, builder.nextBool)
        }
    }

    @Test
    fun `one comparison should not allocate a singleton Boolean wrapper`() {
        for (sort in listOf("Int", "Real")) {
            val source = admitSmt("(declare-const x $sort) (assert (not (<= x 0)))")

            assertEquals(1, source.model.numBoolVars)
        }
    }

    @Test
    fun `neutral and repeated operands should retain the source literal truth`() {
        for (expression in listOf("(and p true p)", "(or p false p)")) {
            for (truth in listOf(false, true)) {
                val source = admitSmt(
                    """
                        (declare-const p Bool)
                        (declare-const q Bool)
                        (declare-const x Real)
                        (assert (= p $truth))
                        (assert (= q $expression))
                    """.trimIndent(),
                )

                val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

                val point = assertIs<OpenTheoryResult.Sat>(result).assignment
                assertEquals(truth, point.boolValue(source.boolVarNames.getValue("q")))
            }
        }
    }

    @Test
    fun `Boolean equivalence identities should preserve either input polarity`() {
        for (truth in listOf(false, true)) {
            val expressions = listOf(
                "(= p p)" to true,
                "(= p (not p))" to false,
                "(= p true)" to truth,
                "(= p false)" to !truth,
                "(= true p)" to truth,
                "(= false p)" to !truth,
            )
            for ((expression, expected) in expressions) {
                val source = admitSmt(
                    """
                        (declare-const p Bool)
                        (declare-const q Bool)
                        (declare-const x Real)
                        (assert (= p $truth))
                        (assert (= q $expression))
                    """.trimIndent(),
                )

                val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

                val point = assertIs<OpenTheoryResult.Sat>(result).assignment
                assertEquals(expected, point.boolValue(source.boolVarNames.getValue("q")))
            }
        }
    }
}
