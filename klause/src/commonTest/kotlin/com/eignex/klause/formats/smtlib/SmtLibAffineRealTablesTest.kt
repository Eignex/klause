package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.presolve.linear.AffineRealTables
import com.eignex.klause.presolve.linear.withAffineRealLinks
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibAffineRealTablesTest {
    @Test
    fun `a complete affine table links its scalar Boolean channels without rounding`() {
        val source = admitSmt(
            """
            (declare-const a Bool) (declare-const b Bool)
            (declare-const x Real) (declare-const y Real) (declare-const t Real)
            (assert (=> a (= x 6))) (assert (=> (not a) (= x 4)))
            (assert (=> b (= y 15))) (assert (=> (not b) (= y 10)))
            (assert (=> (and (not a) (not b)) (= t 5)))
            (assert (=> (and a (not b)) (= t 7)))
            (assert (=> (and (not a) b) (= t 8)))
            (assert (=> (and a b) (= t 10)))
            """.trimIndent(),
        )

        val row = (source.model.withAffineRealLinks(ExecutionControl.Never) ?: source.model)
            .factors.filterIsInstance<Linear>()
            .single { it.activator == LinearRow.ALWAYS && it.size == 3 }
        val constants = checkNotNull(row.integralConstants)

        assertEquals(LinearOp.EQ, row.relation)
        assertEquals(listOf("-10", "-6", "10"), (0 until row.size).map { constants.exactCoeff(it).toString() })
        assertEquals("-50", constants.exactBound.toString())
        assertEquals(0, source.model.numIntVars)
        assertEquals(3, source.model.numRealVars)
    }

    @Test
    fun `every original affine table branch retains its witness`() {
        for ((a, b, expected) in listOf(Triple(false, false, "5"), Triple(true, false, "7"),
            Triple(false, true, "8"), Triple(true, true, "10"))) {
            val source = admitSmt(
                """
                (declare-const a Bool) (declare-const b Bool)
                (declare-const x Real) (declare-const y Real) (declare-const t Real)
                (assert (=> a (= x 6))) (assert (=> (not a) (= x 4)))
                (assert (=> b (= y 15))) (assert (=> (not b) (= y 10)))
                (assert (=> (and (not a) (not b)) (= t 5)))
                (assert (=> (and a (not b)) (= t 7)))
                (assert (=> (and (not a) b) (= t 8)))
                (assert (=> (and a b) (= t 10)))
                (assert (= a $a)) (assert (= b $b))
                """.trimIndent(),
            )

            val result = BacktrackSolver.source(source.model).solve(BacktrackParams(randomSeed = 0L))

            assertEquals(expected, assertIs<OpenTheoryResult.Sat>(result).assignment
                .realValue(source.realVarNames.getValue("t")))
        }
    }

    @Test
    fun `a missing conflicting or nonlinear table entry withholds the affine relation`() {
        for (last in listOf("", "(assert (=> (and a b) (= t 11)))",
            "(assert (=> (and a b) (= t 10))) (assert (=> (and a b) (= t 12)))")) {
            val source = admitSmt(
                """
                (declare-const a Bool) (declare-const b Bool)
                (declare-const x Real) (declare-const y Real) (declare-const t Real)
                (assert (=> a (= x 6))) (assert (=> (not a) (= x 4)))
                (assert (=> b (= y 15))) (assert (=> (not b) (= y 10)))
                (assert (=> (and (not a) (not b)) (= t 5)))
                (assert (=> (and a (not b)) (= t 7)))
                (assert (=> (and (not a) b) (= t 8))) $last
                """.trimIndent(),
            )

            val rows = (source.model.withAffineRealLinks(ExecutionControl.Never) ?: source.model)
                .factors.filterIsInstance<Linear>()
                .filter { it.activator == LinearRow.ALWAYS && it.size == 3 }

            assertTrue(rows.isEmpty(), last)
        }
    }

    @Test
    fun `a complete table without every scalar channel supplies no affine relation`() {
        val source = admitSmt(
            """
            (declare-const a Bool) (declare-const b Bool)
            (declare-const x Real) (declare-const t Real)
            (assert (=> a (= x 6))) (assert (=> (not a) (= x 4)))
            (assert (=> (and (not a) (not b)) (= t 5)))
            (assert (=> (and a (not b)) (= t 7)))
            (assert (=> (and (not a) b) (= t 8)))
            (assert (=> (and a b) (= t 10)))
            """.trimIndent(),
        )

        val rows = (source.model.withAffineRealLinks(ExecutionControl.Never) ?: source.model)
            .factors.filterIsInstance<Linear>().filter { it.activator == LinearRow.ALWAYS }

        assertTrue(rows.isEmpty())
    }

    @Test
    fun `nested source conjunctions and shared equality bindings retain complete table coverage`() {
        val source = admitSmt(
            """
            (declare-const a Bool) (declare-const b Bool)
            (declare-const x Real) (declare-const y Real) (declare-const t Real)
            (assert (=> a (= x 1))) (assert (=> (not a) (= x 0)))
            (assert (=> b (= y 1))) (assert (=> (not b) (= y 0)))
            (assert (let ((na (and (not a) true)) (pa (and a true))
                          (nb (and (not b) true)) (pb (and b true)) (middle (= t 1)))
                (and (=> (and na nb) (= t 0)) (=> (and pa nb) middle)
                     (=> (and na pb) middle) (=> (and pa pb) (= t 2)))))
            """.trimIndent(),
        )

        val row = (source.model.withAffineRealLinks(ExecutionControl.Never) ?: source.model)
            .factors.filterIsInstance<Linear>()
            .single { it.activator == LinearRow.ALWAYS && it.size == 3 }
        val constants = checkNotNull(row.integralConstants)

        assertEquals(listOf("-1", "-1", "1"), (0 until row.size).map { constants.exactCoeff(it).toString() })
        assertEquals("0", constants.exactBound.toString())
    }

    @Test
    fun `a source arithmetic predicate cannot masquerade as a declared Boolean table input`() {
        val source = admitSmt(
            """
            (declare-const a Bool) (declare-const z Real)
            (declare-const x Real) (declare-const y Real) (declare-const t Real)
            (assert (=> a (= x 1))) (assert (=> (not a) (= x 0)))
            (assert (=> (<= z 0) (= y 1))) (assert (=> (> z 0) (= y 0)))
            (assert (=> (and (not a) (> z 0)) (= t 0)))
            (assert (=> (and a (> z 0)) (= t 1)))
            (assert (=> (and (not a) (<= z 0)) (= t 1)))
            (assert (=> (and a (<= z 0)) (= t 2)))
            """.trimIndent(),
        )

        val rows = (source.model.withAffineRealLinks(ExecutionControl.Never) ?: source.model)
            .factors.filterIsInstance<Linear>()
            .filter { it.activator == LinearRow.ALWAYS && it.size == 3 }

        assertTrue(rows.isEmpty())
    }

    @Test
    fun `exhausted optional capture supplies no partial table equation`() {
        val capture = AffineRealTables(ExecutionControl.Never, entryLimit = 1)
        capture.declarations(listOf(0, 1))
        capture.equality(4, 0, BIG_ONE, BIG_ZERO)
        capture.implication(intArrayOf(0, 4), trueLiteral = -1)

        assertTrue(capture.infer().isEmpty())
    }

    @Test
    fun `scalar capture forwards overridden caller charges and respects containing cancellation`() {
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = charged >= 64
            override val accounting = WorkMeter { units -> charged += units }
        }
        val capture = AffineRealTables(stop)
        capture.declarations(listOf(0, 1))

        assertFailsWith<PolynomialSourceInterrupted> {
            capture.equality(4, 0, bigIntOf(2L), BIG_ZERO)
        }
        assertTrue(charged >= 64)
    }

    @Test
    fun `containing cancellation is observed after an optional capture decline`() {
        var cancelled = false
        val capture = AffineRealTables(ExecutionControl { cancelled }, entryLimit = 0)
        capture.declarations(listOf(0, 1))
        cancelled = true

        assertFailsWith<PolynomialSourceInterrupted> { capture.infer() }
    }

    @Test
    fun `a completed table survives exhaustion while a later table is still being prepared`() {
        val capture = AffineRealTables(ExecutionControl.Never, entryLimit = 20_000)
        capture.declarations((0 until 8).toList())
        for (value in 0..2) {
            capture.equality(200 + 2 * value,
                8, BIG_ONE, bigIntOf(value.toLong()))
        }
        for (assignment in 0 until 4) {
            val cube = (0 until 2).map { variable ->
                2 * variable + if ((assignment and (1 shl variable)) == 0) 1 else 0
            }
            capture.conjunction(1000 + 2 * assignment, cube, trueLiteral = -1)
            capture.implication(intArrayOf(1000 + 2 * assignment, 200 + 2 * assignment.countOneBits()), -1)
        }
        for (variable in 0 until 8) {
            for (value in 0..1) {
                val equality = 400 + 4 * variable + 2 * value
                capture.equality(equality,
                    variable, BIG_ONE, bigIntOf(value.toLong()))
                capture.implication(intArrayOf(2 * variable + 1 - value, equality), trueLiteral = -1)
            }
        }
        capture.equality(900, 9, BIG_ONE, BIG_ZERO)
        for (assignment in 0 until 256) {
            val cube = (0 until 8).map { variable ->
                2 * variable + if ((assignment and (1 shl variable)) == 0) 1 else 0
            }
            capture.conjunction(2000 + 2 * assignment, cube, trueLiteral = -1)
            capture.implication(intArrayOf(2000 + 2 * assignment, 900), trueLiteral = -1)
        }

        val rows = capture.infer().filterIsInstance<Linear>()

        assertEquals(1, rows.size)
        assertEquals(3, rows.single().size)
        assertEquals("0", checkNotNull(rows.single().integralConstants).exactBound.toString())
    }

    @Test
    fun `a small capture allowance still completes a unit coefficient table`() {
        val capture = AffineRealTables(ExecutionControl.Never, entryLimit = 512)
        capture.declarations(listOf(0, 1))
        for (variable in 0 until 2) {
            for (value in 0..1) {
                val equality = 100 + 4 * variable + 2 * value
                capture.equality(equality,
                    variable, BIG_ONE, bigIntOf(value.toLong()))
                capture.implication(intArrayOf(2 * variable + 1 - value, equality), trueLiteral = -1)
            }
        }
        for (value in 0..2) {
            capture.equality(200 + 2 * value,
                2, BIG_ONE, bigIntOf(value.toLong()))
        }
        for (assignment in 0 until 4) {
            val cube = (0 until 2).map { variable ->
                2 * variable + if ((assignment and (1 shl variable)) == 0) 1 else 0
            }
            capture.conjunction(1000 + 2 * assignment, cube, trueLiteral = -1)
            capture.implication(intArrayOf(1000 + 2 * assignment, 200 + 2 * assignment.countOneBits()), -1)
        }

        val row = capture.infer().filterIsInstance<Linear>().single()
        val constants = checkNotNull(row.integralConstants)

        assertEquals(3, row.size)
        assertEquals(listOf("-1", "-1", "1"), (0 until row.size).map { constants.exactCoeff(it).toString() })
        assertEquals("0", constants.exactBound.toString())
    }

    @Test
    fun `channel endpoint differences remain exact beyond a signed word`() {
        val source = admitSmt(
            """
            (declare-const a Bool) (declare-const b Bool)
            (declare-const x Real) (declare-const y Real) (declare-const t Real)
            (assert (=> a (= x 9223372036854775807.0)))
            (assert (=> (not a) (= x (- 9223372036854775808.0))))
            (assert (=> b (= y 2.0))) (assert (=> (not b) (= y 0.0)))
            (assert (=> (and (not a) (not b)) (= t 0.0)))
            (assert (=> (and a (not b)) (= t 1.0)))
            (assert (=> (and (not a) b) (= t 1.0)))
            (assert (=> (and a b) (= t 2.0)))
            """.trimIndent(),
        )

        val row = (source.model.withAffineRealLinks(ExecutionControl.Never) ?: source.model)
            .factors.filterIsInstance<Linear>()
            .single { it.activator == LinearRow.ALWAYS && it.size == 3 }
        val constants = checkNotNull(row.integralConstants)

        assertEquals(listOf("-2", "-18446744073709551615", "36893488147419103230"),
            (0 until row.size).map { constants.exactCoeff(it).toString() })
        assertEquals("18446744073709551616", constants.exactBound.toString())
    }
}
