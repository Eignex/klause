package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.withExactLp
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.open.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibLinearTest {

    private companion object {
        const val VARS = 3
        const val SIZE = 3
        val ORDER_OPS = listOf("<", "<=", ">", ">=")
    }

    private fun SmtLibProblem.bounded(): Problem = model.bake()

    private fun boundedInts(k: Int, size: Int, tail: String): String {
        val decls = (0 until k).joinToString("\n") {
            "(declare-const x$it Int) (assert (>= x$it 0)) (assert (<= x$it ${size - 1}))"
        }
        return "$decls\n$tail\n(check-sat)"
    }

    private fun names(k: Int): String = (0 until k).joinToString(" ") { "x$it" }

    private fun accepted(text: String): Set<List<Long>> {
        val parsed = admitSmt(text).model.bake()
        val out = HashSet<List<Long>>()
        for (code in 0 until SIZE * SIZE * SIZE) {
            val tuple = List(VARS) { ((code / pow(SIZE, it)) % SIZE).toLong() }
            val domains = Array(parsed.numIntVars) { v ->
                if (v < VARS) IntDomain(tuple[v], tuple[v]) else parsed.rootIntDomain(v)
            }
            val r = BacktrackSolver(parsed.withIntDomains(domains).bake()).solve(BacktrackParams(randomSeed = 0L))
            if (r is SolveResult.Sat) out.add(tuple)
        }
        return out
    }

    private fun pow(base: Int, exp: Int): Int {
        var p = 1
        repeat(exp) { p *= base }
        return p
    }

    private fun holds(op: String, a: Long, b: Long): Boolean = when (op) {
        "<" -> a < b
        "<=" -> a <= b
        ">" -> a > b
        else -> a >= b
    }

    private fun pairwise(op: String, negated: Boolean = false): Set<List<Long>> {
        val out = HashSet<List<Long>>()
        for (code in 0 until SIZE * SIZE * SIZE) {
            val tuple = List(VARS) { ((code / pow(SIZE, it)) % SIZE).toLong() }
            val chain = (0 until VARS - 1).all { holds(op, tuple[it], tuple[it + 1]) }
            if (chain != negated) out.add(tuple)
        }
        return out
    }

    @Test
    fun `an asserted chain should accept exactly the consecutive pair expansion`() {
        for (op in ORDER_OPS) {
            val text = boundedInts(VARS, SIZE, "(assert ($op ${names(VARS)}))")
            assertEquals(pairwise(op), accepted(text), "chain '$op' differs from its pairwise expansion")
        }
    }

    @Test
    fun `a negated chain should accept exactly the complement of the consecutive pair expansion`() {
        for (op in ORDER_OPS) {
            val text = boundedInts(VARS, SIZE, "(assert (not ($op ${names(VARS)})))")
            assertEquals(
                pairwise(op, negated = true),
                accepted(text),
                "negated chain '$op' is not the complement of its pairwise expansion",
            )
        }
    }

    @Test
    fun `a mixed real chain should solve strictly inside its interval`() {
        assertRealChainInterval("(assert (< (to_real n) x 2.5))")
    }

    private fun assertRealChainInterval(assertion: String) {
        val text = """
            (declare-const x Real) (declare-const n Int)
            (assert (>= n 1)) (assert (<= n 3))
            $assertion
            (check-sat)
        """.trimIndent()
        val r = BacktrackSolver.withExactLp(admitSmt(text).bounded().bake()).solve(BacktrackParams(randomSeed = 0L))
        assertTrue(r is SolveResult.Sat, "expected SAT, got $r")
        val n = r.assignment.ints[0]
        val x = r.assignment.reals[0]
        assertTrue(x > n.toDouble() && x < 2.5, "x=$x outside (n=$n, 2.5)")
    }

    @Test
    fun `an open order chain should preserve strict ordering without closing bounds`() {
        val parsed = admitSmt(
            """
            (declare-const x Int)
            (declare-const y Int)
            (declare-const z Int)
            (assert (< x y z))
            (check-sat)
            """.trimIndent(),
        )

        assertTrue(parsed.model.intBounds.isOpenUpper(parsed.intVarNames.getValue("x")))
        val witness = parsed.satisfyingAssignment()
        val x = witness.intValue(parsed.intVarNames.getValue("x")).toLong()
        val y = witness.intValue(parsed.intVarNames.getValue("y")).toLong()
        val z = witness.intValue(parsed.intVarNames.getValue("z")).toLong()
        assertTrue(x < y && y < z)

        val contradictory = admitSmt(
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (< x y z)) (assert (>= x z))",
        )
        assertIs<OpenTheoryResult.Unsat>(contradictory.solveSource())
    }
}
