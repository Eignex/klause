package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.linear.candidateHints
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSolveParams
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SmtLibSelectionTest {
    @Test
    fun `affine integer conditionals should retain native selection`() {
        val parsed = admitAssertions("(and (<= 0 x 2) (<= 0 y 2) (> (ite b (+ x 1) y) 1))", bools = "b", ints = "x y")

        val sample = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.model.bake())
                .solve(BacktrackParams(randomSeed = 0)),
        ).assignment

        assertEquals(1, parsed.model.factors.filterIsInstance<Element>().size)
        val selected = if (sample.boolValue(parsed.boolVarNames.getValue("b"))) {
            sample.intValue(parsed.intVarNames.getValue("x")) + 1
        } else {
            sample.intValue(parsed.intVarNames.getValue("y"))
        }
        assertTrue(selected > 1)
    }

    @Test
    fun `short sparse decision lists should retain a complete default branch`() {
        val parsed = admitAssertions(
            "(and (<= 0 i 1000) (<= 1 x 2) (= x (ite (= i 3) 1 (ite (= i 999) 2 0))))", ints = "i x",
        )

        val sample = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.model.bake())
                .solve(BacktrackParams(randomSeed = 0)),
        ).assignment

        assertEquals(1, parsed.model.factors.filterIsInstance<Element>().size)
        val index = sample.intValue(parsed.intVarNames.getValue("i"))
        val expected = if (index == 3L) {
            1L
        } else if (index == 999L) {
            2L
        } else {
            0L
        }
        assertEquals(expected, sample.intValue(parsed.intVarNames.getValue("x")))
    }

    @Test
    fun `shared conditions should not select inconsistent arithmetic branches`() {
        val parsed = admitAssertions("(= (+ (ite b 0 1) (ite b 1 0)) 0)", bools = "b")

        val result = BacktrackSolver(parsed.model.bake()).solve(BacktrackParams(randomSeed = 0))

        assertEquals(2, parsed.model.factors.filterIsInstance<Element>().size)
        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `signed conditional guards should receive point preferences without assigning source Booleans`() {
        for (positive in listOf(false, true)) {
            val parsed = admitAssertions(
                "(and (<= (- 4) x 4) (<= (- 4) y 4))",
                "(= x y)",
                "(= (+ x y) (ite ${if (positive) "b" else "(not b)"} (+ x 1) (- y 1)))",
                bools = "b", ints = "x y",
            )
            val variable = parsed.boolVarNames.getValue("b")
            parsed.model.componentPlan().search(parsed.model, emptyMap()).use { planned ->
                assertNull(planned.candidateHints.preferredBool(variable))
                assertIs<ComponentResult.Consistent>(planned.session.initialize())

                val preferred = assertNotNull(planned.candidateHints.preferredBool(variable))

                assertNull(planned.session.boolValue(variable))
                assertIs<ComponentResult.Consistent>(
                    planned.session.push(SearchDecision.Bool(Lit.make(variable, preferred))),
                )
                val result = assertIs<SearchResult.Satisfied>(
                    planned.session.solve(
                        parsed.model.numBoolVars,
                        SearchSolveParams(maxDecisions = 16),
                        candidateHints = planned.candidateHints,
                    ),
                )
                assertEquals(preferred, result.model.valueOf(SearchBoolValue(variable)))
                val x = assertNotNull(
                    result.model.valueOf(
                        SearchExactIntValue(SourceIntId(parsed.intVarNames.getValue("x"))),
                    ),
                )
                assertEquals(if (preferred == positive) "1" else "-1", x.toString())
            }
        }
    }

    @Test
    fun `unused choices should preserve a derived guard shared by live conditional indexes`() {
        for (branch in listOf(false, true)) {
            val source = """
                (declare-const b Bool) (declare-const c Bool)
                (declare-const x Int) (declare-const y Int)
                (declare-const z Int) (declare-const w Int)
                (assert (and (<= (- 4) x 4) (<= (- 4) y 4) (<= (- 4) z 4) (<= (- 4) w 4)))
                (assert (let ((g (and b c))) (and
                    (= x y) (= z w)
                    (= (+ x y) (ite g (+ x 1) (- y 1)))
                    (= (+ z w) (ite (not g) (+ z 2) (- w 2)))
                    ${if (branch) "g" else "(not g)"}
            """.trimIndent()
            val live = admitSmt("$source\n)))")
            val parsed = admitSmt("$source\n(= (ite g 7 8) ${if (branch) 7 else 8})\n)))")

            val result = BacktrackSolver.source(parsed.model)
                .solve(BacktrackParams(randomSeed = 0, maxDecisions = 100))

            assertEquals(live.model.numIntVars, parsed.model.numIntVars)
            assertEquals(live.boolVarNames.keys, parsed.boolVarNames.keys)
            assertEquals(2, parsed.model.factors.filterIsInstance<Element>().map { it.idx }.distinct().size)
            val sample = assertIs<OpenTheoryResult.Sat>(result).assignment
            assertEquals(if (branch) "1" else "-1", sample.intValue(parsed.intVarNames.getValue("x")))
            assertEquals(if (branch) "-2" else "2", sample.intValue(parsed.intVarNames.getValue("z")))
        }
    }

    @Test
    fun `open conditional values should preserve selected signed branches`() {
        for (positive in listOf(false, true)) {
            for (branch in listOf(false, true)) {
                val parsed = admitAssertions(
                    "(= x y)",
                    "(= (+ x y) (ite ${if (positive) "b" else "(not b)"} (+ x 1) (- y 1)))",
                    if (branch) "b" else "(not b)",
                    bools = "b", ints = "x y",
                )

                val result = BacktrackSolver.source(parsed.model)
                    .solve(BacktrackParams(randomSeed = 0, maxDecisions = 100))

                assertTrue(parsed.model.factors.none { it is Element })
                val sample = assertIs<OpenTheoryResult.Sat>(result, result.toString()).assignment
                assertEquals(branch, sample.boolValue(parsed.boolVarNames.getValue("b")))
                assertEquals(
                    if (branch == positive) "1" else "-1",
                    sample.intValue(parsed.intVarNames.getValue("x")),
                )
                assertEquals(
                    sample.intValue(parsed.intVarNames.getValue("x")),
                    sample.intValue(parsed.intVarNames.getValue("y")),
                )
            }
        }
    }

    @Test
    fun `negative real conditional guards should retain their source branch`() {
        for (branch in listOf(false, true)) {
            val parsed = admitAssertions(
                if (branch) "b" else "(not b)",
                "(= x (/ 2 3))",
                "(= y (ite (not b) (+ x (/ 1 3)) (- x (/ 1 3))))",
                bools = "b", reals = "x y",
            )

            val result = BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100))

            assertEquals(
                if (branch) "1/3" else "1",
                assertIs<OpenTheoryResult.Sat>(result, result.toString()).assignment
                    .realValue(parsed.realVarNames.getValue("y")),
            )
        }
    }

    @Test
    fun `Boolean conditional normalization should remove unused private choices`() {
        val parsed = admitSmt("(declare-const b Bool) (assert (= (ite b 1 2) 1))")

        assertEquals(0, parsed.model.numIntVars)
        assertTrue(parsed.model.factors.none { it is Element })
    }

    @Test
    fun `wide constants should remain exact beside an open conditional branch`() {
        val magnitude = "18446744073709551623"
        val parsed = admitAssertions("b", "(= y (ite b $magnitude x))", bools = "b", ints = "x y")

        val result = BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100))

        assertEquals(
            magnitude,
            assertIs<OpenTheoryResult.Sat>(result, result.toString()).assignment
                .intValue(parsed.intVarNames.getValue("y")),
        )
    }

    @Test
    fun `wide conditional digits should share one source condition`() {
        val magnitude = "18446744073709551623"
        for (branch in listOf(true, false)) {
            val parsed = admitAssertions(
                if (branch) "b" else "(not b)",
                "(= y (ite b $magnitude (- $magnitude)))",
                "(${if (branch) ">=" else "<="} y ${if (branch) magnitude else "(- $magnitude)"})",
                bools = "b", ints = "y",
            )

            val result = BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100))

            val selections = parsed.model.factors.filterIsInstance<Element>()
            assertTrue(selections.isNotEmpty())
            assertEquals(1, selections.map { it.idx }.distinct().size)
            assertEquals(
                if (branch) magnitude else "-$magnitude",
                assertIs<OpenTheoryResult.Sat>(result, result.toString()).assignment
                    .intValue(parsed.intVarNames.getValue("y")),
            )
        }
    }

    @Test
    fun `real conditionals should retain exact rational affine branches`() {
        for (branch in listOf(true, false)) {
            val parsed = admitAssertions(
                if (branch) "b" else "(not b)",
                "(= x (/ 2 3))",
                "(= y (ite b (+ x (/ 1 3)) (- x (/ 1 3))))",
                bools = "b", reals = "x y",
            )

            val result = BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100))

            assertEquals(
                if (branch) "1" else "1/3",
                assertIs<OpenTheoryResult.Sat>(result, result.toString()).assignment
                    .realValue(parsed.realVarNames.getValue("y")),
            )
            assertEquals(0, parsed.model.numIntVars)
            assertEquals(ProblemPipeline.EXACT_LRA, parsed.model.componentPlan().theoryPipeline)
            assertTrue(parsed.model.factors.none { it is Element })
        }
    }

    @Test
    fun `shared real conditional guards should not choose incompatible branches`() {
        val parsed = admitAssertions(
            "(= x (ite b 0.0 1.0))", "(= y (ite b 1.0 0.0))", "(= (+ x y) 0.0)", bools = "b", reals = "x y",
        )

        val result = BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100))

        assertEquals(0, parsed.model.numIntVars)
        assertEquals(ProblemPipeline.EXACT_LRA, parsed.model.componentPlan().theoryPipeline)
        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `real conditionals with strict inequalities should stay in exact LRA`() {
        val parsed = admitSmt(
            """
            (set-logic QF_LRA)
            (declare-const b Bool) (declare-const x Real) (declare-const y Real)
            (assert (< x 1.0))
            (assert (= y (ite b x (+ x 1.0))))
            (assert (>= y 2.0))
            """.trimIndent(),
        )

        assertEquals(0, parsed.model.numIntVars)
        assertEquals(ProblemPipeline.EXACT_LRA, parsed.model.componentPlan().theoryPipeline)
        assertIs<OpenTheoryResult.Unsat>(
            BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100)),
        )
    }

    @Test
    fun `qflra integer numerals in let bound ite should stay in exact LRA`() {
        val parsed = admitSmt(
            """
            (set-logic QF_LRA)
            (declare-const c Bool)
            (declare-const x Real)
            (assert (let ((v (ite c 0 1))) (and (= x (+ v 2)) (>= x 3))))
            """.trimIndent(),
        )

        assertEquals(0, parsed.model.numIntVars)
        assertEquals(ProblemPipeline.EXACT_LRA, parsed.model.componentPlan().theoryPipeline)
        val result = assertIs<OpenTheoryResult.Sat>(
            BacktrackSolver.source(parsed.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100)),
        )
        assertEquals(false, result.assignment.boolValue(parsed.boolVarNames.getValue("c")))
        assertEquals("3", result.assignment.realValue(parsed.realVarNames.getValue("x")))
    }

    @Test
    fun `qflra real abs should stay in exact LRA and solve accurately`() {
        val text = """
            (set-logic QF_LRA)
            (declare-const x Real)
            (assert (< x 0))
            (assert (= (abs x) (/ 5 2)))
        """.trimIndent()
        val builder = Compiler.Builder(-1000L, 1000L)
        for (command in SExprReader(text).readAll()) builder.command(command)
        val sat = builder.build()

        assertEquals(0, sat.model.numIntVars)
        assertEquals(ProblemPipeline.EXACT_LRA, sat.model.componentPlan().theoryPipeline)
        val satResult = assertIs<OpenTheoryResult.Sat>(
            BacktrackSolver.source(sat.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100)),
        )
        assertEquals("-5/2", satResult.assignment.realValue(sat.realVarNames.getValue("x")))

        val unsat = admitSmt(
            """
            (set-logic QF_LRA)
            (declare-const x Real)
            (assert (< (abs x) 0))
            """.trimIndent(),
        )
        assertEquals(0, unsat.model.numIntVars)
        assertIs<OpenTheoryResult.Unsat>(
            BacktrackSolver.source(unsat.model).solve(BacktrackParams(randomSeed = 0, maxDecisions = 100)),
        )
    }
}
