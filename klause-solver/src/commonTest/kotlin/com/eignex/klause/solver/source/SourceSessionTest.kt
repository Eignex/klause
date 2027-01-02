package com.eignex.klause.solver.source

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.SourceAttachment
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class SourceSessionTest {
    @Test
    fun `mps source session pushes and pops assumptions across optimization queries`() {
        val mps = Mps.parse(
            """
            NAME TEST
            ROWS
             N OBJ
             L CAP
            COLUMNS
             MARKER 'MARKER' 'INTORG'
             x OBJ 1
             x CAP 1
             y OBJ 3
             y CAP 1
             MARKER 'MARKER' 'INTEND'
            RHS
             RHS CAP 1
            BOUNDS
             UP BND x 1
             UP BND y 1
            ENDATA
            """.trimIndent(),
        )
        val xCol = mps.variables.indexOfFirst { it.name == "x" }
        val yCol = mps.variables.indexOfFirst { it.name == "y" }
        val setup = SourceSetupRequest(
            SourceAttachment(mps, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
            maximize = mps.sense == ObjectiveSense.MAXIMIZE,
        )

        SourceSetup.openSession(setup).use { session ->
            val baseOpt = assertIs<SourceAnswer.Optimal>(session.solve().answer)
            assertEquals(SourceValue.Rational(BigFraction.ZERO), baseOpt.value)

            session.push(Assumptions(bools = mapOf(yCol to true)))
            assertEquals(1, session.depth)
            val forcedY = assertIs<SourceAnswer.Optimal>(session.solve().answer)
            assertEquals(SourceValue.Rational(BigFraction.of(3L, 1L)), forcedY.value)

            val both = session.solve(Assumptions(bools = mapOf(xCol to true)))
            assertEquals(SourceAnswer.Infeasible, both.answer)

            session.pop()
            assertEquals(0, session.depth)
            val restored = assertIs<SourceAnswer.Optimal>(session.solve().answer)
            assertEquals(SourceValue.Rational(BigFraction.ZERO), restored.value)
        }
    }

    @Test
    fun `flatzinc source session enforces pushed pins bounds holes and pop restoration`() {
        val fzn = parseFlatZinc(
            """
            var 1..5: x :: output_var;
            var 1..5: y :: output_var;
            constraint int_plus(x, y, 6);
            solve minimize x;
            """.trimIndent(),
        )
        val xId = fzn.intVarsByName.getValue("x")
        val yId = fzn.intVarsByName.getValue("y")
        val setup = SourceSetupRequest(
            fzn.sourceAttachment(),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
            objective = fzn.linearObjective(),
            maximize = fzn.solve is SolveDirective.Maximize,
        )

        SourceSetup.openSession(setup).use { session ->
            val baseOpt = assertIs<SourceAnswer.Optimal>(session.solve().answer)
            assertEquals(SourceValue.Rational(BigFraction.ONE), baseOpt.value)

            session.push(Assumptions.None.withTightenedMin(xId, 3L).withIntHole(xId, 3L))
            val narrowed = assertIs<SourceAnswer.Optimal>(session.solve().answer)
            assertEquals(SourceValue.Rational(BigFraction.of(4L, 1L)), narrowed.value)

            val conflict = session.solve(Assumptions(ints = mapOf(yId to 5L)))
            assertEquals(SourceAnswer.Infeasible, conflict.answer)

            session.pop()
            val restored = assertIs<SourceAnswer.Optimal>(session.solve().answer)
            assertEquals(SourceValue.Rational(BigFraction.ONE), restored.value)
        }
    }

    @Test
    fun `smtlib source session handles both arithmetic and theory native session routes`() {
        val lia = SmtLib.parse(
            """
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (<= 1 x 5))
            (check-sat)
            """.trimIndent(),
        )
        val liaSetup = SourceSetupRequest(
            SourceAttachment(lia, ProblemSettings()),
            ExecutionOperation.SATISFY,
            FiniteEngine.MIXED,
        )
        SourceSetup.openSession(liaSetup).use { session ->
            assertIs<SourceAnswer.Satisfied>(session.solve().answer)
            session.push(Assumptions(ints = mapOf(0 to 3L)))
            assertIs<SourceAnswer.Satisfied>(session.solve().answer)
            assertEquals(SourceAnswer.Infeasible, session.solve(Assumptions(ints = mapOf(0 to 9L))).answer)
            session.pop()
            assertIs<SourceAnswer.Satisfied>(session.solve().answer)
        }

        val uflia = SmtLib.parse(
            """
            (set-logic QF_UFLIA)
            (declare-fun f (Int) Int)
            (declare-const x Int)
            (declare-const y Int)
            (assert (= (f x) 1))
            (assert (= (f y) 2))
            (check-sat)
            """.trimIndent(),
        )
        val ufliaSetup = SourceSetupRequest(
            SourceAttachment(uflia, ProblemSettings()),
            ExecutionOperation.SATISFY,
            FiniteEngine.MIXED,
        )
        SourceSetup.openSession(ufliaSetup).use { session ->
            assertIs<SourceAnswer.Satisfied>(session.solve().answer)
            session.push(Assumptions(ints = mapOf(0 to 4L)))
            assertIs<SourceAnswer.Satisfied>(session.solve().answer)
            assertEquals(SourceAnswer.Infeasible, session.solve(Assumptions(ints = mapOf(1 to 4L))).answer)
            session.pop()
            assertIs<SourceAnswer.Satisfied>(session.solve().answer)
        }
    }

    @Test
    fun `source session rejects empty pop and operations after close`() {
        val fzn = parseFlatZinc("var 1..2: x; solve satisfy;")
        val setup = SourceSetupRequest(
            fzn.sourceAttachment(),
            ExecutionOperation.SATISFY,
            FiniteEngine.MIXED,
        )
        val session = SourceSetup.openSession(setup)
        assertFailsWith<IllegalArgumentException> { session.pop() }
        session.close()
        session.close()
        assertFailsWith<IllegalStateException> { session.push(Assumptions.None) }
        assertFailsWith<IllegalStateException> { session.solve() }
    }

    @Test
    fun `compacted dimacs source session maps source coordinates and preserves free variable pins`() {
        val dimacs = Dimacs.parse("p cnf 3 1\n3 0\n")
        val setup = SourceSetupRequest(
            SourceAttachment(dimacs, ProblemSettings()),
            ExecutionOperation.SATISFY,
            FiniteEngine.MIXED,
        )

        SourceSetup.openSession(setup).use { session ->
            session.push(Assumptions(bools = mapOf(0 to true, 1 to false)))
            val sat = assertIs<SourceAnswer.Satisfied>(session.solve().answer)
            assertEquals(true, sat.point.boolValue(0))
            assertEquals(false, sat.point.boolValue(1))
            assertEquals(true, sat.point.boolValue(2))

            assertEquals(SourceAnswer.Infeasible, session.solve(Assumptions(bools = mapOf(2 to false))).answer)

            session.pop()
            assertIs<SourceAnswer.Satisfied>(session.solve().answer)
        }
    }

    @Test
    fun `numerical mps source session respects feasibility tolerance on near-integer bounds`() {
        val mps = Mps.parse(
            """
            NAME TOL
            ROWS
             N OBJ
            COLUMNS
             MARKER 'MARKER' 'INTORG'
             x OBJ -1
             MARKER 'MARKER' 'INTEND'
            BOUNDS
             LO BND x 0
             UP BND x 0.99999999
            ENDATA
            """.trimIndent(),
        )
        val xCol = mps.variables.indexOfFirst { it.name == "x" }
        val setup = SourceSetupRequest(
            SourceAttachment(mps, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
            maximize = mps.sense == ObjectiveSense.MAXIMIZE,
        )

        SourceSetup.openSession(setup).use { session ->
            val pinnedOne = assertIs<SourceAnswer.Optimal>(
                session.solve(Assumptions(bools = mapOf(xCol to true))).answer,
            )
            assertEquals(SourceValue.Rational(BigFraction.of(-1L, 1L)), pinnedOne.value)
            assertEquals(SourceAnswer.Infeasible, session.solve(Assumptions(ints = mapOf(xCol to 2L))).answer)
            assertEquals(
                SourceAnswer.Infeasible,
                session.solve(Assumptions(bools = mapOf(xCol to false), ints = mapOf(xCol to 1L))).answer,
            )
        }
    }

    @Test
    fun `numerical mps source session enforces integer assumption pins exactly even under unit tolerance`() {
        val mps = Mps.parse(
            """
            NAME UNIT_TOL
            ROWS
             N OBJ
            COLUMNS
             MARKER 'MARKER' 'INTORG'
             x OBJ 1
             MARKER 'MARKER' 'INTEND'
            BOUNDS
             LO BND x 0
             UP BND x 10
            ENDATA
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE)),
        )
        val xCol = mps.variables.indexOfFirst { it.name == "x" }
        val setup = SourceSetupRequest(
            SourceAttachment(mps, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
            maximize = mps.sense == ObjectiveSense.MAXIMIZE,
        )

        SourceSetup.openSession(setup).use { session ->
            val pinnedFive = assertIs<SourceAnswer.Optimal>(
                session.solve(Assumptions(ints = mapOf(xCol to 5L))).answer,
            )
            assertEquals(SourceValue.Rational(BigFraction.of(5L, 1L)), pinnedFive.value)
        }
    }
}
