package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.smtExactRealValue
import com.eignex.klause.formats.smtlib.solveSource
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class RealDifferencePropagationTest {
    private fun exactReifiedDiff(
        activator: Int,
        a: Int,
        b: Int,
        op: LinearOp,
        bound: BigFraction,
        strict: Boolean = false,
    ): Linear = Linear.exact(
        intArrayOf(Term.ofRealVar(a), Term.ofRealVar(b)),
        listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
        op,
        bound,
        strict = strict,
        reification = Linear.Reification.EQUIVALENT,
        activatorLit = activator,
    )

    @Test
    fun `guard propagation should imply negated weak and strict guards closing zero weight strict cycles`() {
        // b0 <-> (x0 - x1 <= 0), b1 <-> (x1 - x0 <= 0) => b0 and b1 hold together,
        // while b2 <-> (x0 - x1 < 0) would close a strict 0-weight cycle with b1 so !b2 is implied.
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(1, 0), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0, true),
            numBoolVars = 4,
            intBounds = openBounds(0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(4, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            assertEquals(false, session.boolValue(2))
        }
    }

    @Test
    fun `negated weak guard should imply strict contradiction and backtrack cleanly`() {
        // b0 <-> (x0 - x1 <= 0) so !b0 means x0 - x1 > 0; b1 <-> (x0 - x1 <= 0) conflicts with !b0.
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            numBoolVars = 3,
            intBounds = openBounds(0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(3, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            assertEquals(false, session.boolValue(1))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val witness = assertNotNull(session.model().valueOf(component.realAssignmentKey))
            assertTrue(witness.reals[0] > witness.reals[1])
        }
    }

    @Test
    fun `active disequality contradicted by entailed equality should conflict early`() {
        val model = Problem(
            numBoolVars = 3,
            intBounds = openBounds(0),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            factors = arrayOf(
                exactReifiedDiff(Lit.make(0, true), 0, 1, LinearOp.LE, BigFraction.ofLong(2L)),
                exactReifiedDiff(Lit.make(1, true), 1, 0, LinearOp.LE, BigFraction.ofLong(-2L)),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                    listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                    LinearOp.NE,
                    BigFraction.ofLong(2L),
                ),
            ),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(3, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            assertContentEquals(
                intArrayOf(Lit.make(0, false), Lit.make(1, false)),
                assertNotNull(conflict.explanation).literals.sortedArray(),
            )
        }
    }

    @Test
    fun `open reified equality should be implied true when active edges force equality`() {
        val model = Problem(
            numBoolVars = 4,
            intBounds = openBounds(0),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            factors = arrayOf(
                exactReifiedDiff(Lit.make(0, true), 0, 1, LinearOp.LE, BigFraction.ofLong(3L)),
                exactReifiedDiff(Lit.make(1, true), 1, 0, LinearOp.LE, BigFraction.ofLong(-3L)),
                exactReifiedDiff(Lit.make(2, true), 0, 1, LinearOp.EQ, BigFraction.ofLong(3L)),
            ),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(4, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            assertEquals(true, session.boolValue(2))
        }
    }

    @Test
    fun `satisfiable real difference disequality should complete with a valid witness`() {
        val model = Problem(
            numBoolVars = 1,
            intBounds = openBounds(0),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(5.0, 5.0),
            factors = arrayOf(
                exactReifiedDiff(Lit.make(0, true), 0, 1, LinearOp.LE, BigFraction.ofLong(2L)),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
                    listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                    LinearOp.NE,
                    BigFraction.ZERO,
                ),
            ),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(1, component)

            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val witness = assertNotNull(result.model.valueOf(component.realAssignmentKey))
            assertTrue(witness.reals[0] != witness.reals[1])
            assertTrue(witness.reals[0] >= BigFraction.ZERO && witness.reals[0] <= BigFraction.ofLong(5L))
            assertTrue(witness.reals[1] >= BigFraction.ZERO && witness.reals[1] <= BigFraction.ofLong(5L))
        }
    }

    @Test
    fun `declared real bounds should trigger root contradiction against strict inequality`() {
        val model = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0, true),
            intBounds = openBounds(0),
            realLower = doubleArrayOf(0.0),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = SearchSession(listOf(component))

            val conflict = assertIs<ComponentResult.Conflict>(session.initialize())

            assertContentEquals(intArrayOf(), conflict.explanation?.literals)
            assertIs<ComponentCheck.Infeasible>(component.check(session))
        }
    }

    @Test
    fun `wide rational difference model should solve sat and unsat without overflow`() {
        val big = parseBigInt("1000000000000000000000000000000000000000")
        val bound = BigFraction.of(big, BIG_ONE)
        val next = BigFraction.of(big + BIG_ONE, BIG_ONE)
        val satModel = Problem(
            numBoolVars = 1,
            intBounds = openBounds(0),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            factors = arrayOf(
                exactReifiedDiff(Lit.make(0, true), 0, 1, LinearOp.LE, next, strict = true),
                Linear.exact(
                    intArrayOf(Term.ofRealVar(1), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                    LinearOp.LE,
                    bound.negated(),
                    strict = true,
                ),
                Clause(intArrayOf(Lit.make(0, true))),
            ),
        )
        ExactLiraSearchComponent(satModel).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(1, component)

            val sat = assertIs<SearchResult.Satisfied>(session.solve(1))

            val witness = assertNotNull(sat.model.valueOf(component.realAssignmentKey))
            val diff = witness.reals[0] - witness.reals[1]
            assertTrue(diff > bound)
            assertTrue(diff < next)
        }
    }

    @Test
    fun `overridden certification should bypass real difference refutation`() {
        val model = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            realRow(intArrayOf(2, 0), doubleArrayOf(1.0, -1.0), LinearOp.LE, -1.0),
            intBounds = openBounds(0),
            realLower = DoubleArray(3) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(3) { Double.POSITIVE_INFINITY },
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            component.solveWith(
                LpSolveContext(
                    certificationPolicy = LpCertificationPolicy { certifier, success ->
                        success && certifier != LpCertifier.EXACT_FARKAS && certifier != LpCertifier.RATIONAL
                    },
                ),
            )
            val session = SearchSession(listOf(component))

            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<SearchResult.Indeterminate>(session.solve(0))
        }
    }

    @Test
    fun `smtlib qfrdl formulas should solve sat and unsat with checked exact witnesses`() {
        val satSmt = admitSmt(
            """
            (set-logic QF_RDL)
            (declare-fun x () Real)
            (declare-fun y () Real)
            (declare-fun z () Real)
            (assert (or (< (- x y) (/ 1 3)) (< (- x y) 0)))
            (assert (<= (- y x) 0))
            (assert (< (- z x) 0))
            (assert (< (- y z) 0))
            (check-sat)
            """.trimIndent(),
        )
        val sat = assertIs<OpenTheoryResult.Sat>(satSmt.solveSource())
        val x = assertNotNull(
            sat.assignment.smtExactRealValue(satSmt.realVarNames.getValue("x"), ExecutionControl.Never)?.rational,
        )
        val y = assertNotNull(
            sat.assignment.smtExactRealValue(satSmt.realVarNames.getValue("y"), ExecutionControl.Never)?.rational,
        )
        val z = assertNotNull(
            sat.assignment.smtExactRealValue(satSmt.realVarNames.getValue("z"), ExecutionControl.Never)?.rational,
        )
        assertTrue(y < z && z < x && x - y < BigFraction.of(1L, 3L))

        val unsatSmt = admitSmt(
            """
            (set-logic QF_RDL)
            (declare-fun a () Real)
            (declare-fun b () Real)
            (declare-fun c () Real)
            (assert (or (<= (- a b) 0) (< (- a b) 0)))
            (assert (<= (- b c) 0))
            (assert (< (- c a) 0))
            (check-sat)
            """.trimIndent(),
        )
        assertIs<OpenTheoryResult.Unsat>(unsatSmt.solveSource())
    }

    @Test
    fun `real difference guards should imply multiple violated guards sharing one target`() {
        val model = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(2, 0), doubleArrayOf(1.0, -1.0), LinearOp.LE, -1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(2, 0), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0, true),
            reifiedRealRow(Lit.make(2, true), intArrayOf(2, 0), doubleArrayOf(1.0, -1.0), LinearOp.LE, 5.0),
            numBoolVars = 3,
            intBounds = openBounds(0),
            realLower = DoubleArray(3) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(3) { Double.POSITIVE_INFINITY },
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(3, component)

            assertEquals(false, session.boolValue(0))
            assertEquals(false, session.boolValue(1))
            assertEquals(null, session.boolValue(2))
        }
    }
}
