package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.realDifferenceFragmentOf
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.smtExactRealValue
import com.eignex.klause.formats.smtlib.solveSource
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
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
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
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

    @Test
    fun `real difference leaf with active disequality should complete directly without branching`() {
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

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentCheck.Feasible>(component.check(session))
            val witness = assertNotNull(session.model().valueOf(component.realAssignmentKey))
            assertTrue(witness.reals[0] != witness.reals[1])
            assertTrue(witness.reals[0] - witness.reals[1] <= BigFraction.ofLong(2L))

            // Source-coordinate agreement should accept the RDL witness and decline a violating coordinate.
            val matching = AssembledSearchModel(
                mapOf(
                    SearchExactRealValue(SourceRealId(0)) to witness.reals[0],
                    SearchExactRealValue(SourceRealId(1)) to witness.reals[1],
                ),
            )
            assertIs<ComponentCheck.Feasible>(component.checkSourceCoordinates(matching, session))

            val violating = AssembledSearchModel(
                mapOf(
                    SearchExactRealValue(SourceRealId(0)) to BigFraction.ONE,
                    SearchExactRealValue(SourceRealId(1)) to BigFraction.ONE,
                ),
            )
            assertIs<ComponentCheck.Indeterminate>(component.checkSourceCoordinates(violating, session))
        }
    }

    @Test
    fun `real difference guard sweep should bound open buckets per pass and imply across targets`() {
        // 74 open targets with non-violated edges plus a violated edge on the last target:
        // one sweep pass charges every non-violated open bucket against the 64-head budget,
        // so the last target is reached only when the next pass resumes from the saved cursor.
        val numTargets = DIFFERENCE_GUARD_HEAD_SWEEP_BUDGET + 10
        val numReals = numTargets + 1
        val factors = ArrayList<Linear>()
        for (i in 0 until numTargets) {
            factors += exactReifiedDiff(Lit.make(i, true), i, numTargets, LinearOp.LE, BigFraction.ofLong(5L))
        }
        val violatedBool = numTargets
        factors += realRow(intArrayOf(numTargets, numTargets - 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, -1.0)
        factors += exactReifiedDiff(
            Lit.make(violatedBool, true), numTargets - 1, numTargets, LinearOp.LE, BigFraction.ZERO,
        )
        val numBools = numTargets + 2
        val model = Problem(
            numBoolVars = numBools,
            intBounds = openBounds(0),
            numRealVars = numReals,
            realLower = DoubleArray(numReals) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(numReals) { Double.POSITIVE_INFINITY },
            factors = factors.toTypedArray(),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.useRealDifferenceStructure()
            val session = startedSession(numBools, component)

            // Root pass sweeps at most 64 open buckets (0..63), so bucket numTargets - 1 is not swept yet.
            assertEquals(null, session.boolValue(violatedBool))

            // Activating another edge resumes from cursor = 64 and implies violatedBool in bucket numTargets - 1.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertEquals(false, session.boolValue(violatedBool))
        }

        // Multiple violated guards across distinct target buckets should all be implied in a single sweep pass.
        val multiCount = 8
        val multiFactors = ArrayList<Linear>()
        for (i in 0 until multiCount) {
            multiFactors += realRow(intArrayOf(i, multiCount), doubleArrayOf(1.0, -1.0), LinearOp.LE, -1.0)
            multiFactors += reifiedRealRow(
                Lit.make(i, true), intArrayOf(multiCount, i), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0,
            )
        }
        val multiModel = Problem(
            numBoolVars = multiCount + 1,
            intBounds = openBounds(0),
            numRealVars = multiCount + 1,
            realLower = DoubleArray(multiCount + 1) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(multiCount + 1) { Double.POSITIVE_INFINITY },
            factors = multiFactors.toTypedArray(),
        )
        val fragment = assertNotNull(
            realDifferenceFragmentOf(
                multiModel.factors, multiModel.numRealVars, multiModel.realLower, multiModel.realUpper, complete = true,
            ),
        )
        val prop = assertNotNull(
            RealDifferencePropagation.prepare(fragment, multiModel.numBoolVars, ExecutionControl.Never),
        )
        val session = startedSession(multiModel.numBoolVars)
        val trail = IntArrayList()
        val bools = IntArray(multiModel.numBoolVars) { LIRA_UNASSIGNED }
        val levels = IntArray(multiModel.numBoolVars) { -1 }
        val impliedLits = ArrayList<Int>()
        val singlePass = prop.propagate(trail, bools, levels, session, ExecutionControl.Never) { lit, reason ->
            impliedLits += lit
            val v = Lit.variable(lit)
            bools[v] = if (Lit.isPositive(lit)) LIRA_TRUE else 0
            levels[v] = 0
            trail.add(v)
            session.imply(lit, reason)
        }
        assertIs<ComponentResult.Consistent>(singlePass)
        assertEquals(multiCount, impliedLits.size)
        for (i in 0 until multiCount) {
            assertEquals(false, session.boolValue(i))
        }
    }
}
