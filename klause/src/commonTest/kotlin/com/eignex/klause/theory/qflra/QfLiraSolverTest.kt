package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.model.PbOp
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExecutionControlAdapter
import com.eignex.klause.solver.search.SearchModelKey
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QfLiraSolverTest {
    @Test
    fun `nested source predicate retraction should preserve a strict ancestor`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(3.0))
        ExactLiraSearchComponent(source).use { component ->
            val session = startedSession(0, component)
            val first = session.realSplit(BigFraction.ONE, strict = true)
            val second = session.realSplit(BigFraction.ofLong(2L))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(first.positive)))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(second.negative)))

            session.popTo(1)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(second.positive)))

            assertIs<ComponentCheck.Feasible>(session.check())
            val witness = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(witness.reals.single() < BigFraction.ONE)
            session.popTo(1)
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(second.negative)))
        }
    }

    @Test
    fun `incremental nested siblings should preserve the surviving source scope`() {
        val source = Problem(3, intBounds = openBounds(), factors = arrayOf(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, -2),
            Linear.reified(Lit.make(2, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, -4),
        ))
        ExactLiraSearchComponent(source).use { component ->
            component.useIncrementalLinearPropagation()
            val session = sessionWithoutAtoms(component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            session.popTo(1)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, false))))

            val result = assertIs<SearchResult.Satisfied>(session.solve(source.numBoolVars))
            val witness = assertNotNull(result.model.valueOf(component.assignmentKey))
            assertTrue(witness.intValue(0) <= BIG_ZERO)
            assertTrue(witness.intValue(0) >= bigIntOf(-1))
            assertContentEquals(booleanArrayOf(true, false, false), witness.bools)
        }
    }

    @Test
    fun `wide Boolean source rows should retain both reification directions in exact arithmetic`() {
        val wide = parseBigInt("18446744073709551616")
        val factor = ReifiedPseudoBoolean(0, arrayOf(wide), intArrayOf(Lit.make(1, false)), PbOp.EQ, wide)
        val real = reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0)
        val problem = Problem(2, 0, emptyArray(), arrayOf(factor, real),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        for (indicator in listOf(false, true)) {
            val session = SearchSession(listOf(ExactLiraSearchComponent(problem)))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, indicator))))

            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, indicator))))
        }
    }

    @Test
    fun `a clause-only Boolean decision should not spend an arithmetic check`() {
        val model = intProblem(
            openBounds(2),
            Clause(intArrayOf(Lit.make(0, true))),
            Linear.reified(Lit.make(2, true), intArrayOf(2, 3), intArrayOf(0, 1), LinearOp.LE, 1),
            numBoolVars = 3,
        )
        var checks = 0
        val context = object : SearchContext by SearchSession(emptyList()) {
            override fun consumeCheck(): Boolean {
                checks++
                return true
            }
        }
        val component = ExactLiraSearchComponent(model)
        component.initialize(context)

        component.assert(SearchDecision.Bool(Lit.make(0, true)), context)
        component.propagate(context)

        assertEquals(0, checks)
    }

    @Test
    fun `decided reified row should conflict with unconditional rows and explain assigned literals`() {
        val component = ExactLiraSearchComponent(partialModel())
        val session = SearchSession(listOf(component))

        assertIs<ComponentResult.Consistent>(session.initialize())
        val conflict = assertIs<ComponentResult.Conflict>(
            session.push(SearchDecision.Bool(Lit.make(0, positive = true))),
        )

        assertContentEquals(intArrayOf(Lit.make(0, positive = false)), conflict.explanation?.literals)
        assertNull(session.model().valueOf(component.assignmentKey))
    }

    @Test
    fun `ordinary source contradiction should need no disjunction name capacity`() {
        val model = intProblem(
            openBounds(),
            ComparisonClause(intArrayOf(0, 0), arrayOf(LinearOp.NE, LinearOp.NE), longArrayOf(0, 1)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
        )
        ExactLiraSearchComponent(model).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0, maxAtoms = 0))

            session.initialize()

            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `unnamed source disjunction should withhold a relaxation witness`() {
        val model = intProblem(
            openBounds(),
            ComparisonClause(intArrayOf(0, 0), arrayOf(LinearOp.EQ, LinearOp.EQ), longArrayOf(1, 2)),
        )
        ExactLiraSearchComponent(model).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0, maxAtoms = 0))
            assertIs<ComponentResult.Consistent>(session.initialize())

            val result = session.solve(0)

            assertIs<SearchResult.Indeterminate>(result)
        }
    }

    @Test
    fun `a strict real disjunction should be decided through its atoms`() {
        for ((upper, sat) in listOf(0.5 to true, 1.0 to false)) {
            val below = strictRealBound(LinearOp.LE, 0.0)
            val above = strictRealBound(LinearOp.GE, upper)
            val clause = below.withLinearForm(LinearForm.Disjunction(below.linearRows + above.linearRows))
            val model = realProblem(
                clause,
                intBounds = openBounds(0),
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(1.0),
            )
            ExactLiraSearchComponent(model).use { component ->
                val session = startedSession(0, component)

                val result = session.solve(0)

                if (sat) assertIs<SearchResult.Satisfied>(result) else assertIs<SearchResult.Exhausted>(result)
            }
        }
    }

    @Test
    fun `feasible partial check should not contribute a witness`() {
        val model = intProblem(
            openBounds(),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 10),
            numBoolVars = 2,
        )
        val component = ExactLiraSearchComponent(model)
        val session = SearchSession(listOf(component))

        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(
            session.push(SearchDecision.Bool(Lit.make(0, positive = true))),
        )

        assertIs<ComponentCheck.Indeterminate>(session.check())
        assertNull(session.model().valueOf(component.assignmentKey))
    }

    @Test
    fun `strict affine ray should be refuted without exhausting the split budget`() {
        val model = realProblem(
            Linear.reified(Lit.make(0, true), intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.EQ, 1),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0, strict = true),
            numBoolVars = 3,
            intBounds = openBounds(2),
        )
        val session = SearchSession(listOf(ExactLiraSearchComponent(model)), maxChecks = 6)

        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, positive = true))))

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
        assertIs<SearchRunEvent.Exhausted>(
            session.openConditionedRun(3, SearchSolveParams(maxDecisions = 0)).next(),
        )
    }

    @Test
    fun `stopped exact source preparation should withhold the factory and retain its charge`() {
        var charged = 0L
        val stop = ExecutionControl(Cancellation { charged >= 20L }, WorkMeter { charged += it })

        assertNull(prepareExactLiraSource(partialModel(), stop))
        val stoppedCharge = charged
        assertTrue(stoppedCharge >= 20L)
        assertNull(prepareExactLiraSource(partialModel(), stop))
        assertEquals(stoppedCharge, charged)
    }

    @Test
    fun `prepared source should open fresh disjunction names after cancelled initialization`() {
        val source = comparisonClauseModel(xUpper = 8)
        var preparationExpired = false
        val prepared = assertNotNull(prepareExactLiraSource(source, ExecutionControl { preparationExpired }))
        preparationExpired = true
        prepared.open().use { interrupted ->
            val session = SearchSession(
                listOf(interrupted),
                cancellation = ExecutionControl { true },
                atoms = SearchAtomRegistry(0),
            )
            assertIs<ComponentResult.Indeterminate>(session.initialize())
        }

        prepared.open().use { fresh ->
            val session = startedSession(0, fresh)
            assertIs<SearchResult.Satisfied>(session.solve(0))
        }
    }

    @Test
    fun `prepared source should open an undecided sibling after a conflicting Boolean prefix`() {
        val source = partialModel()
        val prepared = assertNotNull(prepareExactLiraSource(source, ExecutionControl.Never))
        prepared.open().use { first ->
            val session = SearchSession(listOf(first))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        }

        prepared.open().use { sibling ->
            val session = SearchSession(listOf(sibling))

            assertIs<ComponentResult.Consistent>(session.initialize())
            assertNull(session.boolValue(0))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
        }
    }

    @Test
    fun `prepared openings should contribute only the current source model callback`() {
        val source = comparisonClauseModel(xUpper = 8)
        val prepared = assertNotNull(prepareExactLiraSource(source, ExecutionControl.Never))
        val keys = List(2) { SearchModelKey(ExactLiraAssignment::class) }
        for (index in keys.indices) {
            prepared.open { value, model -> model.contribute(keys[index], value) }.use { component ->
                val session = startedSession(0, component)
                val model = assertIs<SearchResult.Satisfied>(session.solve(0)).model
                val witness = assertNotNull(model.valueOf(keys[index]))
                assertEquals(BIG_ONE, witness.intValue(0) + witness.intValue(1))
                assertTrue(witness.intValue(0) <= bigIntOf(8))
                assertNull(model.valueOf(keys[1 - index]))
            }
        }
    }

    @Test
    fun `sibling source scopes should discard derived disequality directions`() {
        val model = intProblem(
            openBounds(),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, 0),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, 1),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, -1),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
            numBoolVars = 1,
        )
        ExactLiraSearchComponent(model).use { component ->
            val session = startedSession(1, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<SearchResult.Satisfied>(session.solve(1))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))

            val result = session.solve(1)

            val witness = assertNotNull(
                assertIs<SearchResult.Satisfied>(result).model
                    .valueOf(component.assignmentKey),
            )
            assertEquals(bigIntOf(-1), witness.intValue(0))
        }
    }

    @Test
    fun `a retracted strict Boolean row should admit its closed sibling`() {
        val source = realProblem(
            reifiedRealRow(
                Lit.make(0, true), intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.LE, 0.0, strict = true,
            ),
            numBoolVars = 1,
            intBounds = openBounds(0),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(0.0, 0.0),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = sessionWithoutAtoms(component)
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.propagate())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))

            val result = assertIs<SearchResult.Satisfied>(session.solve(1))
            val witness = assertNotNull(result.model.valueOf(component.assignmentKey))
            assertEquals(listOf(BigFraction.ZERO, BigFraction.ZERO), witness.reals)
            assertEquals(false, witness.bools[0])
        }
    }

    @Test
    fun `a private operation stop should withhold a Boolean leaf until a live operation`() {
        val source = Problem(2, intBounds = openBounds(), factors = arrayOf(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
        ))
        for (incremental in listOf(false, true)) {
            var privateStopped = false
            val component = ExactLiraSearchComponent(source)
            if (incremental) component.useIncrementalLinearPropagation()
            val controls = SearchExecutionControlAdapter(allowance = { it or ExecutionControl { privateStopped } })
            component.use { owned ->
                val session = SearchSession(listOf(owned), executionControls = controls)
                assertIs<ComponentResult.Consistent>(session.initialize())
                assertNull(session.boolValue(0))
                privateStopped = true

                assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(Lit.make(0, false))))
                assertNull(session.model().valueOf(owned.assignmentKey))
                session.popTo(0)
                privateStopped = false
                assertIs<ComponentResult.Consistent>(session.propagate())

                assertIs<SearchResult.Satisfied>(session.solve(2))
            }
        }
    }

    @Test
    fun `a containing stop should prevent Boolean leaf publication`() {
        var stopped = false
        ExactLiraSearchComponent(partialModel()).use { component ->
            val session = SearchSession(listOf(component), cancellation = ExecutionControl { stopped })
            assertIs<ComponentResult.Consistent>(session.initialize())
            stopped = true

            assertIs<ComponentResult.Indeterminate>(session.push(SearchDecision.Bool(Lit.make(0, false))))

            assertNull(session.model().valueOf(component.assignmentKey))
        }
    }

    private fun comparisonClauseModel(xUpper: Long) = intProblem(
        openBounds(2),
        ComparisonClause(intArrayOf(0, 1), arrayOf(LinearOp.GE, LinearOp.LE), longArrayOf(5, -3)),
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1),
        Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, xUpper),
    )

    private fun strictRealBound(op: LinearOp, bound: Double) =
        realRow(intArrayOf(0), doubleArrayOf(1.0), op, bound, strict = true)

    @Test
    fun `stamped point recheck should reject a retained point after backtracking to a conflicting sibling`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 5.0),
            numBoolVars = 3,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalLinearPropagation()
            val session = startedSession(3, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            session.popTo(1)
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))

            val witness = assertIs<ComponentCheck.Feasible>(session.check())
            assertEquals(ComponentCheck.Feasible, witness)
            val assignment = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(assignment.reals[0] >= BigFraction.ofLong(2))
            assertTrue(assignment.reals[0] <= BigFraction.ofLong(5))
        }
    }

    @Test
    fun `surviving rows skipped by a retained point should remain enforced after retraction`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 3.0),
            numBoolVars = 4,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalLinearPropagation()
            val session = startedSession(4, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            session.popTo(1)
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

            assertIs<ComponentCheck.Feasible>(session.check())
            val assignment = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(assignment.reals[0] >= BigFraction.ofLong(3))
        }
    }

    @Test
    fun `retracting a bool guarded disjunction should drop its effect until reasserted`() {
        val model = realProblem(
            Linear.exact(
                intArrayOf(Term.ofRealVar(0)),
                listOf(BigFraction.ONE),
                LinearOp.LE,
                BigFraction.ONE,
                reification = Linear.Reification.IMPLIED,
                activatorLit = Lit.make(0, true),
            ),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            numBoolVars = 3,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalLinearPropagation()
            val session = startedSession(3, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))

            assertIs<ComponentCheck.Feasible>(session.check())
            val assignment = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(assignment.reals[0] >= BigFraction.ofLong(2))

            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        }
    }

    @Test
    fun `retracting non arithmetic decisions above an arithmetic assertion should preserve conflicts and witnesses`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            reifiedRealRow(Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            reifiedRealRow(Lit.make(2, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 3.0),
            numBoolVars = 5,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        ExactLiraSearchComponent(model).use { component ->
            component.observeCompleteTraversal()
            component.useIncrementalLinearPropagation()
            val session = startedSession(5, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            session.popTo(2)
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, false))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(4, true))))

            assertIs<ComponentCheck.Feasible>(session.check())
            val assignment = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(assignment.reals[0] >= BigFraction.ofLong(3))
        }
    }
}

internal fun partialModel(): Problem = intProblem(
    openBounds(),
    Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
    numBoolVars = 2,
)
