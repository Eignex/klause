package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.constsOf
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.pipeline.linear.theory
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchConflictResolution
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QfLiraSolverLpBoundsTest {
    @Test
    fun `registered source bounds should receive learned implications after a restart`() {
        val source = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(2.0), LinearOp.GE, 1.0),
            numBoolVars = 3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            realLower = doubleArrayOf(-2.0),
            realUpper = doubleArrayOf(2.0),
        )
        source.componentPlan().search(source, emptyMap()).use { planned ->
            val session = planned.session
            session.initialize()
            val split = session.realSplit()
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            session.push(SearchDecision.Bool(Lit.make(2, true)))
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(split.positive)))
            val clause = assertNotNull(conflict.explanation)
            assertContentEquals(intArrayOf(Lit.make(0, false), split.negative.literal), clause.literals.sortedArray())
            val learned = assertIs<SearchConflictResolution.Backjump>(
                session.explainedConflict(clause),
            ).conflict
            assertEquals(1, learned.decisionLevel)
            session.popTo(learned.decisionLevel)
            assertIs<SearchLearnedConflictResult.Resume>(learned.apply(session))
            assertIs<ComponentResult.Consistent>(session.restart())
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            assertEquals(1, session.learnedClauseCount)
            assertEquals(false, session.boolValue(split.positive.literal ushr 1))
        }
    }

    @Test
    fun `learned transformed and free source bounds should replay after restart and extend a witness`() {
        val source = evenDifferenceSource()
        source.componentPlan().search(source, emptyMap()).use { planned ->
            val component = assertIs<ExactLiraSearchComponent>(planned.theory)
            val session = planned.session
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            val alternatives = assertNotNull(component.nextBranch(session)).map {
                assertIs<RegisteredTheoryDecision>(assertIs<SearchDecision.Theory>(it).decision)
            }
            val transformed = alternatives.first {
                val atom = assertIs<SourceBoundAtom>(it.payload)
                val activity = atom.terms.filter { term -> term.source == SearchIntValue(0) }
                    .fold(BigFraction.ZERO) { sum, term -> sum + term.coefficient }
                if (atom.upper) activity > atom.threshold else activity < atom.threshold
            }
            val free = session.integerSplit(columns = 2).positive
            for (excluded in listOf(transformed, free)) {
                val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(excluded)))
                val expected = if (excluded == transformed) {
                    intArrayOf(Lit.make(0, false), excluded.literal xor 1)
                } else {
                    intArrayOf(excluded.literal xor 1)
                }
                assertContentEquals(expected.sortedArray(), assertNotNull(conflict.explanation).literals.sortedArray())
                val learned = assertIs<SearchConflictResolution.Backjump>(
                    session.explainedConflict(conflict.explanation),
                ).conflict
                session.popTo(learned.decisionLevel)
                assertIs<SearchLearnedConflictResult.Resume>(learned.apply(session))
                assertIs<ComponentResult.Consistent>(session.restart())
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
                assertEquals(!Lit.isPositive(excluded.literal), session.boolValue(excluded.literal ushr 1))
            }
            assertEquals(2, session.learnedClauseCount)
            val result = assertIs<SearchRunEvent.Satisfied>(session.openConditionedRun(source.numBoolVars).next())
            assertEquals(true, session.boolValue(0))
            val values = assertNotNull(result.model.valueOf(component.assignmentKey)).ints
            for (excluded in listOf(transformed, free)) {
                val atom = assertIs<SourceBoundAtom>(excluded.payload)
                val activity = atom.terms.fold(BigFraction.ZERO) { sum, term ->
                    sum + term.coefficient * BigFraction.of(
                        values[assertIs<SearchIntValue>(term.source).variable],
                        BIG_ONE,
                    )
                }
                assertTrue(if (atom.upper) activity > atom.threshold else activity < atom.threshold)
            }
        }
    }

    @Test
    fun `Boolean substitutions should restore source thresholds and cancelled premises on siblings`() {
        for (coefficients in listOf(doubleArrayOf(1.0), doubleArrayOf(1.0, -1.0))) {
            val factor = reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0)
                .withRows(
                    TaggedLinearRow(
                        intArrayOf(Term.ofLit(Lit.make(0, false))) + IntArray(coefficients.size) { Term.ofRealVar(0) },
                        RealConstants(RealConsts(doubleArrayOf(2.0)), RealConsts(coefficients), 1.0, false),
                        LinearOp.LE,
                    ),
                )
            val source = realProblem(
                factor,
                numBoolVars = 1,
                intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(2.0),
            )
            ExactLiraSearchComponent(source).use { component ->
                val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
                session.initialize()
                repeat(2) {
                    val conflict = assertIs<ComponentResult.Conflict>(
                        session.push(SearchDecision.Bool(Lit.make(0, false))),
                    )
                    assertContentEquals(intArrayOf(Lit.make(0, true)), assertNotNull(conflict.explanation).literals)
                    session.popTo(0)
                    assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
                    val result = assertIs<SearchResult.Satisfied>(session.solve(1))
                    val value = assertNotNull(result.model.valueOf(component.assignmentKey)).reals.single()
                    assertTrue(value >= BigFraction.ZERO && value <= BigFraction.ofLong(2))
                    assertTrue(
                        coefficients.fold(BigFraction.ZERO) { sum, coefficient ->
                            sum + assertNotNull(BigFraction.ofDouble(coefficient)) * value
                        } <= BigFraction.ONE,
                    )
                    session.popTo(0)
                }
            }
        }
    }

    @Test
    fun `a false equality should explore its disequality arms and restore equality on a sibling`() {
        val source = Problem(
            1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(-1), longArrayOf(0), null, null),
            factors = arrayOf(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0)),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            session.initialize()
            for (truth in listOf(false, true)) {
                session.push(SearchDecision.Bool(Lit.make(0, truth)))
                val result = assertIs<SearchResult.Satisfied>(session.solve(1))
                val value = assertNotNull(result.model.valueOf(component.assignmentKey)).ints.single()
                assertEquals(if (truth) BIG_ZERO else -BIG_ONE, value)
                session.popTo(0)
            }
        }
    }

    @Test
    fun `registered integers beyond Long should retain exact thresholds and witnesses`() {
        val limit = parseBigInt("18446744073709551617")
        val source = intProblem(openBounds())
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            session.initialize()
            val split = session.integerSplit(BigFraction.of(limit, BIG_ONE))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(split.negative)))
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val value = assertNotNull(result.model.valueOf(component.assignmentKey)).ints.single()
            assertTrue(value > limit)
        }
    }

    @Test
    fun `unbounded integer sources should split a bounded transformed coordinate and extend a witness`() {
        val source = intProblem(
            openBounds(2),
            Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.LE, 3),
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            session.initialize()
            val alternatives = assertNotNull(component.nextBranch(session))
            val branch = assertIs<SearchDecision.Theory>(alternatives.first()).decision
            val atom = assertIs<RegisteredTheoryDecision>(branch)
            assertEquals(2, assertIs<SourceBoundAtom>(atom.payload).terms.size)
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val values = assertNotNull(result.model.valueOf(component.assignmentKey)).ints
            assertEquals(BIG_ONE, values[0] - values[1])
            assertTrue(values[0] + values[1] >= BIG_ONE)
        }
    }

    @Test
    fun `a required transformed split should decline when its source registry is full`() {
        val source = intProblem(
            openBounds(2),
            Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.LE, 3),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0, maxAtoms = 0))
            session.initialize()
            assertIs<SearchResult.Indeterminate>(session.solve(0))
            assertNull(session.model().valueOf(component.assignmentKey))
        }
    }

    @Test
    fun `complementary registered integer conflicts should refute the full source through shared learning`() {
        val source = intProblem(
            IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
            Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 1),
        )
        ExactLiraSearchComponent(source).use { component ->
            val session = startedSession(0, component)
            val split = session.integerSplit()
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Theory(split.positive)))
            assertContentEquals(intArrayOf(split.negative.literal), assertNotNull(conflict.explanation).literals)
            val learned = assertIs<SearchConflictResolution.Backjump>(
                session.explainedConflict(conflict.explanation),
            ).conflict
            session.popTo(learned.decisionLevel)
            assertIs<SearchLearnedConflictResult.Chronological>(learned.apply(session))
            val opposite = assertIs<ComponentCheck.Infeasible>(component.check(session))
            assertContentEquals(intArrayOf(split.positive.literal), assertNotNull(opposite.explanation).literals)
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `a free coordinate restriction should replace a retained reduction before shared branching`() {
        val source = evenDifferenceSource()
        val stats = SmtStatsSink()
        ExactLiraSearchComponent(source).use { component ->
            component.observeWith(stats)
            val session = startedSession(1, component)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertNotNull(component.nextBranch(session))
            val requests = stats.snapshot().reductionRequests
            val split = session.integerSplit(BigFraction.ofLong(2), columns = 2)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(split.negative)))

            component.nextBranch(session)
            assertTrue(stats.snapshot().reductionRequests > requests)
            repeat(8) {
                if (component.check(session) !is ComponentCheck.Feasible) {
                    val alternatives = assertNotNull(component.nextBranch(session))
                    val branch = alternatives.first { decision ->
                        val atom = assertIs<SourceBoundAtom>(
                            assertIs<RegisteredTheoryDecision>(
                                assertIs<SearchDecision.Theory>(decision).decision,
                            ).payload,
                        )
                        val activity = atom.terms.fold(BigFraction.ZERO) { sum, term ->
                            val sourceValue = if (assertIs<SearchIntValue>(term.source).variable == 0) 2L else 1L
                            sum + term.coefficient * BigFraction.ofLong(sourceValue)
                        }
                        if (atom.upper) activity <= atom.threshold else activity >= atom.threshold
                    }
                    assertIs<ComponentResult.Consistent>(session.push(branch))
                }
            }
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val point = assertNotNull(session.model().valueOf(component.assignmentKey)).ints
            assertEquals(BIG_ONE, point[0] - point[1])
            assertTrue(point[0] + point[1] >= bigIntOf(3))
        }
    }

    private fun evenDifferenceSource() = intProblem(
        openBounds(2),
        Linear.reified(Lit.make(0, true), intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.GE, 1),
        Linear(intArrayOf(2, -2), intArrayOf(0, 1), LinearOp.LE, 3),
        Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
        numBoolVars = 1,
    )

    @Test
    fun `published integer bounds survive deferred assertion and retraction across siblings`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 8),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
            Linear.reified(Lit.make(2, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            numBoolVars = 3,
        )
        ExactLiraSearchComponent(source).use { component ->
            component.useIncrementalSourceRows()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())

            // Level 1 publishes x0 >= 3 while no arithmetic row is active, deferring LP assertion.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.IntAtLeast(0, 3L)))
            // Level 2 tightens x0 >= 7 and activates x0 <= 8, asserting x0 >= 7 at LP depth 2.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.IntAtLeast(0, 7L)))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            // Retracting to level 1 drops x0 >= 7 from LP and restores x0 >= 3 on the search trail.
            session.popTo(1)
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertNotNull(conflict.explanation)

            // Retracting to level 0 drops x0 >= 3, making x0 <= 2 feasible with x0 == x1 <= 2.
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(2, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            val solved = assertIs<SearchResult.Satisfied>(session.solve(3))
            val values = assertNotNull(solved.model.valueOf(component.assignmentKey)).ints
            assertTrue(values[0] <= bigIntOf(2L))
            assertEquals(values[0], values[1])
        }
    }

    @Test
    fun `self published index guard bounds tighten LP and remain consistent across push pop`() {
        val guard = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0).withLinearForm(
            LinearForm.Disjunction(
                listOf(
                    TaggedLinearRow(
                        intArrayOf(Term.ofIntVar(0)),
                        IntegerConstants(constsOf(longArrayOf(1L)), 0L),
                        LinearOp.NE,
                    ),
                    TaggedLinearRow(
                        intArrayOf(Term.ofIntVar(1)),
                        IntegerConstants(constsOf(longArrayOf(1L)), 10L),
                        LinearOp.GE,
                    ),
                ),
            ),
        )
        val source = intProblem(
            IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(1L, 5L), null, null),
            guard,
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
            numBoolVars = 1,
        )
        ExactLiraSearchComponent(source).use { component ->
            component.useIncrementalSourceRows()
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentResult.Consistent>(
                session.publish(SearchDecision.IntAtLeast(0, 0L), SearchAtomPremise.All(emptyList())),
            )
            assertIs<ComponentResult.Consistent>(
                session.publish(SearchDecision.IntAtMost(0, 1L), SearchAtomPremise.All(emptyList())),
            )

            // Partial linear propagation sees x1 <= 5 < 10 and publishes x0 >= 1 itself.
            assertIs<ComponentResult.Consistent>(session.propagate())
            assertEquals(1L, session.intLowerBound(0))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            val solved = assertIs<SearchResult.Satisfied>(session.solve(1))
            val values = assertNotNull(solved.model.valueOf(component.assignmentKey)).ints
            assertEquals(BIG_ONE, values[0])
        }
    }
}
