package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.openBounds
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.pipeline.linear.theory
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchConflictResolution
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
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
import kotlin.test.assertTrue

class SourceLiraComponentLpBoundsTest {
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
            sourceComponent(source).use { component ->
                val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
                session.initialize()
                repeat(2) {
                    assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, false))))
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
        sourceComponent(source).use { component ->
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
        sourceComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(0))
            session.initialize()
            val split = session.integerSplit(BigFraction.ofInteger(limit))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(split.negative)))
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val value = assertNotNull(result.model.valueOf(component.assignmentKey)).ints.single()
            assertTrue(value > limit)
        }
    }

    @Test
    fun `published integer bounds survive deferred assertion and retraction across siblings`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 8),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
            Linear.reified(Lit.make(2, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            numBoolVars = 3,
        )
        sourceComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())

            // Level 1 publishes x0 >= 3 while no arithmetic row is active, deferring LP assertion.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.IntAtLeast(0, 3L)))
            // Level 2 tightens x0 >= 7 and activates x0 <= 8, asserting x0 >= 7 at LP depth 2.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.IntAtLeast(0, 7L)))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))

            // Retracting to level 1 drops x0 >= 7 from LP and restores x0 >= 3 on the search trail.
            session.popTo(1)
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(1, true))))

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
}
