package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRetainedSources
import com.eignex.klause.lp.relaxation.RelaxationDomains
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpPropagatorBoundsTest {
    @Test
    fun `premised bound batches should explain the first conflicting prefix`() {
        val problem = Problem(3, 2, Array(2) { IntDomain(0, 10) }, emptyArray())
        val base = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1, 1)))
            .build(PropagationSession(problem))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(base, assertNotNull(base.model.authoritativeModel())))
            val session = SearchSession(listOf(lp))
            session.initialize()
            for (variable in 0..2) session.publish(SearchDecision.Bool(Lit.make(variable, true)))
            val first = base.intColOf[0]
            val second = base.intColOf[1]

            val result = lp.assertBounds(
                listOf(
                    LpPremisedBound(
                        first,
                        false,
                        ExactLpSide(ExactLpNumber.of(4L)),
                        SearchAtomPremise.Asserted(SearchDecision.Bool(0)),
                    ),
                    LpPremisedBound(
                        first,
                        true,
                        ExactLpSide(ExactLpNumber.of(3L)),
                        SearchAtomPremise.Asserted(SearchDecision.Bool(2)),
                    ),
                    LpPremisedBound(
                        second,
                        false,
                        ExactLpSide(ExactLpNumber.of(7L)),
                        SearchAtomPremise.Asserted(SearchDecision.Bool(4)),
                    ),
                ),
            )

            assertEquals(2, assertIs<LpBoundBatchResult.Conflict>(result).count)
            val conflict = assertIs<ComponentResult.Conflict>(lp.propagate(session))
            assertEquals(listOf(1, 3), assertNotNull(conflict.explanation).literals.sorted())
            assertEquals(BigFraction.ZERO, assertNotNull(lp.state?.activeSide(second, false)).side.number.value)
        }
    }

    @Test
    fun `rollback should retain only surviving bound premises`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 10)), emptyArray())
        val base = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1)))
            .build(PropagationSession(problem))
        val root = SearchAtomPremise.All(emptyList())
        val child = SearchAtomPremise.Asserted(SearchDecision.Bool(0))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(base, assertNotNull(base.model.authoritativeModel())))
            val column = base.intColOf[0]
            assertTrue(lp.assertBound(column, false, ExactLpSide(ExactLpNumber.of(1L)), root))
            val rootWitness = assertNotNull(lp.state?.activeSide(column, false)).witness
            lp.retract(0)
            assertSame(root, lp.boundPremise(rootWitness))
            assertTrue(lp.atLevel(1))
            assertTrue(lp.assertBound(column, false, ExactLpSide(ExactLpNumber.of(2L)), child))
            val childWitness = assertNotNull(lp.state?.activeSide(column, false)).witness
            assertSame(child, lp.boundPremise(childWitness))

            lp.retract(0)

            assertSame(root, lp.boundPremise(rootWitness))
            assertSame(SearchAtomPremise.Unavailable, lp.boundPremise(childWitness))
            assertEquals(rootWitness, assertNotNull(lp.state?.activeSide(column, false)).witness)
        }
    }

    @Test
    fun `premised bound batches should retract before a sibling explanation`() {
        val problem = Problem(4, 1, arrayOf(IntDomain(0, 10)), emptyArray())
        val base = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1)))
            .build(PropagationSession(problem))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(base, assertNotNull(base.model.authoritativeModel())))
            val session = SearchSession(listOf(lp))
            session.initialize()
            for (variable in 0..3) session.publish(SearchDecision.Bool(Lit.make(variable, true)))
            val column = base.intColOf[0]
            assertTrue(lp.atLevel(1))
            assertIs<LpBoundBatchResult.Applied>(
                lp.assertBounds(
                    listOf(
                        LpPremisedBound(
                            column,
                            false,
                            ExactLpSide(ExactLpNumber.of(5L)),
                            SearchAtomPremise.Asserted(SearchDecision.Bool(0)),
                        ),
                        LpPremisedBound(
                            column,
                            true,
                            ExactLpSide(ExactLpNumber.of(5L)),
                            SearchAtomPremise.Asserted(SearchDecision.Bool(2)),
                        ),
                    ),
                ),
            )
            assertTrue(lp.atLevel(0))
            assertTrue(lp.atLevel(1))

            assertIs<LpBoundBatchResult.Conflict>(
                lp.assertBounds(
                    listOf(
                        LpPremisedBound(
                            column,
                            false,
                            ExactLpSide(ExactLpNumber.of(7L)),
                            SearchAtomPremise.Asserted(SearchDecision.Bool(4)),
                        ),
                        LpPremisedBound(
                            column,
                            true,
                            ExactLpSide(ExactLpNumber.of(6L)),
                            SearchAtomPremise.Asserted(SearchDecision.Bool(6)),
                        ),
                    ),
                ),
            )

            val conflict = assertIs<ComponentResult.Conflict>(lp.propagate(session))
            assertEquals(listOf(5, 7), assertNotNull(conflict.explanation).literals.sorted())
        }
    }

    @Test
    fun `unavailable batched bound premise should withhold the whole conflict`() {
        for (upperUnavailable in listOf(false, true)) {
            val problem = Problem(1, 1, arrayOf(IntDomain(0, 10)), emptyArray())
            val base = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1)))
                .build(PropagationSession(problem))
            LpPropagator(object : LpSearchPolicy {}).use { lp ->
                assertTrue(lp.install(base, assertNotNull(base.model.authoritativeModel())))
                val session = SearchSession(listOf(lp))
                session.initialize()
                session.publish(SearchDecision.Bool(0))
                val premise = SearchAtomPremise.Asserted(SearchDecision.Bool(0))
                val column = base.intColOf[0]

                assertIs<LpBoundBatchResult.Conflict>(
                    lp.assertBounds(
                        listOf(
                            LpPremisedBound(
                                column,
                                false,
                                ExactLpSide(ExactLpNumber.of(4L)),
                                if (upperUnavailable) premise else SearchAtomPremise.Unavailable,
                            ),
                            LpPremisedBound(
                                column,
                                true,
                                ExactLpSide(ExactLpNumber.of(3L)),
                                if (upperUnavailable) SearchAtomPremise.Unavailable else premise,
                            ),
                        ),
                    ),
                )

                assertNull(assertIs<ComponentResult.Conflict>(lp.propagate(session)).explanation)
            }
        }
    }

    @Test
    fun `stopped premised batch should retain spent work and publish no bounds`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 10)), emptyArray())
        val base = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1)))
            .build(PropagationSession(problem))
        var stopped = false
        var spent = 0L
        LpPropagator(object : LpSearchPolicy {}, cancellation = ExecutionControl { stopped }, onEdit = {
            spent += it
            stopped = true
        }).use { lp ->
            assertTrue(lp.install(base, assertNotNull(base.model.authoritativeModel())))
            val before = assertNotNull(lp.state)
            val column = base.intColOf[0]
            val premise = SearchAtomPremise.All(emptyList())

            val result = lp.assertBounds(
                listOf(
                    LpPremisedBound(column, false, ExactLpSide(ExactLpNumber.of(2L)), premise),
                    LpPremisedBound(column, true, ExactLpSide(ExactLpNumber.of(8L)), premise),
                ),
            )

            assertIs<LpBoundBatchResult.Declined>(result)
            assertSame(before, lp.state)
            assertEquals(before.model.numVars.toLong() * 2L, spent)
        }
    }

    @Test
    fun `source edits should assert live bounds before numerical preparation and retain rollback`() {
        val problem = Problem(
            1,
            1,
            arrayOf(IntDomain(3, 10)),
            arrayOf(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 8)),
        )
        var live = problem.finiteIntDomain(0).withMinAtLeast(4L)
        val domains = object : RelaxationDomains {
            override fun intDomain(varId: Int): IntDomain = live
            override fun boolValue(varId: Int): Boolean? = null
        }
        val sources = LpRetainedSources(
            problem,
            CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1L))),
        )
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(sources, LpRetainedSources.emptyModel()))
            val root = assertNotNull(sources.prepare(assertNotNull(lp.state), domains))
            assertTrue(lp.editSources(root) { _, _ -> SearchAtomPremise.All(emptyList()) })
            assertEquals(BigFraction.ofLong(4L), assertNotNull(lp.solve()).lowerBound)
            val prepared = assertNotNull(lp.metrics).preparationAttempts
            assertTrue(assertIs<SearchAtomPremise.All>(lp.activeBoundPremise(0, false)).premises.isEmpty())
            assertTrue(lp.atLevel(1))
            live = live.withMinAtLeast(6L)
            val child = assertNotNull(sources.prepare(assertNotNull(lp.state), domains))

            assertTrue(lp.editSources(child))

            assertEquals(BigFraction.ofLong(6L), assertNotNull(lp.solve()).lowerBound)
            assertTrue(assertNotNull(lp.metrics).preparationAttempts > prepared)
            assertEquals(SearchAtomPremise.Unavailable, lp.activeBoundPremise(0, false))
            assertTrue(lp.atLevel(0))
            sources.retract(0)
            assertEquals(BigFraction.ofLong(4L), assertNotNull(lp.solve()).lowerBound)
            assertTrue(lp.resetRoot())
            val created = assertNotNull(lp.metrics).createdOwners
            assertTrue(assertIs<SearchAtomPremise.All>(lp.activeBoundPremise(0, false)).premises.isEmpty())
            live = problem.finiteIntDomain(0)
            assertTrue(lp.editSources(assertNotNull(sources.prepare(assertNotNull(lp.state), domains))))
            assertEquals(BigFraction.ofLong(3L), assertNotNull(lp.solve()).lowerBound)
            assertTrue(assertNotNull(lp.metrics).createdOwners > created)
        }
    }

    @Test
    fun `single bound batch skips unchanged sides and explains single side conflicts`() {
        val problem = Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray())
        val base = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1)))
            .build(PropagationSession(problem))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(base, assertNotNull(base.model.authoritativeModel())))
            val session = SearchSession(listOf(lp))
            session.initialize()
            session.publish(SearchDecision.Bool(Lit.make(0, true)))
            session.publish(SearchDecision.Bool(Lit.make(1, true)))
            val col = base.intColOf[0]
            val before = assertNotNull(lp.state)

            assertEquals(
                LpBoundBatchResult.Applied(0),
                lp.assertBounds(
                    LpPremisedBound(
                        col,
                        false,
                        ExactLpSide(ExactLpNumber.of(0L)),
                        SearchAtomPremise.Asserted(SearchDecision.Bool(0)),
                    ),
                ),
            )
            assertSame(before, lp.state)

            assertEquals(
                LpBoundBatchResult.Applied(1),
                lp.assertBounds(
                    LpPremisedBound(
                        col,
                        false,
                        ExactLpSide(ExactLpNumber.of(6L)),
                        SearchAtomPremise.Asserted(SearchDecision.Bool(0)),
                    ),
                ),
            )
            assertEquals(BigFraction.ofLong(6L), assertNotNull(lp.state?.activeSide(col, false)).side.number.value)

            val conflict = assertIs<LpBoundBatchResult.Conflict>(
                lp.assertBounds(
                    LpPremisedBound(
                        col,
                        true,
                        ExactLpSide(ExactLpNumber.of(4L)),
                        SearchAtomPremise.Asserted(SearchDecision.Bool(2)),
                    ),
                ),
            )
            assertEquals(1, conflict.count)
            val explained = assertIs<ComponentResult.Conflict>(lp.propagate(session))
            assertEquals(listOf(1, 3), assertNotNull(explained.explanation).literals.sorted())
        }
    }
}
