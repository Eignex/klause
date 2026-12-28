package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.solver.search.SearchAtomRegistry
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

class PublishedIntBoundsTest {
    private fun newStop(stopped: () -> Boolean = { false }): LinearOperationCancellation =
        LinearOperationCancellation({ ExecutionControl(stopped) }) { false }.also { it.begin() }

    @Test
    fun `single side tightening asserts only the changed side and skips unchanged sides`() {
        val model = exactModel(listOf(exactColumn(integral = false), exactColumn(), exactColumn(0L, 10L)))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(Any(), model))
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            session.initialize()
            session.publish(SearchDecision.IntAtLeast(0, 2L))
            session.publish(SearchDecision.IntAtMost(0, 8L))
            session.publish(SearchDecision.IntAtLeast(1, 0L))
            session.publish(SearchDecision.IntAtMost(1, 10L))
            val published = PublishedIntBounds(numIntVars = 2)
            val stop = newStop()

            assertEquals(LpBoundBatchResult.Applied(2), published.assertPending(session, 1, lp, stop))
            val afterRoot = assertNotNull(lp.state)
            val rootUpperWitness = assertNotNull(afterRoot.activeSide(1, upper = true)).witness
            assertEquals(LpBoundBatchResult.Applied(0), published.assertPending(session, 1, lp, stop))
            assertSame(afterRoot, lp.state)

            session.push(SearchDecision.IntAtLeast(0, 4L))
            assertTrue(lp.atLevel(1))
            published.mark(0, upper = false)

            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 1, lp, stop))
            val afterLevel1 = assertNotNull(lp.state)
            assertEquals(
                BigFraction.ofLong(4L),
                assertNotNull(afterLevel1.activeSide(1, upper = false)).side.number.value,
            )
            assertEquals(rootUpperWitness, assertNotNull(afterLevel1.activeSide(1, upper = true)).witness)
        }
    }

    @Test
    fun `retraction restores a weaker published side asserted only at a deeper scope`() {
        val model = exactModel(listOf(exactColumn()))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(Any(), model))
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            session.initialize()
            val published = PublishedIntBounds(numIntVars = 1)
            val stop = newStop()
            assertEquals(LpBoundBatchResult.Applied(0), published.assertPending(session, 0, lp, stop))

            session.push(SearchDecision.IntAtLeast(0, 3L))
            published.mark(0, upper = false)
            session.push(SearchDecision.IntAtLeast(0, 7L))
            published.mark(0, upper = false)
            assertTrue(lp.atLevel(2))
            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 0, lp, stop))
            assertEquals(
                BigFraction.ofLong(7L),
                assertNotNull(lp.state?.activeSide(0, upper = false)).side.number.value,
            )

            session.popTo(1)
            lp.retract(1)
            published.retract(1)
            assertNull(lp.state?.activeSide(0, upper = false))

            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 0, lp, stop))
            assertEquals(
                BigFraction.ofLong(3L),
                assertNotNull(lp.state?.activeSide(0, upper = false)).side.number.value,
            )

            session.popTo(0)
            lp.retract(0)
            published.retract(0)

            assertEquals(LpBoundBatchResult.Applied(0), published.assertPending(session, 0, lp, stop))
            assertNull(lp.state?.activeSide(0, upper = false))
        }
    }

    @Test
    fun `retraction reasserts a root bound first asserted at a deeper scope`() {
        val model = exactModel(listOf(exactColumn()))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(Any(), model))
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            session.initialize()
            session.publish(SearchDecision.IntAtLeast(0, 2L))
            val published = PublishedIntBounds(numIntVars = 1)
            val stop = newStop()
            session.push(SearchDecision.IntAtMost(0, 9L))
            assertTrue(lp.atLevel(1))
            assertEquals(LpBoundBatchResult.Applied(2), published.assertPending(session, 0, lp, stop))

            session.popTo(0)
            lp.retract(0)
            published.retract(0)
            assertNull(lp.state?.activeSide(0, upper = false))

            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 0, lp, stop))
            assertEquals(
                BigFraction.ofLong(2L),
                assertNotNull(lp.state?.activeSide(0, upper = false)).side.number.value,
            )
            assertNull(lp.state?.activeSide(0, upper = true))
        }
    }

    @Test
    fun `retraction reasserts a published bound previously shadowed by a scoped LP bound`() {
        val model = exactModel(listOf(exactColumn()))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(Any(), model))
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            session.initialize()
            session.publish(SearchDecision.IntAtLeast(0, 2L))
            val published = PublishedIntBounds(numIntVars = 1)
            val stop = newStop()
            session.push(SearchDecision.IntAtMost(0, 20L))
            assertTrue(lp.atLevel(1))
            assertTrue(lp.assertBound(0, upper = false, ExactLpSide(ExactLpNumber.of(10L))))
            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 0, lp, stop))
            assertEquals(
                BigFraction.ofLong(10L),
                assertNotNull(lp.state?.activeSide(0, upper = false)).side.number.value,
            )

            session.popTo(0)
            lp.retract(0)
            published.retract(0)
            assertNull(lp.state?.activeSide(0, upper = false))

            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 0, lp, stop))
            assertEquals(
                BigFraction.ofLong(2L),
                assertNotNull(lp.state?.activeSide(0, upper = false)).side.number.value,
            )
        }
    }

    @Test
    fun `declined and conflicting batches retain pending sides for later retry`() {
        val model = exactModel(listOf(exactColumn(upper = 5L), exactColumn()))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(Any(), model))
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            session.initialize()
            session.publish(SearchDecision.IntAtLeast(1, 3L))
            val published = PublishedIntBounds(numIntVars = 2)
            var cancelled = true
            val stop = newStop { cancelled }

            assertIs<LpBoundBatchResult.Declined>(published.assertPending(session, 0, lp, stop))
            assertNull(lp.state?.activeSide(1, upper = false))

            stop.end()
            cancelled = false
            stop.begin()
            session.push(SearchDecision.IntAtLeast(0, 8L))
            assertTrue(lp.atLevel(1))
            published.mark(0, upper = false)
            assertIs<LpBoundBatchResult.Conflict>(published.assertPending(session, 0, lp, stop))

            session.popTo(0)
            lp.retract(0)
            published.retract(0)

            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 0, lp, stop))
            assertEquals(
                BigFraction.ofLong(3L),
                assertNotNull(lp.state?.activeSide(1, upper = false)).side.number.value,
            )
        }
    }

    @Test
    fun `fractional active LP bounds compare exactly against integer published bounds`() {
        val model = exactModel(listOf(exactColumn()))
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            assertTrue(lp.install(Any(), model))
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            session.initialize()
            val fiveHalves = BigFraction.of(5L, 2L)
            assertTrue(lp.assertBound(0, upper = true, ExactLpSide(ExactLpNumber.of(fiveHalves))))
            val published = PublishedIntBounds(numIntVars = 1)
            val stop = newStop()

            session.publish(SearchDecision.IntAtMost(0, 3L))
            assertEquals(LpBoundBatchResult.Applied(0), published.assertPending(session, 0, lp, stop))
            assertEquals(fiveHalves, assertNotNull(lp.state?.activeSide(0, upper = true)).side.number.value)

            session.push(SearchDecision.IntAtMost(0, 2L))
            assertTrue(lp.atLevel(1))
            published.mark(0, upper = true)
            assertEquals(LpBoundBatchResult.Applied(1), published.assertPending(session, 0, lp, stop))
            assertEquals(BigFraction.ofLong(2L), assertNotNull(lp.state?.activeSide(0, upper = true)).side.number.value)
        }
    }
}
