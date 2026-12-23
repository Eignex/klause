package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.LearnedRetirementStatus
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class RootLearnedRetirementTest {
    @Test
    fun `an earlier publication should not authorize a later selection`() = onEachStore(intArrayOf(4, 6)) {
        capture(0, LearnedRetirementStatus.Captured)
        retirement.rootPublished()
        retirement.markSelected()

        spend {
            assertFalse(retirement.prepare(session, params, it))
            retirement.advance(session, params, it)
        }

        assertTrue(session.isLearnedClause(0))
        retirement.rootPublished()
        spend {
            assertTrue(retirement.prepare(session, params, it))
            retirement.advance(session, params, it)
        }
        assertFalse(session.isLearnedClause(0))
    }

    @Test
    fun `protected continuation should wait through observer work`() = onEachStore(intArrayOf(1)) {
        captureAndPublish(0)
        repeat(2) { runSlice() }
        assertFalse(retirement.hasContinuation(session))

        assertNotNull(session.sharingMemory(maxWork = 1_000_000L).completeValues)

        assertFalse(retirement.hasContinuation(session))
        assertTrue(session.hasLearnedRetirementContinuation)
        assertTrue(session.isLearnedClause(0))
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `a protected owner should permit a later eligible retirement`() = onEachStore(intArrayOf(1)) {
        session.addLearnedClause(Clause(intArrayOf(4, 6)), 9)
        for (index in 0..1) {
            captureAndPublish(index)
            runSlice()
        }

        repeat(2) { advance() }

        assertTrue(session.isLearnedClause(0))
        assertFalse(session.isLearnedClause(1))
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `an unfundable class grant should leave capture ownership unchanged`() {
        for (grant in listOf(1L, 10L)) {
            onEachStore(intArrayOf(4, 6), grant) {
                val before = session.work

                capture(0, LearnedRetirementStatus.Deferred)

                assertEquals(before, session.work)
                assertFalse(retirement.hasCapture)
                assertFalse(session.hasLearnedRetirementContinuation)
                assertTrue(session.isLearnedClause(0))
            }
        }
    }

    @Test
    fun `an unfunded request should prevent parking a protected cycle`() = onEachStore(intArrayOf(1)) {
        session.addLearnedClause(Clause(intArrayOf(4, 6)), 9)
        for (index in 0..1) {
            captureAndPublish(index)
            runSlice()
        }
        val limited = params.copy(inprocessingRootWork = 48L)
        spend(limited) {
            retirement.advance(session, limited, it)
            retirement.finishSlice(session)
        }
        assertTrue(session.isLearnedClause(1))

        spend {
            retirement.advance(session, params, it)
            retirement.finishSlice(session)
        }

        assertTrue(retirement.hasContinuation(session))
        advance()
        assertFalse(session.isLearnedClause(1))
    }

    @Test
    fun `capture should respect the containing remainder inside a larger class grant`() =
        onEachStore(intArrayOf(4, 6)) {
            val before = session.work

            capture(0, LearnedRetirementStatus.Deferred, containingWork = 10L)

            assertEquals(before, session.work)
            assertFalse(retirement.hasCapture)
            assertTrue(session.isLearnedClause(0))
        }

    @Test
    fun `a cancelled owner should defer recapture until its funded unlink completes`() =
        onEachStore(intArrayOf(4, 6)) {
            capture(0, LearnedRetirementStatus.Captured)
            retirement.abandon()
            spend { retirement.prepare(session, params, it) }

            capture(0, LearnedRetirementStatus.Deferred)

            assertFalse(retirement.hasCapture)
            assertTrue(session.isLearnedClause(0))
            repeat(2) { advance() }
            capture(0, LearnedRetirementStatus.Captured)
            assertTrue(retirement.hasCapture)
        }

    private fun onEachStore(base: IntArray, grant: Long = 256L, test: RetirementRun.() -> Unit) {
        for (native in listOf(false, true)) RetirementRun(native, base, grant).test()
    }

    // A session with the base clause `base` and one learned clause, whose retirements spend from one root grant.
    private class RetirementRun(native: Boolean, base: IntArray, grant: Long) {
        val session = PropagationSession(Problem(4, 0, emptyArray(), arrayOf(Clause(base))), nativeSat = native)
        val retirement = RootLearnedRetirement()
        val params = BacktrackParams(randomSeed = 0L, inprocessingRootWork = grant)
        private val spending = InprocessingSpending(InprocessingKind.Root)

        init {
            assertEquals(native, session.usesNativeSat)
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 9)
        }

        fun spend(
            params: BacktrackParams = this.params,
            containingWork: Long = Long.MAX_VALUE,
            operation: (InprocessingBudget) -> Unit,
        ) = spending.run(session, params, null, containingWork = containingWork, operation = operation)

        fun capture(index: Int, expected: LearnedRetirementStatus, containingWork: Long = Long.MAX_VALUE) =
            spend(containingWork = containingWork) {
                assertEquals(expected,
                    retirement.capture(session, index, session.learnedRetirementGeneration, params, it))
            }

        fun captureAndPublish(index: Int) {
            capture(index, LearnedRetirementStatus.Captured)
            retirement.markSelected()
            retirement.rootPublished()
        }

        fun advance() = spend { retirement.advance(session, params, it) }

        fun runSlice() = spend {
            retirement.prepare(session, params, it)
            retirement.advance(session, params, it)
            retirement.finishSlice(session)
        }
    }
}
