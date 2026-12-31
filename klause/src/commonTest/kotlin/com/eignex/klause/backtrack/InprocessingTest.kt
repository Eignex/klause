package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.stats.SearchStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class InprocessingTest {

    private class CountingPass(
        override val preservesVariables: Boolean = true,
        private val work: Long = 0L,
        private val grow: Boolean = false,
        private val rootUnit: Boolean = false,
    ) : InprocessingPass {
        var runs = 0
        var resets = 0
        var containingWork = 0L
        var publications = 0

        override fun run(
            session: PropagationSession,
            params: BacktrackParams,
            stats: SearchStatsSink?,
            containingWork: Long,
        ) {
            this.containingWork = containingWork
            runs++
            session.chargeInprocessingWork(work)
            if (grow) session.addRootDerivedClause(Clause(intArrayOf(0, 2)), 2, 0, false)
            if (rootUnit) session.addRootDerivedClause(Clause(intArrayOf(0)), 1, 0, false)
        }

        override fun reset() {
            resets++
        }

        override fun rootPublished() {
            publications++
        }
    }

    private fun problem(): Problem = boolProblem(2, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))

    private fun session(): PropagationSession = PropagationSession(problem().bake())

    @Test
    fun `a variable-eliminating pass should be rejected at construction`() {
        assertFailsWith<IllegalArgumentException> {
            Inprocessing(listOf(CountingPass(preservesVariables = false)), cadence = 1)
        }
    }

    @Test
    fun `reset should restore the cadence countdown and reset every pass`() {
        val pass = CountingPass()
        val loop = Inprocessing(listOf(pass), cadence = 2)
        val session = session()
        val params = BacktrackParams(randomSeed = 0L)
        loop.onRestart(session, params)
        loop.reset()
        loop.onRestart(session, params)
        assertEquals(0, pass.runs)
        assertEquals(1, pass.resets)
        loop.onRestart(session, params)
        assertEquals(1, pass.runs)
    }

    @Test
    fun `from should build a loop only for an unseeded search with a pass enabled`() {
        assertNull(Inprocessing.from(BacktrackParams(randomSeed = 0L, inprocessingWork = 0L)))
        assertNull(Inprocessing.from(BacktrackParams(randomSeed = 0L, inprocessingRootWork = 0L)))
        assertNotNull(Inprocessing.from(BacktrackParams(randomSeed = 0L)))
        assertNotNull(Inprocessing.from(BacktrackParams(
            randomSeed = 0L,
            vivification = true, inprocessingRootWork = 0L,
        )))
        assertNull(
            Inprocessing.from(
                BacktrackParams(
                    randomSeed = 0L,
                    vivification = true, assumptions = Assumptions(bools = mapOf(0 to true)),
                ),
            ),
        )
    }

    @Test
    fun `work triggers should run at safe roots without a restart`() {
        val pass = CountingPass(work = 7L)
        val loop = Inprocessing(listOf(pass), cadence = 100)
        val session = session()
        val params = BacktrackParams(randomSeed = 0L, inprocessingInterval = 1L, inprocessingCooldown = 10L)

        session.chargeInprocessingWork(10L)
        loop.onRoot(session, params)
        repeat(20) { loop.onRoot(session, params) }
        assertEquals(1, pass.runs)
        session.chargeInprocessingWork(10L)
        loop.onRoot(session, params)

        assertEquals(2, pass.runs)
    }

    @Test
    fun `warmup should require work after the first complete root`() {
        for (restart in listOf(false, true)) {
            val pass = CountingPass()
            val loop = Inprocessing(listOf(pass), cadence = 1)
            val session = session()
            val params = BacktrackParams(randomSeed = 0L, inprocessingInterval = 1L, inprocessingWarmupWork = 10L)
            val opportunity = {
                if (restart) loop.onRestart(session, params) else loop.onRoot(session, params)
            }
            session.chargeInprocessingWork(1000L)

            opportunity()
            assertEquals(0, pass.runs)
            session.chargeInprocessingWork(9L)
            opportunity()
            assertEquals(0, pass.runs)
            session.chargeInprocessingWork(1L)
            opportunity()

            assertEquals(1, pass.runs)
        }
    }

    @Test
    fun `warmup should exclude clause growth already present at its first root`() {
        val pass = CountingPass()
        val loop = Inprocessing(listOf(pass), cadence = 100)
        val session = session()
        val params = BacktrackParams(randomSeed = 0L, inprocessingGrowth = 1, inprocessingWarmupWork = 10L)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
        loop.onRoot(session, params)

        session.chargeInprocessingWork(10L)
        loop.onRoot(session, params)
        assertEquals(0, pass.runs)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
        loop.onRoot(session, params)

        assertEquals(1, pass.runs)
    }

    @Test
    fun `scope reset should renew the warmup origin`() {
        val pass = CountingPass()
        val loop = Inprocessing(listOf(pass), cadence = 1)
        val session = session()
        val params = BacktrackParams(randomSeed = 0L, inprocessingInterval = 1L, inprocessingWarmupWork = 10L)
        loop.onRoot(session, params)
        session.chargeInprocessingWork(10L)
        loop.onRoot(session, params)

        loop.reset()
        loop.onRoot(session, params)
        assertEquals(1, pass.runs)
        session.chargeInprocessingWork(10L)
        loop.onRoot(session, params)

        assertEquals(2, pass.runs)
    }

    @Test
    fun `pass attachments should not earn another growth opportunity`() {
        val pass = CountingPass(grow = true)
        val loop = Inprocessing(listOf(pass), cadence = 100)
        val session = session()
        val params = BacktrackParams(randomSeed = 0L, inprocessingGrowth = 1)
        session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)

        repeat(3) { loop.onRoot(session, params) }

        assertEquals(1, pass.runs)
    }

    @Test
    fun `a later pass should receive only the remaining containing allowance`() {
        val first = CountingPass(work = 3L)
        val second = CountingPass()
        val loop = Inprocessing(listOf(first, second), cadence = 1)

        loop.onRestart(session(), BacktrackParams(randomSeed = 0L, inprocessingWork = 7L))

        assertEquals(4L, second.containingWork)
    }

    @Test
    fun `completed publication should notify passes without running another slice`() {
        val session = session()
        val cp = CpSearchComponent(session)
        val context = SearchSession(listOf(cp))
        assertIs<ComponentResult.Consistent>(context.initialize())
        val pass = CountingPass(rootUnit = true)
        val loop = Inprocessing(listOf(pass), cadence = 1)
        val params = BacktrackParams(randomSeed = 0L)
        assertTrue(loop.onRestart(session, params))
        assertEquals(0, pass.publications)

        val result = loop.refreshRoot(cp, context, params)

        assertIs<ComponentResult.Consistent>(result)
        assertEquals(1, pass.publications)
        assertEquals(1, pass.runs)
        assertEquals(true, context.boolValue(0))
    }

    @Test
    fun `cancelled publication should withhold pass notification`() {
        val session = session()
        val cp = CpSearchComponent(session)
        val context = SearchSession(listOf(cp))
        assertIs<ComponentResult.Consistent>(context.initialize())
        val pass = CountingPass(rootUnit = true)
        val loop = Inprocessing(listOf(pass), cadence = 1)
        val params = BacktrackParams(randomSeed = 0L)
        assertTrue(loop.onRestart(session, params))

        val result = loop.refreshRoot(cp, context, params.copy(cancellation = ExecutionControl { true }))

        assertNull(result)
        assertEquals(0, pass.publications)
        assertTrue(loop.retainsPublication)
    }

    @Test
    fun `indeterminate peer publication should withhold pass notification`() {
        val session = session()
        val cp = CpSearchComponent(session)
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                ComponentResult.Indeterminate
        }
        val context = SearchSession(listOf(cp, peer))
        assertIs<ComponentResult.Consistent>(context.initialize())
        val pass = CountingPass(rootUnit = true)
        val loop = Inprocessing(listOf(pass), cadence = 1)
        val params = BacktrackParams(randomSeed = 0L)
        assertTrue(loop.onRestart(session, params))

        val result = loop.refreshRoot(cp, context, params)

        assertIs<ComponentResult.Indeterminate>(result)
        assertEquals(0, pass.publications)
        assertTrue(loop.retainsPublication)
    }

    @Test
    fun `resetting cursors should retain unpaid work debt`() {
        val pass = CountingPass(work = 10L)
        val loop = Inprocessing(listOf(pass), cadence = 1)
        val session = session()
        val params = BacktrackParams(randomSeed = 0L, inprocessingWork = 5L)

        loop.onRestart(session, params)
        loop.reset()
        loop.onRestart(session, params)

        assertEquals(1, pass.runs)
    }

    @Test
    fun `probe intervals should exclude maintenance while cheap passes continue`() {
        for (native in listOf(false, true)) {
            val session = PropagationSession(problem().bake(), nativeSat = native)
            val cheapWork = 50L
            val loop = Inprocessing(listOf(RootProbingPass(), CountingPass(work = cheapWork)), cadence = 1)
            val params = BacktrackParams(randomSeed = 0L, rootProbeBatch = 1, rootProbeImplications = false,
                inprocessingProbeInterval = 100L)
            fun restartWork(): Long {
                val before = session.work
                loop.onRestart(session, params)
                return session.work - before
            }

            assertTrue(restartWork() > cheapWork)
            repeat(3) { assertEquals(cheapWork, restartWork()) }
            session.chargeInprocessingWork(99L)
            assertEquals(cheapWork, restartWork())
            session.chargeInprocessingWork(1L)

            assertTrue(restartWork() > cheapWork)
        }
    }

    @Test
    fun `learned cleanup should wait for a paused root publication with a grown store`() {
        for (native in listOf(false, true)) {
            val rootVariable = 512
            val rootLiteral = Lit.make(rootVariable, true)
            val source = Problem(rootVariable + 1, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 3)),
                Clause(intArrayOf(1, rootLiteral)),
            ))
            val session = PropagationSession(source, nativeSat = native)
            val cp = CpSearchComponent(session)
            val context = SearchSession(listOf(cp))
            assertIs<ComponentResult.Consistent>(context.initialize())
            repeat(1024) { session.addLearnedClause(Clause(intArrayOf(2, 3)), 9) }
            val loop = Inprocessing(listOf(RootProbingPass()), cadence = 1)
            val params = BacktrackParams(randomSeed = 0L, rootProbeBatch = 2)
            assertTrue(loop.onRestart(session, params))
            val work = session.work
            assertNull(loop.refreshRoot(cp, context, params.copy(
                cancellation = ExecutionControl { session.work > work })))
            assertTrue(session.work > work)
            assertNull(context.boolValue(rootVariable))
            val count = session.learnedClauseCount
            val revision = session.learnedClauseRevision

            forgetIfOverCap(session, BacktrackParams(randomSeed = 0L, maxLearnedClauses = 0), loop.retainsPublication)

            assertFalse(session.fixpointCancelled)
            assertEquals(count, session.learnedClauseCount)
            assertEquals(revision, session.learnedClauseRevision)
            assertIs<ComponentResult.Consistent>(loop.refreshRoot(cp, context, params))
            assertEquals(true, context.boolValue(rootVariable))
        }
    }

    @Test
    fun `conflict funding should throttle ordinary inprocessing on low conflict high restart runs`() {
        val throttledPass = CountingPass(work = 100L)
        val generousPass = CountingPass(work = 100L)
        val throttledTuning = BacktrackTuning.DEFAULT.copy(
            inprocessingInitialWork = 100L,
            inprocessingWorkPerConflict = 10L,
            inprocessingMinConflictSliceWork = 50L,
        )
        val generousTuning = BacktrackTuning.DEFAULT.copy(
            inprocessingInitialWork = 100_000L,
            inprocessingWorkPerConflict = 10_000L,
            inprocessingMinConflictSliceWork = 1L,
        )
        val throttled = Inprocessing(listOf(throttledPass), cadence = 1, tuning = throttledTuning)
        val generous = Inprocessing(listOf(generousPass), cadence = 1, tuning = generousTuning)
        val throttledSession = session()
        val generousSession = session()
        val params = BacktrackParams(randomSeed = 0L)

        // First restart runs using the initial allowance.
        throttled.onRestart(throttledSession, params, conflicts = 0L)
        generous.onRestart(generousSession, params, conflicts = 0L)
        val afterInitial = throttledPass.runs
        assertTrue(afterInitial > 0)

        // High-frequency restarts with too few conflicts withhold additional slices while generous funding runs.
        repeat(10) {
            throttled.onRestart(throttledSession, params, conflicts = 4L)
            generous.onRestart(generousSession, params, conflicts = 4L)
        }
        assertEquals(afterInitial, throttledPass.runs)
        assertTrue(throttledPass.runs < generousPass.runs)

        // Accruing enough conflicts resumes throttled inprocessing under a tighter containing allowance.
        throttled.onRestart(throttledSession, params, conflicts = 5L)
        generous.onRestart(generousSession, params, conflicts = 5L)
        assertTrue(throttledPass.runs > afterInitial)
        assertTrue(throttledPass.containingWork < generousPass.containingWork)
    }
}
