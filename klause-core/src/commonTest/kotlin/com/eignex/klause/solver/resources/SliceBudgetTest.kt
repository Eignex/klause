package com.eignex.klause.solver.resources

import com.eignex.klause.stats.SearchStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class SliceBudgetTest {

    @Test
    fun `rearming an expired slice should replace its time limit`() {
        val slice = SliceBudget({ 0L }, { 0L })
        slice.begin(sliceMillis = 0L, sliceNodes = -1L)
        assertTrue(slice.expired())

        slice.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = -1L)

        assertFalse(slice.expired())
        assertEquals(null, slice.deadline)

        slice.begin(sliceMillis = 60_000L, sliceNodes = -1L)

        assertFalse(slice.expired())
        assertFalse(slice.deadline!!.hasPassedNow())
    }

    @Test
    fun `timed slices should not carry overspend debt into following timed slices`() {
        var work = 0L
        val slice = SliceBudget({ 0L }, { work })
        assertTrue(slice.begin(sliceMillis = 60_000L, sliceNodes = 1L))
        work = 5L * LP_WORK_PER_NODE
        slice.noteOverspend()

        assertTrue(slice.begin(sliceMillis = 60_000L, sliceNodes = 2L))
        assertEquals(0L, slice.repaidWork)
        assertEquals(2L, slice.remainingNodes())
    }

    @Test
    fun `slice control should repay overspend on timed slices only when work scheduled`() {
        for (workScheduled in listOf(false, true)) {
            var work = 0L
            val token = if (workScheduled) ExecutionControl.workScheduled() else ExecutionControl.Never
            val budget = SliceBudget({ 0L }, { work })
            val control = SliceControl(ExecutionControl.Never, budget)

            assertTrue(control.beginSlice(token, sliceMillis = 60_000L, sliceNodes = 1L))
            work = 5L * LP_WORK_PER_NODE
            budget.noteOverspend()

            val admitted = control.beginSlice(token, sliceMillis = 60_000L, sliceNodes = 2L)
            assertEquals(!workScheduled, admitted)
            assertEquals(if (workScheduled) 2L else 0L, control.repaidWork)
        }
    }

    @Test
    fun `debt observations should describe only the current slice repayment`() {
        var work = 0L
        val slice = SliceBudget({ 0L }, { work })
        slice.begin(Long.MAX_VALUE, 1L)
        work = 3L * LP_WORK_PER_NODE
        slice.noteOverspend()

        assertFalse(slice.begin(Long.MAX_VALUE, 2L))
        assertEquals(2L, slice.repaidWork)
        assertTrue(slice.begin(Long.MAX_VALUE, 4L))
        assertEquals(0L, slice.repaidWork)
        assertEquals(4L * LP_WORK_PER_NODE, slice.remainingLpWork())
    }

    @Test
    fun `expiry polls should account for native propagation completed inside a decision`() {
        var work = 0L
        val slice = SliceBudget({ 0L }, { 0L }, { work })
        slice.begin(Long.MAX_VALUE, 1L)

        work = PROPAGATION_WORK_PER_NODE

        assertTrue(slice.expired())
    }

    @Test
    fun `work that no later slice repeats should end on counted work instead of the clock`() {
        var work = 0L
        val slice = SliceBudget({ 0L }, { work })
        slice.begin(sliceMillis = 0L, sliceNodes = 1L)

        slice.untilWorkExpires {
            assertFalse(slice.expired())
            work = LP_WORK_PER_NODE
            assertTrue(slice.expired())
        }
    }

    @Test
    fun `remaining native LP allowance should account for fractional work and decisions`() {
        var nodes = 0L
        var work = 0L
        val slice = SliceBudget({ nodes }, { work })
        slice.begin(Long.MAX_VALUE, 2L)

        work = LP_WORK_PER_NODE - 1L
        nodes = 1L

        assertEquals(1L, slice.remainingLpWork())
    }

    @Test
    fun `native LP allowance should saturate without wrapping`() {
        val slice = SliceBudget({ 0L }, { 0L })
        slice.begin(Long.MAX_VALUE, Long.MAX_VALUE)

        assertEquals(Long.MAX_VALUE / LP_WORK_PER_NODE * LP_WORK_PER_NODE, slice.remainingLpWork())
    }

    @Test
    fun `search should inherit preparation charges and overspend`() {
        var work = 0L
        val preparation = SliceBudget({ 0L }, { 0L }, { work })
        preparation.begin(Long.MAX_VALUE, 2L)
        work = 5L * PROPAGATION_WORK_PER_NODE
        preparation.noteOverspend()
        val search = SliceBudget({ 0L }, { 0L }, { work }, preparation)

        assertFalse(search.begin(Long.MAX_VALUE, 2L))
        assertTrue(search.begin(Long.MAX_VALUE, 2L))
        assertFalse(search.expired())
        work += PROPAGATION_WORK_PER_NODE
        search.charge()

        assertTrue(search.expired())
        assertEquals(6L, search.spent())
    }

    @Test
    fun `search should inherit fractional preparation charges`() {
        var work = PROPAGATION_WORK_PER_NODE - 1L
        val preparation = SliceBudget({ 0L }, { 0L }, { work })
        preparation.begin(Long.MAX_VALUE, 1L)
        preparation.noteOverspend()
        val search = SliceBudget({ 0L }, { 0L }, { work }, preparation)
        search.begin(Long.MAX_VALUE, 1L)

        work++
        search.charge()

        assertTrue(search.expired())
    }

    @Test
    fun `a work-bounded slice should also end at its time`() {
        val search = SearchStatsSink()
        val slice = SliceBudget({ search.nodeCount }, { 0L })

        slice.begin(sliceMillis = 0L, sliceNodes = 10L)

        assertTrue(slice.expired())
    }

    @Test
    fun `fractional propagation charges should carry across slices`() {
        var work = 0L
        val slice = SliceBudget({ 0L }, { 0L }, { work })
        slice.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 1L)
        work = PROPAGATION_WORK_PER_NODE - 1L
        slice.charge()
        assertFalse(slice.expired())

        slice.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 1L)
        work++
        slice.charge()

        assertTrue(slice.expired())
    }

    @Test
    fun `nested search should repay overspend only through its owning budget`() {
        var nodes = 0L
        val owner = SliceBudget({ nodes }, { 0L })
        val nested = SliceBudget({ nodes }, { 0L }, ownsWorkDebt = false)
        owner.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 2L)
        nested.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = owner.remainingNodes())
        nodes = 5L
        nested.noteOverspend()
        owner.noteOverspend()

        assertFalse(owner.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 2L))
        assertTrue(owner.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 2L))
        assertTrue(nested.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = owner.remainingNodes()))
        nodes++

        assertTrue(nested.expired())
        assertTrue(owner.expired())
    }

    @Test
    fun `nested propagation should charge only work within its current slice`() {
        var work = 5L * PROPAGATION_WORK_PER_NODE
        val owner = SliceBudget({ 0L }, { 0L }, { work })
        val nested = SliceBudget({ 0L }, { 0L }, { work }, ownsWorkDebt = false)
        assertFalse(owner.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 2L))
        assertFalse(owner.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 2L))
        assertTrue(owner.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = 2L))
        assertTrue(nested.begin(sliceMillis = Long.MAX_VALUE, sliceNodes = owner.remainingNodes()))

        work += PROPAGATION_WORK_PER_NODE
        nested.charge()
        owner.charge()

        assertTrue(nested.expired())
        assertTrue(owner.expired())
    }

    @Test
    fun `settling the same overspend twice should repay it only once`() {
        var nodes = 0L
        val slice = SliceBudget({ nodes }, { 0L })
        slice.begin(Long.MAX_VALUE, 2L)
        nodes = 5L

        slice.noteOverspend()
        slice.noteOverspend()

        assertFalse(slice.begin(Long.MAX_VALUE, 2L))
        assertTrue(slice.begin(Long.MAX_VALUE, 2L))
        assertEquals(1L, slice.remainingNodes())
    }

    @Test
    fun `a large offered slice should not wrap its end`() {
        var nodes = Long.MAX_VALUE - 10L
        val slice = SliceBudget({ nodes }, { 0L })

        assertTrue(slice.begin(Long.MAX_VALUE, Long.MAX_VALUE))
        nodes++

        assertFalse(slice.expired())
        assertEquals(Long.MAX_VALUE - 1L, slice.remainingNodes())
    }

    @Test
    fun `theory work should charge slice budgets when supplied`() {
        var work = 0L
        val slice = SliceBudget({ 0L }, { 0L }, theoryWork = { work })
        slice.begin(Long.MAX_VALUE, 1L)
        assertFalse(slice.expired())

        work = THEORY_WORK_PER_NODE

        assertTrue(slice.expired())
    }

    @Test
    fun `slice control should separate run end from slice pause and expiry across turns`() {
        var nodes = 0L
        var paused = false
        var globalStopped = false
        val budget = SliceBudget({ nodes }, { 0L })
        val control = SliceControl(ExecutionControl.Never, budget)

        assertTrue(
            control.beginSlice(
                ExecutionControl { globalStopped },
                Long.MAX_VALUE,
                2L,
                pause = Cancellation { paused },
            ),
        )
        assertFalse(control.runEnd())
        assertFalse(control.sliceEnd())

        paused = true
        assertFalse(control.runEnd())
        assertTrue(control.sliceEnd())
        assertTrue(control.workOrPauseExpired())

        control.clearPause()
        assertFalse(control.sliceEnd())

        nodes = 2L
        assertFalse(control.runEnd())
        assertTrue(control.sliceEnd())

        globalStopped = true
        assertTrue(control.runEnd())
        assertTrue(control.sliceEnd())
    }

    @Test
    fun `slice control should preserve lifetime cancellation and work debt repayment across slices`() {
        var nodes = 0L
        var lifetimeStopped = false
        val base = ExecutionControl.Never.withLifetime(ExecutionControl { lifetimeStopped })
        val budget = SliceBudget({ nodes }, { 0L })
        val control = SliceControl(base, budget)

        assertTrue(control.beginSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L))
        nodes = 4L
        budget.noteOverspend()

        assertFalse(control.beginSlice(ExecutionControl.Never, Long.MAX_VALUE, 2L))
        val firstRepaid = control.repaidWork
        assertTrue(firstRepaid > 0L)

        assertFalse(control.beginSlice(ExecutionControl.Never, Long.MAX_VALUE, 2L, pause = Cancellation { true }))
        assertEquals(0L, control.repaidWork)

        assertTrue(control.beginSlice(ExecutionControl.Never, Long.MAX_VALUE, 2L))
        assertTrue(control.repaidWork > 0L && control.repaidWork < firstRepaid)
        assertFalse(control.runEnd())

        lifetimeStopped = true
        assertTrue(control.runEnd())
        assertTrue(control.sliceEnd())
    }

    @Test
    fun `slice control should combine turn and containing deadlines while respecting slice deadline policy`() {
        val clock = TestTimeSource()
        val globalEnd = clock.markNow() + 10.seconds
        val turnEnd = clock.markNow() + 3.seconds
        val containingEnd = clock.markNow() + 5.seconds
        val withSliceDeadlines = SliceControl(
            ExecutionControl.Never,
            SliceBudget({ 0L }, { 0L }),
            containingSlice = ExecutionControl.until(containingEnd),
        )
        val withoutSliceDeadlines = SliceControl(
            ExecutionControl.Never,
            SliceBudget({ 0L }, { 0L }),
            includeSliceDeadline = false,
            containingSlice = ExecutionControl.until(containingEnd),
        )

        assertTrue(
            withSliceDeadlines.beginTurn(
                ExecutionControl.until(globalEnd), Long.MAX_VALUE, -1L, ExecutionControl.until(turnEnd),
            ),
        )
        assertTrue(
            withoutSliceDeadlines.beginTurn(
                ExecutionControl.until(globalEnd), Long.MAX_VALUE, -1L, ExecutionControl.until(turnEnd),
            ),
        )

        assertEquals(globalEnd, withSliceDeadlines.runEnd.deadline())
        assertEquals(turnEnd, withSliceDeadlines.sliceEnd.deadline())
        assertEquals(globalEnd, withoutSliceDeadlines.sliceEnd.deadline())

        withSliceDeadlines.clearPause()
        assertEquals(containingEnd, withSliceDeadlines.sliceEnd.deadline())
    }

    @Test
    fun `slice control should forward accounting only when enabled`() {
        var charged = 0L
        val metered = ExecutionControl(accounting = WorkMeter { charged += it })
        val forwarding = SliceControl(
            metered, SliceBudget({ 0L }, { 0L }), lifetime = metered, forwardAccounting = true, bindGlobal = false,
        )
        val isolated = SliceControl(
            metered, SliceBudget({ 0L }, { 0L }), lifetime = metered, forwardAccounting = false, bindGlobal = false,
        )

        assertNotNull(forwarding.runEnd.accounting)
        assertNotNull(forwarding.sliceEnd.accounting)
        assertNull(isolated.runEnd.accounting)
        assertNull(isolated.sliceEnd.accounting)

        forwarding.sliceEnd.charge(7L)
        assertTrue(charged > 0L)
        val afterForward = charged
        isolated.sliceEnd.charge(5L)
        assertEquals(afterForward, charged)
    }

    @Test
    fun `decision pacing should allow one decision before pausing on exhausted slice work`() {
        var work = 0L
        var stopped = false
        val control = SliceControl(
            ExecutionControl.Never,
            SliceBudget({ work }, { 0L }, ownsWorkDebt = false),
            lifetime = ExecutionControl.Never,
        )

        control.beginSlice(ExecutionControl { stopped }, Long.MAX_VALUE, 1L)
        assertFalse(control.pausesBeforeDecision())
        assertFalse(control.pausesBeforeDecision())

        work = 1L
        assertTrue(control.pausesBeforeDecision())

        stopped = true
        assertFalse(control.pausesBeforeDecision())
    }
}
