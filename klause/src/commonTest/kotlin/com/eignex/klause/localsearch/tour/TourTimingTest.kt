package com.eignex.klause.localsearch.tour

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertNull

class TourTimingTest {

    @Test
    fun `waits past the arrival to use a cheaper travel bucket`() {
        val timing = timing()
        val domains = arrayOf(IntDomain(0, 0), IntDomain(0, 19), IntDomain(0, 30))

        val times = timing.complete(intArrayOf(0, 1, 2), domains, ExecutionControl.Never)

        assertContentEquals(longArrayOf(0, 10, 11), times)
    }

    @Test
    fun `keeps caller time pins when a later departure would be cheaper`() {
        val timing = timing()
        val domains = arrayOf(IntDomain(0, 0), IntDomain(1, 1), IntDomain(0, 30))

        val times = timing.complete(intArrayOf(0, 1, 2), domains, ExecutionControl.Never)

        assertContentEquals(longArrayOf(0, 1, 21), times)
    }

    @Test
    fun `skips a forbidden start in the cheaper bucket`() {
        val timing = timing(forbidden = listOf(10L..12L))
        val domains = arrayOf(IntDomain(0, 0), IntDomain(0, 19), IntDomain(0, 30))

        val times = timing.complete(intArrayOf(0, 1, 2), domains, ExecutionControl.Never)

        assertContentEquals(longArrayOf(0, 13, 14), times)
    }

    @Test
    fun `rejects a reversed precedence that requires a positive duration`() {
        val timing = timing(returnDuration = 1, precedence = listOf(TourPrecedence(2, 1)))
        val domains = arrayOf(IntDomain(0, 0), IntDomain(0, 19), IntDomain(0, 30))

        val times = timing.complete(intArrayOf(0, 1, 2), domains, ExecutionControl.Never)

        assertNull(times)
    }

    @Test
    fun `waits until a reversed zero duration precedence can share the next start`() {
        val timing = timing(cheapReturnTravel = 0, precedence = listOf(TourPrecedence(2, 1)))
        val domains = arrayOf(IntDomain(0, 0), IntDomain(0, 19), IntDomain(0, 30))

        val times = timing.complete(intArrayOf(0, 1, 2), domains, ExecutionControl.Never)

        assertContentEquals(longArrayOf(0, 10, 10), times)
    }

    private fun timing(
        forbidden: List<LongRange> = emptyList(),
        returnDuration: Long = 0,
        cheapReturnTravel: Long = 1,
        precedence: List<TourPrecedence> = emptyList(),
    ): TourTiming = TourTiming(
        duration = longArrayOf(0, 0, returnDuration),
        bucketWidth = 10,
        bucketCount = 2,
        incoming = arrayOf(
            longArrayOf(),
            longArrayOf(1, 1, 0, 0, 0, 0),
            longArrayOf(0, 0, 20, cheapReturnTravel, 0, 0),
        ),
        forbiddenStarts = arrayOf(emptyList(), forbidden, emptyList()),
        precedences = precedence,
    )
}
