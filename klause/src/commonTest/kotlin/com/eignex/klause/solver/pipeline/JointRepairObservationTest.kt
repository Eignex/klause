package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.JointRepairObservation
import com.eignex.klause.solver.neighborhood.JointRepairObservationCapture
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class JointRepairObservationTest {
    @Test
    fun `proposal capture should retain exact pins and actual free coordinates`() {
        val funding = SourceLpFunding(1_000_000, 1_000_000)
        val records = mutableListOf<JointRepairObservation>()
        val capture = JointRepairObservationCapture(SourceLpBudget(funding = funding), ExecutionControl.Never,
            records::add)
        val centers = mutableListOf(BigFraction.ONE, BigFraction.ofLong(2))
        val pins = linkedMapOf(0 to BigFraction.ONE)
        val bools = linkedMapOf(0 to true)

        capture.proposal(7, 2, 0, 1, 5, 2, "checked-pooled", centers, 2, null,
            ExactNeighborhoodCondition(bools, pins, pins, BigFraction.ofLong(3)))
        centers[0] = BigFraction.ZERO
        pins.clear()
        bools.clear()

        val record = records.single()
        assertEquals(mapOf(0 to BigFraction.ONE, 1 to BigFraction.ofLong(2)), record.centers)
        assertEquals(mapOf(0 to BigFraction.ONE), record.lower)
        assertEquals(record.lower, record.upper)
        assertEquals(mapOf(0 to true), record.bools)
        assertEquals(listOf(1), record.freed)
        assertEquals(5, record.requestedCount)
        assertEquals(2, record.effectiveCount)
        assertEquals(2, record.operator)
        assertEquals(0L, record.schedulingRound)
        assertEquals(1L, record.proposalRound)
        assertTrue(funding.spent > 0)
        assertTrue(funding.allocated > 0)
    }

    @Test
    fun `capture should spend containing funding without renewing a paused query`() {
        val funding = SourceLpFunding(1_000_000, 1_000_000)
        val records = mutableListOf<JointRepairObservation>()
        val capture = JointRepairObservationCapture(SourceLpBudget(funding = funding), ExecutionControl.Never,
            records::add)

        capture.event(1, 1, "query", "opened")

        assertEquals(1, records.size)
        assertTrue(funding.spent > 0)
        assertTrue(funding.paused)
        assertFalse(funding.exhausted)
        assertEquals(0L, funding.availableWork)
    }

    @Test
    fun `spent funding should withhold a capture without charging more work`() {
        val funding = SourceLpFunding(0, 1_000_000)
        val records = mutableListOf<JointRepairObservation>()
        val capture = JointRepairObservationCapture(SourceLpBudget(funding = funding), ExecutionControl.Never,
            records::add)

        capture.event(1, 1, "query", "opened")

        assertTrue(records.isEmpty())
        assertEquals(0L, funding.spent)
        assertEquals(1L, capture.observations()["jointRepairObservationDeclinedFunding"])
    }

    @Test
    fun `large proposals should stay within cumulative capture bounds`() {
        val funding = SourceLpFunding(10_000_000, 10_000_000)
        val records = mutableListOf<JointRepairObservation>()
        val capture = JointRepairObservationCapture(SourceLpBudget(funding = funding), ExecutionControl.Never,
            records::add)
        val centers = List(16_385) { BigFraction.ONE }

        capture.proposal(1, 2, 0, 0, centers.size, centers.size, "stored", centers, centers.size, null,
            ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap()))

        assertTrue(records.isEmpty())
        assertTrue(capture.observations().getValue("jointRepairObservationEntries") <= 16_384)
        assertTrue(capture.observations().getValue("jointRepairObservationBytes") <= 1_048_576)
        assertTrue(funding.allocated <= 1_048_576)
        assertEquals(1L, capture.observations()["jointRepairObservationDropped"])
    }
}
