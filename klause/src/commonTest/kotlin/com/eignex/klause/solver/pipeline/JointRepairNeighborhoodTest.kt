package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.premise
import com.eignex.klause.solver.neighborhood.JointRepairNeighborhood
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class JointRepairNeighborhoodTest {
    @Test
    fun `initial repair should leave integer backed real columns outside the source complement`() {
        val columns = (0..2).map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val source = SourceProofContext(SourceScope(SourceRevision("backings", "exact")), columns.toSet(), emptyMap())
        val repair = assertNotNull(JointRepairNeighborhood.prepare(source, 3, 0, ExecutionControl.Never,
            sourceIntegers = intArrayOf(0, 2)))

        val condition = repair.propose(List(3) { BigFraction.ONE }, booleanArrayOf(), 1, 0,
            BigFraction.ONE, null)

        assertEquals(mapOf(0 to BigFraction.ONE, 2 to BigFraction.ONE), condition.lower)
        assertEquals(condition.lower, condition.upper)
    }

    @Test
    fun `integer backed real bridges should connect source inputs without consuming their quota`() {
        val columns = (0..2).map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val source = SourceProofContext(SourceScope(SourceRevision("backing-bridge", "exact")), columns.toSet(),
            mapOf("left" to premise(1L, columns[0] to 1L, columns[1] to 1L),
                "right" to premise(1L, columns[1] to 1L, columns[2] to 1L)))
        val repair = assertNotNull(JointRepairNeighborhood.prepare(source, 3, 0, ExecutionControl.Never,
            sourceIntegers = intArrayOf(0, 2)))

        val condition = repair.propose(List(3) { BigFraction.ZERO }, booleanArrayOf(), 2, 1,
            BigFraction.ONE, null)

        assertEquals(emptyMap(), condition.lower)
        assertEquals(2L, repair.selectedIntegers)
    }

    @Test
    fun `fractional integer backed reals should not displace source input seeds`() {
        val columns = (0..3).map { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val source = SourceProofContext(SourceScope(SourceRevision("backing-seeds", "exact")),
            columns.toSet(), emptyMap())
        val repair = assertNotNull(JointRepairNeighborhood.prepare(source, 4, 0, ExecutionControl.Never,
            sourceIntegers = intArrayOf(0, 2, 3)))
        repair.guide(mapOf(columns[0] to 0.25, columns[1] to 0.5))

        val condition = repair.propose(List(4) { BigFraction.ZERO }, booleanArrayOf(), 2, 1,
            BigFraction.ONE, null)

        assertEquals(mapOf(2 to BigFraction.ZERO, 3 to BigFraction.ZERO), condition.lower)
    }

    @Test
    fun `an integer indicator should connect its trigger with the guarded residual`() {
        val trigger = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val source = SourceProofContext(SourceScope(SourceRevision("indicator", "exact")), setOf(trigger, x, real),
            mapOf("guarded" to premise(1L, x to 1L, real to 1L, pins = mapOf(trigger to BigFraction.ZERO))))
        val repair = assertNotNull(JointRepairNeighborhood.prepare(source, 2, 1, ExecutionControl.Never))

        val condition = repair.propose(List(3) { BigFraction.ZERO }, booleanArrayOf(), 2, 1,
            BigFraction.ONE, null)

        assertEquals(emptyMap(), condition.lower)
        assertEquals(emptyMap(), condition.upper)
    }

    @Test
    fun `repair should free related integers through a real bridge and retain unrelated pins`() {
        val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
        val y = SourceCoordinate(SourceCoordinate.Kind.Integer, 2)
        val z = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val source = SourceProofContext(SourceScope(SourceRevision("bridge", "exact")), setOf(x, y, z, real),
            mapOf("x-real" to premise(1L, x to 1L, real to 1L),
                "real-y" to premise(1L, real to 1L, y to 1L)))
        val repair = assertNotNull(JointRepairNeighborhood.prepare(source, 3, 1, ExecutionControl.Never))
        repair.guide(mapOf(y to 0.5, x to 1.0, z to 2.0, real to 0.5))

        val condition = repair.propose(List(4) { BigFraction.ZERO }, booleanArrayOf(), 2, 1,
            BigFraction.ONE, BigFraction.ONE)

        assertEquals(mapOf(0 to BigFraction.ZERO), condition.lower)
        assertEquals(condition.lower, condition.upper)
        assertEquals(BigFraction.ONE, condition.cutoff)
        assertEquals(2L, repair.selectedIntegers)
    }

    @Test
    fun `initial rounding should pin all integer centers and leave continuous coordinates free`() {
        val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val source = SourceProofContext(SourceScope(SourceRevision("rounding", "exact")), setOf(x, real), emptyMap())
        val repair = assertNotNull(JointRepairNeighborhood.prepare(source, 1, 1, ExecutionControl.Never))

        val condition = repair.propose(listOf(BigFraction.ONE, BigFraction.ZERO), booleanArrayOf(true),
            1, 0, BigFraction.ONE, null)

        assertEquals(mapOf(0 to BigFraction.ONE), condition.lower)
        assertEquals(condition.lower, condition.upper)
        assertEquals(mapOf(0 to true), condition.bools)
    }

    @Test
    fun `cancelled connectivity preparation should withhold a partial index`() {
        val source = SourceProofContext(SourceScope(SourceRevision("cancelled", "exact")), emptySet(),
            mapOf("empty" to premise(0L)))

        assertNull(JointRepairNeighborhood.prepare(source, 0, 0, ExecutionControl { true }))
    }
}
