package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class TieredSearchTest {

    private val rng = Random(1)

    @Test
    fun `earlier tiers should win over later tiers`() {
        val session = PropagationSession(intColumns(IntDomain(0, 2), IntDomain(0, 2)))
        val first = SearchTier(IntArray(0), intArrayOf(1), TierVarSelect.InputOrder, IndomainMin)
        val second = SearchTier(IntArray(0), intArrayOf(0), TierVarSelect.InputOrder, IndomainMin)
        val h = TieredVariableSelector(listOf(first, second), InputOrder)
        assertEquals(VarRef.IntVar(1), h.pick(session, rng))
        session.pinInt(1, 0)
        assertEquals(VarRef.IntVar(0), h.pick(session, rng))
        session.pinInt(0, 0)
        assertNull(h.pick(session, rng))
    }

    @Test
    fun `max regret tier should pick the earliest variable with the widest gap above its minimum`() {
        val gapped = IntDomain(0, 3).excludeValue(1).excludeValue(2)
        val session = PropagationSession(intColumns(IntDomain(0, 9), gapped, gapped))
        val tier = SearchTier(IntArray(0), intArrayOf(0, 1, 2), TierVarSelect.MaxRegret, IndomainMin)

        val picked = TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng)

        assertEquals(VarRef.IntVar(1), picked)
    }

    @Test
    fun `smallest lower bound tier should pick a variable whose minimum is Long MIN_VALUE`() {
        val session = PropagationSession(
            Problem(1, 2, arrayOf(IntDomain(-10, 5), IntDomain(Long.MIN_VALUE, 0)), emptyArray()),
        )
        val tier = SearchTier(intArrayOf(0), intArrayOf(0, 1), TierVarSelect.SmallestLowerBound, IndomainMin)

        val picked = TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng)

        assertEquals(VarRef.IntVar(1), picked)
    }

    @Test
    fun `max regret tier should pick a variable whose gap exceeds signed 64-bit range`() {
        val smallGap = intDomainFromSurvivors(longArrayOf(0L, 10L))
        val wideGap = intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, 1L))
        val session = PropagationSession(intColumns(smallGap, wideGap))
        val tier = SearchTier(IntArray(0), intArrayOf(0, 1), TierVarSelect.MaxRegret, IndomainMin)

        val picked = TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng)

        assertEquals(VarRef.IntVar(1), picked)
    }

    @Test
    fun `smallest lower bound tier should not fall through on Long MIN_VALUE`() {
        val session = PropagationSession(intColumns(IntDomain(0, 5), IntDomain(Long.MIN_VALUE, 0)))
        val tier = SearchTier(IntArray(0), intArrayOf(1), TierVarSelect.SmallestLowerBound, IndomainMin)

        val picked = TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng)

        assertEquals(VarRef.IntVar(1), picked)
    }

    @Test
    fun `smallest domain tier should not fall through when every domain saturates valueCount`() {
        val session = PropagationSession(intColumns(IntDomain(0, 5), IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)))
        val tier = SearchTier(IntArray(0), intArrayOf(1), TierVarSelect.SmallestDomain, IndomainMin)

        val picked = TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng)

        assertEquals(VarRef.IntVar(1), picked)
    }

    @Test
    fun `tiered selector should restore a high-activity fallback variable to the heap after backtrack`() {
        val session = PropagationSession(Problem(5, 0, emptyArray(), emptyArray()))
        val tier = SearchTier(intArrayOf(0), IntArray(0), TierVarSelect.InputOrder, IndomainMin)
        val tiered = TieredVariableSelector(listOf(tier), Vsids())
        assertTrue(tiered.tracksUnassign)
        BacktrackBrancher(
            session = session,
            params = BacktrackParams(variableSelector = tiered, valueSelector = IndomainMin, randomSeed = 0L),
            sink = null,
        )
        session.pinBool(0, true)
        val first = assertNotNull(tiered.pick(session, rng))
        val target = VarRef.Bool(if (first == VarRef.Bool(1)) 2 else 1)
        tiered.onConflict(target, PropagationResult.Unsat())
        session.pinBool(target.varId, true)
        val second = assertNotNull(tiered.pick(session, rng))
        assertNotEquals(target, second)

        session.popLast()

        assertEquals(target, tiered.pick(session, rng))
    }

    @Test
    fun `tiered selector should restore a high-activity integer fallback variable after backtrack`() {
        val session = PropagationSession(
            Problem(1, 3, Array(3) { IntDomain(0, 3) }, emptyArray()),
        )
        val tier = SearchTier(intArrayOf(0), IntArray(0), TierVarSelect.InputOrder, IndomainMin)
        val tiered = TieredVariableSelector(listOf(tier), Vsids())
        BacktrackBrancher(
            session = session,
            params = BacktrackParams(variableSelector = tiered, valueSelector = IndomainMin, randomSeed = 0L),
            sink = null,
        )
        session.pinBool(0, true)
        assertNotNull(tiered.pick(session, rng))
        tiered.onConflict(VarRef.IntVar(2), PropagationResult.Unsat())
        session.pinInt(2, 0)
        assertNotEquals(VarRef.IntVar(2), tiered.pick(session, rng))

        session.popLast()

        assertEquals(VarRef.IntVar(2), tiered.pick(session, rng))
    }

    @Test
    fun `tiered values should dispatch to the owning tier and fall back elsewhere`() {
        val session = PropagationSession(intColumns(IntDomain(0, 5), IntDomain(0, 5)))
        val tier = SearchTier(IntArray(0), intArrayOf(1), TierVarSelect.InputOrder, IndomainMax)
        val h = TieredValueSelector(listOf(tier), IndomainMin, numBoolVars = 0, numIntVars = 2)
        assertEquals(5, h.values(session, VarRef.IntVar(1), rng).first())
        assertEquals(0, h.values(session, VarRef.IntVar(0), rng).first())
    }
}
