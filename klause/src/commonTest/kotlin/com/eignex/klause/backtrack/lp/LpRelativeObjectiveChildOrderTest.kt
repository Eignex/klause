package com.eignex.klause.backtrack.lp

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpRelativeObjectiveChildOrderTest {
    @Test
    fun `one possible competitor leaves relative child order disabled`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L, 3L))

        assertFalse(LpRelativeObjectiveChildOrder.supports(objective))
    }

    @Test
    fun `two possible competitors admit relative child order`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, -3L, 3L))

        assertTrue(LpRelativeObjectiveChildOrder.supports(objective))
    }

    @Test
    fun `relative child advice charges both committed orders equally`() {
        val split = LiveSplit()
        for (apply in listOf(false, true)) {
            var work = 0L
            val events = ArrayList<String>()
            val hints = split.hints(apply, events::add) { work += it }

            val ordered = split.order(hints)
            var ownerReads = 0
            val receipt = assertNotNull(hints.chargedRelativeChildReceipt(ExecutionControl.Never) {
                ownerReads++
                split.owner
            })
            receipt(ordered.first())
            receipt(ordered.first())

            assertEquals(2, ordered.size)
            assertEquals(1, ownerReads)
            assertSame(split.alternatives[if (apply) 1 else 0], ordered[0])
            assertSame(split.alternatives[if (apply) 0 else 1], ordered[1])
            assertEquals(6L, work)
            val committed = if (apply) "RELATIVE_CHILD_APPLIED" else "RELATIVE_CHILD_WITHHELD"
            assertEquals(listOf("RELATIVE_CHILD_CHECK", "RELATIVE_CHILD_PROPOSED", committed), events)
        }
    }

    @Test
    fun `interrupted relative comparison keeps ordinary child order`() {
        val split = LiveSplit()
        var work = 0L
        val events = ArrayList<String>()
        val hints = split.hints(true, events::add) { work += it }

        val ordered = split.order(hints, ExecutionControl { work > 0L })
        val receipt = assertNotNull(hints.chargedRelativeChildReceipt(ExecutionControl.Never) { split.owner })
        receipt(ordered.first())

        assertSame(split.alternatives, ordered)
        assertEquals(2L, work)
        assertEquals(listOf("RELATIVE_CHILD_CHECK"), events)
    }

    @Test
    fun `a different lp owner discards a pending relative child order`() {
        val split = LiveSplit()
        val other = LiveSplit()
        val events = ArrayList<String>()
        val hints = split.hints(true, events::add) {}
        val ordered = split.order(hints)

        val receipt = assertNotNull(hints.chargedRelativeChildReceipt(ExecutionControl.Never) { other.owner })
        receipt(ordered.first())

        assertEquals(listOf("RELATIVE_CHILD_CHECK", "RELATIVE_CHILD_PROPOSED"), events)
    }

    private class LiveSplit {
        private val objective = LinearObjective(intCoefficients = longArrayOf(1L, -3L, 3L))
        private val problem = Problem(0, 3, Array(3) { IntDomain(2, 3) }, emptyArray())
        private val session = PropagationSession(problem)
        private val assembled = CpToLpRelaxation(problem, objective).build(session)
        private val trail = LpBoundTrail(assertNotNull(assembled.model.authoritativeModel()))
        private val relaxation = assembled.withModel(assertNotNull(trail.state.ownerWorkingModel()))
        val owner = assertNotNull(relaxation.model.exactState)
        val alternatives = listOf(SearchDecision.IntAtMost(0, 2), SearchDecision.IntAtLeast(0, 3))

        fun hints(apply: Boolean, observe: (String) -> Unit, charge: (Long) -> Unit): LpHints {
            val hints = LpHints(3, 0, applyAdvice = apply, observe = observe, charge = charge,
                finiteChildOrderAllowance = { true })
            hints.beginNode(0, 100.0)
            hints.record(relaxation, doubleArrayOf(2.75, 2.25, 2.5), DoubleArray(relaxation.model.m))
            hints.recordObjective(relaxation, 10.0)
            return hints
        }

        fun order(hints: LpHints, cancelled: ExecutionControl = ExecutionControl.Never): List<SearchDecision> =
            hints.orderRelativeChild(VarRef.IntVar(0), alternatives, session, objective, cancelled) { owner }
    }
}
