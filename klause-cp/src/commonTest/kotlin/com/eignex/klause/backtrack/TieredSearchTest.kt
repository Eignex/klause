package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.MostConstrained
import com.eignex.klause.backtrack.selector.Occurrence
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.backtrack.selector.needsConflictFactors
import com.eignex.klause.backtrack.selector.needsPropagationImplied
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.test.fail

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
        val brancher = BacktrackBrancher(
            session = session,
            params = BacktrackParams(variableSelector = tiered, valueSelector = IndomainMin, randomSeed = 0L),
            sink = null,
            nativeConflict = { PropagationResult.Unsat() },
        )
        val context = SearchSession(emptyList())
        session.pinBool(0, true)
        val first = assertIs<SearchDecision.Bool>(assertNotNull(brancher.nextBranch(context)).first())
        val targetVar = if (Lit.variable(first.literal) == 1) 2 else 1
        brancher.onConflict(SearchDecision.Bool(Lit.make(targetVar, true)))
        session.pinBool(targetVar, true)
        val second = assertIs<SearchDecision.Bool>(assertNotNull(brancher.nextBranch(context)).first())
        assertNotEquals(targetVar, Lit.variable(second.literal))

        session.popLast()

        val restored = assertIs<SearchDecision.Bool>(assertNotNull(brancher.nextBranch(context)).first())
        assertEquals(targetVar, Lit.variable(restored.literal))
    }

    @Test
    fun `tiered selector should restore a high-activity integer fallback variable after backtrack`() {
        val session = PropagationSession(
            Problem(1, 3, Array(3) { IntDomain(0, 3) }, emptyArray()),
        )
        val tier = SearchTier(intArrayOf(0), IntArray(0), TierVarSelect.InputOrder, IndomainMin)
        val tiered = TieredVariableSelector(listOf(tier), Vsids())
        val brancher = BacktrackBrancher(
            session = session,
            params = BacktrackParams(variableSelector = tiered, valueSelector = IndomainMin, randomSeed = 0L),
            sink = null,
            nativeConflict = { PropagationResult.Unsat() },
        )
        val context = SearchSession(emptyList())
        session.pinBool(0, true)
        assertNotNull(brancher.nextBranch(context))
        brancher.onConflict(SearchDecision.IntEqual(2, 0))
        session.pinInt(2, 0)
        val second = assertIs<SearchDecision.IntAtMost>(assertNotNull(brancher.nextBranch(context)).first())
        assertNotEquals(2, second.variable)

        session.popLast()

        val restored = assertNotNull(brancher.nextBranch(context)).first()
        val restoredVar = when (restored) {
            is SearchDecision.IntAtMost -> restored.variable
            is SearchDecision.IntAtLeast -> restored.variable
            is SearchDecision.IntEqual -> restored.variable
            else -> fail("expected integer decision, got $restored")
        }
        assertEquals(2, restoredVar)
    }

    @Test
    fun `tiered values should dispatch to the owning tier and fall back elsewhere`() {
        val session = PropagationSession(intColumns(IntDomain(0, 5), IntDomain(0, 5)))
        val tier = SearchTier(IntArray(0), intArrayOf(1), TierVarSelect.InputOrder, IndomainMax)
        val h = TieredValueSelector(listOf(tier), IndomainMin, numBoolVars = 0, numIntVars = 2)
        assertEquals(5, h.values(session, VarRef.IntVar(1), rng).first())
        assertEquals(0, h.values(session, VarRef.IntVar(0), rng).first())
    }

    @Test
    fun `occurrence tier should pick the variable with the most attached constraints`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 9), IntDomain(0, 9)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 9),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.GE, 0),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val tier = SearchTier(IntArray(0), intArrayOf(0, 1, 2), TierVarSelect.Occurrence, IndomainMin)

        assertEquals(VarRef.IntVar(1), TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng))
        assertEquals(VarRef.IntVar(1), Occurrence.pick(session, rng))
        assertFalse(Occurrence.needsConflictFactors())
        assertFalse(Occurrence.needsPropagationImplied())
    }

    @Test
    fun `most constrained tier should break smallest domain ties by constraint count`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 9)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 2),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.LE, 9),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.GE, -1),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val tier = SearchTier(IntArray(0), intArrayOf(0, 1, 2), TierVarSelect.MostConstrained, IndomainMin)

        assertEquals(VarRef.IntVar(1), TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng))
        assertEquals(VarRef.IntVar(1), MostConstrained.pick(session, rng))
        assertFalse(MostConstrained.needsConflictFactors())
        assertFalse(MostConstrained.needsPropagationImplied())
    }

    @Test
    fun `most constrained tier should not fall through when every domain saturates valueCount`() {
        val session = PropagationSession(intColumns(IntDomain(0, 5), IntDomain(Long.MIN_VALUE, Long.MAX_VALUE)))
        val tier = SearchTier(IntArray(0), intArrayOf(1), TierVarSelect.MostConstrained, IndomainMin)

        assertEquals(VarRef.IntVar(1), TieredVariableSelector(listOf(tier), InputOrder).pick(session, rng))
    }

    @Test
    fun `dom wdeg tier should weight conflicting constraints and isolate fresh copies`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            AllDifferent(intArrayOf(1, 2)),
        )
        val projection = PropagationProblem(problem)
        val session = PropagationSession(projection)
        val peer = PropagationSession(projection)
        val tier = SearchTier(IntArray(0), intArrayOf(0, 1, 2), TierVarSelect.DomWdeg, IndomainMin)
        val selector = TieredVariableSelector(listOf(tier), InputOrder)

        assertTrue(selector.needsConflictFactors())
        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
        val conflict = assertIs<PropagationResult.Unsat>(
            problem.propagate(Assumptions(ints = mapOf(1 to 1L, 2 to 1L))),
        )
        assertTrue(1 in conflict.conflictFactors)
        selector.onConflict(VarRef.IntVar(2), conflict)
        session.seed(Assumptions.None)
        selector.onRestart()

        assertEquals(VarRef.IntVar(1), selector.pick(session, rng))
        assertEquals(VarRef.IntVar(0), selector.fresh().pick(peer, rng))
    }

    @Test
    fun `dom wdeg tier should count conflicts received before first pick`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 2)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val tier = SearchTier(IntArray(0), intArrayOf(0, 1), TierVarSelect.DomWdeg, IndomainMin)
        val selector = TieredVariableSelector(listOf(tier), InputOrder)
        selector.onConflict(VarRef.IntVar(1), PropagationResult.Unsat(conflictFactors = intArrayOf(1)))

        assertEquals(VarRef.IntVar(1), selector.pick(session, rng))
        assertEquals(VarRef.IntVar(1), selector.pick(session, rng))
        assertEquals(VarRef.IntVar(0), selector.fresh().pick(session, rng))
    }
}
