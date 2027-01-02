package com.eignex.klause.backtrack.selector

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DomWdegTest {

    @Test
    fun `dom-wdeg should branch a column whose span exceeds a Long`() {
        val problem = intColumns(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE))
        val session = PropagationSession(problem)

        assertEquals(VarRef.IntVar(0), DomWdeg().pick(session, Random(1)))
    }

    @Test
    fun `conflict weights should change selection and survive restart on a shared projection`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0), AllDifferent(intArrayOf(1, 2)),
        )
        val projection = PropagationProblem(problem)
        val session = PropagationSession(projection)
        val peer = PropagationSession(projection)
        val selector = DomWdeg()
        assertEquals(VarRef.IntVar(0), selector.pick(session, Random(1)))
        val conflict = assertIs<PropagationResult.Unsat>(
            problem.propagate(Assumptions(ints = mapOf(1 to 1L, 2 to 1L))),
        )
        assertTrue(1 in conflict.conflictFactors)
        selector.onConflict(VarRef.IntVar(2), conflict)
        session.seed(Assumptions.None)
        selector.onRestart()

        assertEquals(VarRef.IntVar(1), selector.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), selector.fresh().pick(peer, Random(1)))
    }

    @Test
    fun `conflicts received before the first pick should count once toward weighted degree`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 2)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val selector = DomWdeg()
        selector.onConflict(VarRef.IntVar(1), PropagationResult.Unsat(conflictFactors = intArrayOf(1)))

        assertEquals(VarRef.IntVar(1), selector.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(1), selector.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), selector.fresh().pick(session, Random(1)))
    }

    @Test
    fun `cached integer frontier should track raises over a top Boolean and unassign restores`() {
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 9), IntDomain(0, 1)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
            ),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val selector = DomWdeg()
        val rng = Random(1)

        // Initial keys: bool 0 = 2 (score 1.0), bool 1/2 = 1, int 0 = 3 (dom 10, score 0.3), int 1 = 1 (score 0.5).
        // Scanning pulls int 0 into the frontier while bool 0 wins without entering the frontier.
        assertEquals(VarRef.Bool(0), selector.pick(session, rng))
        assertTrue(selector.frontierSize > 0)

        // Raising frontiered int 0 enough to beat bool 0 must pick int 0 from the frontier.
        repeat(20) { selector.onConflict(VarRef.IntVar(0), PropagationResult.Unsat(conflictFactors = intArrayOf(2))) }
        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
        assertTrue(selector.frontierSize > 0)

        // Fixing and unassigning frontiered int 0 must drop and restore it cleanly.
        session.seed(Assumptions(bools = mapOf(0 to true, 1 to true, 2 to true), ints = mapOf(0 to 0L)))
        assertEquals(VarRef.IntVar(1), selector.pick(session, rng))
        session.seed(Assumptions(bools = mapOf(0 to true, 1 to true, 2 to true)))
        selector.onUnassignInt(0)
        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
    }

    @Test
    fun `evicted cold frontier integers should return to the heap and be picked once hotter integers close`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.GE, 0),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val selector = DomWdeg()
        val rng = Random(1)

        // All three integers enter the frontier at key 1, dom 4 (score 0.25).
        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
        val beforeEviction = selector.frontierSize
        assertTrue(beforeEviction > 0)

        // Raise int 0 and int 1 to key 5 (score 1.25), evicting cold int 2 (key 1, key/2 = 0.5 <= 1.25) back to heap.
        repeat(4) {
            selector.onConflict(VarRef.IntVar(0), PropagationResult.Unsat(conflictFactors = intArrayOf(0, 1)))
        }
        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
        assertTrue(selector.frontierSize < beforeEviction)

        session.seed(Assumptions(ints = mapOf(0 to 0L, 1 to 0L)))
        assertEquals(VarRef.IntVar(2), selector.pick(session, rng))

        session.seed(Assumptions(ints = mapOf(0 to 0L, 1 to 0L, 2 to 0L)))
        assertNull(selector.pick(session, rng))
    }

    @Test
    fun `tied Boolean in heap should beat a binary integer cached in the frontier`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            ),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val selector = DomWdeg()
        val rng = Random(1)

        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
        assertTrue(selector.frontierSize > 0)

        selector.onConflict(VarRef.Bool(0), PropagationResult.Unsat(conflictFactors = intArrayOf(0)))
        assertEquals(VarRef.Bool(0), selector.pick(session, rng))
    }

    @Test
    fun `tied lower-slot integer in heap should beat a higher-slot binary integer in the frontier`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val selector = DomWdeg()
        val rng = Random(1)

        assertEquals(VarRef.IntVar(1), selector.pick(session, rng))
        assertTrue(selector.frontierSize > 0)

        selector.onConflict(VarRef.IntVar(0), PropagationResult.Unsat(conflictFactors = intArrayOf(0)))
        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
    }

    @Test
    fun `higher-key larger-domain integer in frontier should beat a tied-score Boolean in heap`() {
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 3)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            ),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val selector = DomWdeg()
        val rng = Random(1)

        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
        assertTrue(selector.frontierSize > 0)
        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
    }

    @Test
    fun `winning open Boolean should update runner-up score and evict cold frontier integers`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
            ),
        )
        val session = PropagationSession(PropagationProblem(problem))
        val selector = DomWdeg()
        val rng = Random(1)

        assertEquals(VarRef.IntVar(0), selector.pick(session, rng))
        val beforeEviction = selector.frontierSize
        assertTrue(beforeEviction > 0)

        repeat(6) { selector.onConflict(VarRef.IntVar(0), PropagationResult.Unsat(conflictFactors = intArrayOf(1))) }
        repeat(5) { selector.onConflict(VarRef.Bool(0), PropagationResult.Unsat(conflictFactors = intArrayOf(0))) }
        assertEquals(VarRef.Bool(0), selector.pick(session, rng))
        assertTrue(selector.frontierSize < beforeEviction)

        session.seed(Assumptions(bools = mapOf(0 to true, 1 to true), ints = mapOf(0 to 0L)))
        assertEquals(VarRef.IntVar(1), selector.pick(session, rng))
    }
}
