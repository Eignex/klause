package com.eignex.klause.propagation.factor.circuit

import com.eignex.klause.factor.ConflictReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult.Implied
import com.eignex.klause.propagation.PropagationResult.Unsat
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.setIntAsDecision
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SubcircuitPropagatorTest {

    @Test
    fun `interrupted reachability should retry a disconnected cut without a fresh domain event`() {
        val n = 128
        val factor = Circuit(IntArray(n) { it }, subcircuit = true)
        val domains = Array(n) { IntDomain(1, n - 1L) }
        domains[n - 1] = IntDomain(1, n - 2L)
        val state = recordingState(intProblem(domains, factor))
        state.currentFactor = 0
        val propagator = state.factorAt(0)
        var polls = 0
        state.finiteWork.cancellation = ExecutionControl { ++polls >= 9 }

        assertFailsWith<FinitePropagationInterrupted> { propagator.propagate(state, 0) }
        state.finiteWork.cancellation = ExecutionControl.Never

        assertFalse(propagator.propagate(state, 0))
    }

    @Test
    fun `sparse successors should avoid probing every claimed target`() {
        val half = 64
        val factor = Circuit(IntArray(2 * half) { it }, subcircuit = true)
        var probes = 0
        val domains = Array<IntDomain>(factor.n) { i ->
            if (i < half) return@Array IntDomain(i.toLong(), i.toLong())
            val first = (i - i % 2).toLong()
            val pair = IntDomain(first, first + 1)
            object : IntDomain by pair {
                override fun contains(value: Long): Boolean {
                    probes++
                    return value in pair
                }
            }
        }
        val state = recordingState(intProblem(domains, factor))

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertTrue(probes < 8 * half, "sparse domain probes = $probes")
    }

    @Test
    fun `an interrupted claim scan should resume without a fresh domain event`() {
        val half = 32
        val factor = Circuit(IntArray(2 * half) { it }, subcircuit = true)
        val domains = Array(factor.n) { i ->
            when {
                i < half -> IntDomain(i.toLong(), i.toLong())
                i == factor.n - 1 -> IntDomain(half - 1L, factor.n - 1L)
                else -> IntDomain(half.toLong(), factor.n - 1L)
            }
        }
        val state = recordingState(intProblem(domains, factor))
        val propagator = state.factorAt(0)
        state.currentFactor = 0
        var polls = 0
        state.finiteWork.cancellation = ExecutionControl { ++polls >= 2 }

        assertFailsWith<FinitePropagationInterrupted> { propagator.propagate(state, 0) }
        assertTrue(half - 1L in state.intDomains.last())
        state.finiteWork.cancellation = ExecutionControl.Never

        assertTrue(propagator.propagate(state, 0))
        assertFalse(half - 1L in state.intDomains.last())
    }

    @Test
    fun `short chains should share the search for mandatory outsiders`() {
        val half = 64
        val factor = Circuit(IntArray(2 * half) { it }, subcircuit = true)
        var probes = 0
        val domains = Array<IntDomain>(factor.n) { i ->
            if (i >= half) {
                val head = (i - half).toLong()
                return@Array intDomainFromSurvivors(longArrayOf(head, (head + 1) % half).sortedArray())
            }
            val tail = (i + half).toLong()
            object : IntDomain by IntDomain(tail, tail) {
                override fun contains(value: Long): Boolean {
                    probes++
                    return value == tail
                }
            }
        }
        val state = recordingState(intProblem(domains, factor))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        for (i in 0 until half) assertFalse(i.toLong() in state.intDomains[i + half])
        assertTrue(probes < 8 * half, "mandatory head probes = $probes")
    }

    @Test
    fun `a chain closure should prefer a root outsider over an earlier decision`() {
        val factor = Circuit(IntArray(6) { it }, subcircuit = true)
        val domains = Array(6) { IntDomain(0, 5) }
        domains[5] = IntDomain(0, 4)
        val state = recordingState(intProblem(domains, factor), level = 1)
        check(state.excludeIntValue(0, 0) && state.setInt(1, 3))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        val edge = setOf(Lit.make(state.atomVarGe(1, 3), false), Lit.make(state.atomVarLe(1, 3), false))
        assertEquals(edge, state.reasonOf(state.holeReasonFor(3, 1))?.toSet())
    }

    @Test
    fun `a fixed incoming edge should exclude interior alternatives and retract with its premise`() {
        val state = rootPropagatedState(problem(5))
        val mark = state.mark()
        assertTrue(state.setIntAsDecision(4, 2))

        assertNull(state.runToFixpoint(allFactors = false))

        assertFalse(2L in state.intDomains[1])
        assertFalse(2L in state.intDomains[2])
        val premises = setOf(Lit.make(state.atomVarGe(4, 2), false), Lit.make(state.atomVarLe(4, 2), false))
        assertEquals(premises, state.reasonOf(state.holeReasonFor(1, 2))?.toSet())
        state.undoTo(mark)
        assertTrue(2L in state.intDomains[1])
        assertTrue(2L in state.intDomains[2])
    }

    @Test
    fun `a premature cycle should cite a mandatory node whose self loop is an interior hole`() {
        val source = problem(5)
        val state = recordingState(source, level = 1)
        assertTrue(state.setInt(0, 1) && state.setInt(1, 0) && state.excludeIntValue(3, 3))
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))

        val premise = state.exclusionLiteral(3, 3, state.undo.size)
        assertTrue(premise in state.factorAt(0).conflictReason(state, 0)!!)
        ConflictReasonOracle.assertEntailed(source, state, 0)
    }

    @Test
    fun `subcircuit deductions should be implied by their reasons once some successors are fixed`() {
        val n = 5
        val problem = intProblem(
            Circuit(succ = IntArray(n) { it }, subcircuit = true),
            *Array(n) { IntDomain(0, n - 1L) },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "subcircuit-deduction") { state ->
                state.setInt(0, 1) &&
                    state.setInt(1, 2) &&
                    state.excludeIntValue(2, 3) &&
                    state.excludeIntValue(2, 4)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "subcircuit-conflict") { state ->
                state.setInt(0, 1) && state.setInt(1, 0) && state.excludeIntValue(2, 2)
            },
        )
    }

    @Test
    fun `a premature subtour should cite only its edges and one node that must join it`() {
        val problem = intProblem(
            Circuit(succ = intArrayOf(0, 1, 2, 3, 4), subcircuit = true),
            *Array(5) { IntDomain(0, 4) },
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMin(0, 1))
        check(state.tightenIntMax(0, 1))
        check(state.tightenIntMin(1, 0))
        check(state.tightenIntMax(1, 0))
        check(state.tightenIntMin(2, 3))
        check(state.tightenIntMin(3, 1))
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))

        val reason = state.factorAt(0).conflictReason(state, 0)!!
        val cited = reason.map { state.atoms.intVar[Lit.variable(it) - problem.numBoolVars] }.toSet()
        assertEquals(setOf(0, 1, 2), cited)
        ConflictReasonOracle.assertEntailed(problem, state, 0, "subcircuit-subtour")
    }

    @Test
    fun `a mandatory node the root cannot reach should cite the arcs out of the reached set`() {
        val problem = problem(4)
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMin(0, 1))
        check(state.tightenIntMax(0, 2))
        check(state.tightenIntMax(1, 2))
        check(state.tightenIntMax(2, 2))
        check(state.tightenIntMax(3, 2))
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))

        val expected = setOf(
            Lit.make(state.atomVarGe(0, 1), false),
            Lit.make(state.atomVarLe(0, 2), false),
            Lit.make(state.atomVarLe(1, 2), false),
            Lit.make(state.atomVarLe(2, 2), false),
            Lit.make(state.atomVarLe(3, 2), false),
        )
        assertEquals(expected, state.factorAt(0).conflictReason(state, 0)?.toSet())
        ConflictReasonOracle.assertEntailed(problem, state, 0, "subcircuit-unreached")
    }

    private fun problem(n: Int, lo: Int = 0, hi: Int = n - 1): Problem {
        val factor = Circuit(succ = IntArray(n) { it }, subcircuit = true)
        return intProblem(factor, *Array(n) { IntDomain(lo.toLong(), hi.toLong()) })
    }

    @Test
    fun `propagation should reject a successor claimed by two included nodes`() {
        val problem = problem(4)
        val result = problem.propagate(Assumptions(ints = mapOf(0 to 2, 1 to 2)))
        assertTrue(result is Unsat, "$result")
    }

    @Test
    fun `propagation should force the closing edge when only one valid target remains`() {
        val factor = Circuit(succ = intArrayOf(0, 1, 2), subcircuit = true)
        val problem = intProblem(factor, IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2))
        val result = problem.propagate(Assumptions(ints = mapOf(0 to 1, 1 to 2)))
        assertTrue(result is Implied, "$result")
        assertEquals(0, result.ints[2], "${result.ints}")
    }

    @Test
    fun `shared subcircuit connectivity work should preserve a peer cut reason across undo`() {
        val projection = PropagationProblem(problem(4))
        val first = PropagationState(projection, Assumptions.None)
        val second = PropagationState(projection, Assumptions.None)
        first.undoLogging = true
        second.undoLogging = true
        val root = first.mark()
        first.currentLevel = 1
        check(first.tightenIntMin(0, 1))
        for (v in 0..3) check(first.tightenIntMax(v, 2))
        assertNotNull(first.runToFixpoint(allFactors = true))
        val reason = assertNotNull(first.factorAt(0).conflictReason(first, 0)).copyOf()
        second.currentLevel = 1
        for (v in 0..3) check(second.excludeIntValue(v, v.toLong()))

        assertNull(second.runToFixpoint(allFactors = true))
        assertContentEquals(reason, first.factorAt(0).conflictReason(first, 0))
        ConflictReasonOracle.assertEntailed(projection.problem, first, 0)
        first.undoTo(root)
        first.currentLevel = 1
        for (v in 0..3) check(first.excludeIntValue(v, v.toLong()))
        assertNull(first.runToFixpoint(allFactors = true))
    }
}
