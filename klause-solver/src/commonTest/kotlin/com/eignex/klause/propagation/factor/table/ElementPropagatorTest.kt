package com.eignex.klause.propagation.factor.table

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.factor.ConflictReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.table.Element
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ElementPropagatorTest {
    @Test
    fun `disjoint pairs should support the result without retrying every earlier cell`() {
        val count = 128
        val cells = LongArray(count) { it + 2L }
        val problem = intProblem(
            Element(0, 1, cells, true, 0),
            IntDomain(0, count - 1L), IntDomain(0, 2L * count - 1),
            *Array(count) { IntDomain(2L * it, 2L * it + 1) },
        )
        val state = PropagationState(problem, Assumptions.None)
        var probes = 0
        for (cell in cells) {
            val domain = state.intDomains[cell.toInt()]
            state.intDomains[cell.toInt()] = object : IntDomain by domain {
                override fun contains(value: Long): Boolean {
                    probes++
                    return value in domain
                }
            }
        }

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(IntDomain(0, 2L * count - 1), state.intDomains[1])
        assertTrue(probes < count * 4)
    }

    @Test
    fun `result wakes should spend work in proportion to selectable positions`() {
        val count = 256
        val cells = LongArray(count) { it + 2L }
        val state = rootPropagatedState(
            intProblem(
                Element(0, 1, cells, true, 0),
                IntDomain(0, count - 1L), IntDomain(0, 10), *Array(count) { IntDomain(0, 10) },
            ),
        )
        check(state.tightenIntMin(1, 1))
        val before = state.work
        assertNull(state.runToFixpoint(allFactors = false))
        val dense = state.work - before
        check(state.tightenIntMin(0, count - 2L))
        check(state.runToFixpoint(allFactors = false) == null)

        check(state.tightenIntMin(1, 2))
        val narrowed = state.work
        assertNull(state.runToFixpoint(allFactors = false))

        assertTrue(state.work - narrowed < dense / 4)
    }

    @Test
    fun `an interrupted support scan should retry the consumed cell wake after backtracking`() {
        val problem = intProblem(
            Element(0, 1, longArrayOf(2, 3), true, 0),
            IntDomain(0, 1), IntDomain(0, 255), IntDomain(0, 255), IntDomain(128, 255),
        )
        val state = rootPropagatedState(problem)
        val root = state.mark()
        check(state.setInt(0, 1))
        check(state.runToFixpoint(allFactors = false) == null)
        state.undoTo(root)
        check(state.tightenIntMax(2, 63))
        var polls = 0

        assertNull(state.runToFixpoint(allFactors = false, cancellation = ExecutionControl { ++polls >= 2 }))
        assertTrue(state.runCancelled)
        state.runCancelled = false
        assertNull(state.runToFixpoint(allFactors = false, initialFactor = 0))

        assertTrue(63L in state.intDomains[1])
        assertTrue(64L !in state.intDomains[1])
        assertTrue(128L in state.intDomains[1])
    }

    @Test
    fun `intersection should find support in the last run at the signed limit`() {
        val end = Long.MAX_VALUE
        val runs = intDomainFromSurvivors(longArrayOf(0, 1, end - 1, end))
        val cells = intDomainFromSurvivors(longArrayOf(end - 6, end - 5, end - 3, end - 2, end))

        assertTrue(elementDomainsIntersect(runs, cells))
        assertTrue(!elementDomainsIntersect(runs, cells.excludeValue(end)))
    }

    @Test
    fun `a shorter variable array should ignore positions of the preceding element`() {
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 0), IntDomain(1, 1),
                IntDomain(2, 2), IntDomain(5, 6), IntDomain(0, 2),
            ),
            Element(0, 1, longArrayOf(2, 3, 4), true, 0),
            Element(5, 6, longArrayOf(2, 4), true, 5),
        )
        val state = PropagationState(problem, Assumptions.None)
        check(state.factorAt(0).propagate(state, 0))

        assertTrue(state.factorAt(1).propagate(state, 1))
        assertTrue(1L !in state.intDomains[6])
        assertTrue(1L in state.intDomains[1])
    }

    @Test
    fun `a repeated cell should still wake the element after its first position is removed`() {
        val problem = intProblem(
            Element(0, 1, longArrayOf(2, 3, 2), true, 0),
            IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 0),
        )
        val state = rootPropagatedState(problem)
        check(state.tightenIntMin(0, 1))
        check(state.runToFixpoint(allFactors = false) == null)

        assertTrue(state.tightenIntMax(2, 1))
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(1L, state.intDomains[1].max)
    }

    @Test
    fun `result and selected cell should retain separate reasons when both lose values`() {
        val problem = intProblem(
            Element(0, 1, longArrayOf(2), true, 0),
            IntDomain(0, 0), IntDomain(0, 4), IntDomain(0, 4),
        )

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "element mutual exclusions") { state ->
            state.excludeIntValue(2, 1) && state.excludeIntValue(2, 2) && state.excludeIntValue(1, 3)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `selected-cell exclusions should retain the index premise when another cell aliases the result`() {
        val problem = intProblem(
            Element(0, 1, longArrayOf(1, 2), true, 0),
            IntDomain(0, 1), IntDomain(0, 4), IntDomain(0, 4),
        )

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "element selected cell alias") { state ->
            state.tightenIntMin(0, 1) && state.excludeIntValue(1, 1) && state.excludeIntValue(1, 3)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `selected-cell holes should retract before a sibling selects an excluded value`() {
        val problem = intProblem(
            Element(0, 1, longArrayOf(2), true, 0),
            IntDomain(0, 0), IntDomain(0, 4), IntDomain(0, 4),
        )
        val state = rootPropagatedState(problem)
        val mark = state.mark()
        state.currentLevel = 1
        assertTrue(state.excludeIntValue(1, 1) && state.excludeIntValue(1, 3))
        assertNull(state.runToFixpoint(allFactors = false))
        state.undoTo(mark)

        state.currentLevel = 1
        assertTrue(state.tightenIntMin(1, 1) && state.tightenIntMax(1, 1))
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(1L, state.intDomains[2].min)
        assertEquals(1L, state.intDomains[2].max)
    }

    @Test
    fun `selection range should extend past the signed integer index offset`() {
        val offset = Int.MAX_VALUE.toLong()
        for (variables in listOf(false, true)) {
            val source = intProblem(
                Element(
                    0,
                    1,
                    if (variables) longArrayOf(2, 3) else longArrayOf(4, 9),
                    variables,
                    Int.MAX_VALUE,
                ),
                IntDomain(offset, offset + 1),
                IntDomain(9, 9),
                IntDomain(4, 4),
                IntDomain(9, 9),
            )
            val state = PropagationState(source, Assumptions.None)

            assertTrue(source.propagators[0].propagate(state, 0))

            assertEquals(offset + 1, state.intDomains[0].min)
            assertEquals(offset + 1, state.intDomains[0].max)
        }
    }

    @Test
    fun `removed constants should exclude their high offset positions`() {
        val offset = Int.MAX_VALUE.toLong()
        val source = intProblem(
            Element(0, 1, longArrayOf(4, 9), false, Int.MAX_VALUE),
            IntDomain(offset, offset + 1), IntDomain(4, 9),
        )
        val state = PropagationState(source, Assumptions.None)
        val propagator = source.propagators[0]
        assertTrue(propagator.propagate(state, 0))

        assertTrue(state.tightenIntMax(1, 4))
        assertTrue(propagator.propagate(state, 0))

        assertEquals(offset, state.intDomains[0].min)
        assertEquals(offset, state.intDomains[0].max)
    }

    private fun enumerate(problem: Problem, seed: Long): HashSet<List<Int>> = BacktrackSolver(problem.bake())
        .enumerate(BacktrackParams(randomSeed = seed, variableSelector = Vsids()))
        .take(100_000)
        .map { it.ints.map { v -> v.toInt() } }
        .toHashSet()

    @Test
    fun `const-array element narrowing should wake a bounds-subscribed linear summing its results`() {
        // The sum cap only wakes on bound events, so a narrowing that omits them emits r1 + r2 > 60 leaves.
        val arr = longArrayOf(50, 10)
        val problem = intProblem(
            arrayOf(IntDomain(1, 2), IntDomain(1, 2), IntDomain(0, 100), IntDomain(0, 100)),
            Element(idx = 0, result = 2, arr = arr, arrIsVars = false, indexOffset = 1),
            Element(idx = 1, result = 3, arr = arr, arrIsVars = false, indexOffset = 1),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 60),
        )
        val brute = HashSet<List<Int>>()
        for (i1 in 1..2) {
            for (i2 in 1..2) {
                val r1 = arr[i1 - 1].toInt()
                val r2 = arr[i2 - 1].toInt()
                if (r1 + r2 <= 60) brute.add(listOf(i1, i2, r1, r2))
            }
        }
        assertEquals(brute, enumerate(problem, 1L))
    }

    @Test
    fun `constant-array element deductions should be implied by their reasons under carved holes`() {
        val problem = intProblem(
            Element(idx = 0, result = 1, arr = longArrayOf(0, 2, 4, 2), arrIsVars = false, indexOffset = 0),
            IntDomain(0, 3), IntDomain(0, 4),
        )

        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "carved result") { state ->
            state.excludeIntValue(1, 2) && state.tightenIntMin(0, 1)
        }
        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "unsupported result") { state ->
            state.excludeIntValue(1, 0) && state.tightenIntMax(0, 0)
        }

        assertEquals(Outcome.DEDUCTION, deduction)
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `a constant-array element should prune a result value citing only the positions that held it`() {
        val problem = intProblem(
            Element(idx = 0, result = 1, arr = longArrayOf(6, 5, 6, 5, 6, 6), arrIsVars = false, indexOffset = 0),
            IntDomain(0, 5), IntDomain(5, 6),
        )
        val state = recordingState(problem, level = 1)
        check(state.excludeIntValue(0, 1L) && state.excludeIntValue(0, 3L) && state.excludeIntValue(0, 4L))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.intMinAntecedents[1])
        assertEquals(setOf(Triple(0, AtomKind.EQ, 1L), Triple(0, AtomKind.EQ, 3L)), cited.toSet())
    }

    @Test
    fun `a constant-array result bound should cite the positions below it not the crossed holes`() {
        val problem = intProblem(
            Element(idx = 0, result = 1, arr = longArrayOf(1, 2, 3, 4), arrIsVars = false, indexOffset = 0),
            IntDomain(0, 3), IntDomain(1, 4),
        )
        val state = recordingState(problem, level = 1)
        check(state.excludeIntValue(1, 2L) && state.tightenIntMin(0, 1L))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        assertEquals(3L, state.intDomains[1].min)
        assertEquals(
            listOf(Lit.make(state.atomVarGe(0, 2), false)),
            state.reasonOf(state.intMinAntecedents[1])?.toList(),
        )
    }

    @Test
    fun `a variable-array element should drop a position citing only how its cell misses the result`() {
        val problem = intProblem(
            Element(idx = 0, result = 1, arr = longArrayOf(2, 3, 4), arrIsVars = true, indexOffset = 0),
            IntDomain(0, 2), IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9),
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(1, 3) && state.tightenIntMin(3, 5) && state.excludeIntValue(4, 7))
        check(state.tightenIntMin(2, 1))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.holeReasonFor(0, 1L))
        assertEquals(setOf(Triple(1, AtomKind.LE, 3L), Triple(3, AtomKind.GE, 5L)), cited.toSet())
    }

    @Test
    fun `variable-array element reasons should cover selection and support filtering`() {
        val problem = intProblem(
            Element(idx = 0, result = 1, arr = longArrayOf(2, 3, 4), arrIsVars = true, indexOffset = 0),
            *Array(5) { if (it == 0) IntDomain(0, 2) else IntDomain(0, 3) },
        )
        for ((supported, expected) in listOf(true to Outcome.DEDUCTION, false to Outcome.CONFLICT)) {
            val selection = PropagationReasonOracle.assertReasonsImply(problem, "selection $supported") { state ->
                state.setInt(0, 1) && state.setInt(3, 2) && (supported || state.setInt(1, 3))
            }
            val support = PropagationReasonOracle.assertReasonsImply(problem, "support $supported") { state ->
                state.setInt(1, 2) && state.setInt(2, 3) && state.setInt(3, if (supported) 2 else 3) &&
                    state.setInt(4, 3)
            }

            assertEquals(expected, selection)
            assertEquals(expected, support)
        }
    }

    @Test
    fun `variable-array lazy result explanation should stay sound under historical bounds and later carves`() {
        val element = Element(idx = 0, result = 1, arr = longArrayOf(2, 3, 4, 5), arrIsVars = true, indexOffset = 0)
        val problem = intProblem(
            element,
            IntDomain(0, 3).excludeValue(2),
            IntDomain(0, 4),
            IntDomain(0, 4),
            IntDomain(0, 4),
            IntDomain(0, 4),
            IntDomain(0, 4),
        )
        val state = recordingState(problem, level = 1)
        // Index leaves 0 (bound) and keeps 1 and 3 live; root hole at 2 needs no premise.
        check(state.tightenIntMin(0, 1L))
        // Live cells 3 (pos 1) and 5 (pos 3) both lack 0 (below min), 2 (interior hole), and 4 (above max).
        check(state.tightenIntMin(3, 1L) && state.excludeIntValue(3, 2L) && state.tightenIntMax(3, 3L))
        check(state.tightenIntMin(5, 1L) && state.excludeIntValue(5, 2L) && state.tightenIntMax(5, 3L))
        val atDeduction = Array(problem.numIntVars) { state.intDomains[it] }
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))
        val minLazy = state.intMinAntecedents[1]!!
        val maxLazy = state.intMaxAntecedents[1]!!
        val holeLazy = state.holeReasonFor(1, 2L)

        // Mutate idx and live cells after the deduction boundary before materializing the lazy reasons.
        state.currentLevel = 2
        check(state.excludeIntValue(0, 1L))
        check(state.tightenIntMin(3, 3L) && state.tightenIntMax(5, 1L))

        assertHistoricalReasonSound(problem, state, element, atDeduction, state.reasonOf(minLazy)!!, longArrayOf(0L))
        assertHistoricalReasonSound(problem, state, element, atDeduction, state.reasonOf(maxLazy)!!, longArrayOf(4L))
        assertHistoricalReasonSound(problem, state, element, atDeduction, state.reasonOf(holeLazy)!!, longArrayOf(2L))
    }

    @Test
    fun `variable-array lazy result explanation should stay sound with aliased cells and index interior holes`() {
        val element = Element(idx = 0, result = 1, arr = longArrayOf(2, 3, 2, 3), arrIsVars = true, indexOffset = 0)
        val problem = intProblem(
            element,
            IntDomain(0, 3),
            IntDomain(0, 4),
            IntDomain(0, 4).excludeValue(2),
            IntDomain(0, 4),
        )
        val state = recordingState(problem, level = 1)
        // Carve index 1 and 3 so only positions 0 and 2 (both aliasing cell 2) stay live.
        check(state.excludeIntValue(0, 1L) && state.tightenIntMax(0, 2L))
        // Cell 2 loses 0 (bound), 2 (root hole), and 3 (interior hole).
        check(state.tightenIntMin(2, 1L) && state.excludeIntValue(2, 3L))
        val atDeduction = Array(problem.numIntVars) { state.intDomains[it] }
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))
        val minLazy = state.intMinAntecedents[1]!!
        val holeLazy = state.holeReasonFor(1, 3L)

        // Narrow index further after the deduction boundary before explaining.
        state.currentLevel = 2
        check(state.tightenIntMax(0, 0L))

        assertHistoricalReasonSound(problem, state, element, atDeduction, state.reasonOf(minLazy)!!, longArrayOf(0L))
        assertHistoricalReasonSound(
            problem,
            state,
            element,
            atDeduction,
            state.reasonOf(holeLazy)!!,
            longArrayOf(2L, 3L),
        )
    }

    @Test
    fun `variable-array fixed index should tighten selected cell bounds with sound historical reasons`() {
        val element = Element(idx = 0, result = 1, arr = longArrayOf(2, 3), arrIsVars = true, indexOffset = 0)
        val problem = intProblem(
            element,
            IntDomain(0, 1),
            IntDomain(0, 100),
            IntDomain(0, 100),
            IntDomain(0, 100),
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 0L))
        check(state.tightenIntMin(1, 40L) && state.tightenIntMax(1, 45L))
        val atDeduction = Array(problem.numIntVars) { state.intDomains[it] }
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))
        val minLazy = state.intMinAntecedents[2]!!
        val maxLazy = state.intMaxAntecedents[2]!!

        assertEquals(40L, state.intDomains[2].min)
        assertEquals(45L, state.intDomains[2].max)
        state.currentLevel = 2
        check(state.tightenIntMin(1, 42L) && state.tightenIntMax(1, 43L))

        val minReason = state.reasonOf(minLazy)!!
        val maxReason = state.reasonOf(maxLazy)!!
        for (reason in listOf(minReason, maxReason)) {
            assertFalsifiedAt(atDeduction, problem, state, reason)
        }
        val belowWitness = Sample(BooleanArray(0), longArrayOf(0L, 39L, 39L, 50L))
        assertTrue(minReason.any { lit -> ConflictReasonOracle.litTrueUnder(problem, state, lit, belowWitness) })
        val aboveWitness = Sample(BooleanArray(0), longArrayOf(0L, 46L, 46L, 50L))
        assertTrue(maxReason.any { lit -> ConflictReasonOracle.litTrueUnder(problem, state, lit, aboveWitness) })
    }

    @Test
    fun `variable-array lazy disjointness reason should ignore holes carved after deduction`() {
        val element = Element(idx = 0, result = 1, arr = longArrayOf(2, 3), arrIsVars = true, indexOffset = 0)
        val problem = intProblem(
            element,
            IntDomain(0, 1),
            IntDomain(0, 4),
            IntDomain(0, 4),
            IntDomain(0, 4),
        )
        val state = recordingState(problem, level = 1)
        // Cell 2 is {0, 2, 4} and result is {1, 3}, so position 0 is excluded by disjointness.
        check(state.excludeIntValue(2, 1L) && state.excludeIntValue(2, 3L))
        check(state.tightenIntMin(1, 1L) && state.tightenIntMax(1, 3L) && state.excludeIntValue(1, 2L))
        val atDeduction = Array(problem.numIntVars) { state.intDomains[it] }
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))
        val idxLazy = state.intMinAntecedents[0]!!

        // Carve 2 from cell 2 at a deeper level before materializing the disjointness reason.
        state.currentLevel = 2
        check(state.excludeIntValue(2, 2L))

        val reason = state.reasonOf(idxLazy)!!
        assertFalsifiedAt(atDeduction, problem, state, reason)
        val overlapAt2 = Sample(BooleanArray(0), longArrayOf(0L, 2L, 2L, 1L))
        assertTrue(reason.any { lit -> ConflictReasonOracle.litTrueUnder(problem, state, lit, overlapAt2) })
    }

    // Every cited literal must already be falsified by the domains that held at the deduction boundary.
    private fun assertFalsifiedAt(
        atDeduction: Array<IntDomain>,
        problem: Problem,
        state: PropagationState,
        reason: IntArray,
    ) {
        for (lit in reason) {
            val atom = Lit.variable(lit) - problem.numBoolVars
            val v = state.atoms.intVar[atom]
            val threshold = state.atoms.threshold[atom]
            val positive = Lit.isPositive(lit)
            val d = atDeduction[v]
            val falsified = when (state.atoms.kind[atom]) {
                AtomKind.GE -> if (positive) d.max < threshold else d.min >= threshold
                AtomKind.LE -> if (positive) d.min > threshold else d.max <= threshold
                AtomKind.EQ -> if (positive) threshold !in d else d.min == threshold && d.max == threshold
            }
            assertTrue(falsified, "literal $lit was not falsified at the deduction boundary")
        }
    }

    private fun assertHistoricalReasonSound(
        problem: Problem,
        state: PropagationState,
        element: Element,
        atDeduction: Array<IntDomain>,
        reason: IntArray,
        excludedResults: LongArray,
    ) {
        assertFalsifiedAt(atDeduction, problem, state, reason)
        // One representative assignment per root index position and excluded value: all other variables sit inside
        // atDeduction so only literals ruling out idx = iv or arr[pos] = excludedResult can satisfy the clause.
        val idxRoot = state.rootDomains[element.idx]
        for (excludedResult in excludedResults) {
            for (pos in element.arr.indices) {
                val iv = element.indexOffset + pos.toLong()
                if (iv !in idxRoot) continue
                val cell = element.arr[pos].toInt()
                if (excludedResult !in state.rootDomains[cell]) continue
                val ints = LongArray(problem.numIntVars) { v -> atDeduction[v].min }
                ints[element.idx] = iv
                ints[element.result] = excludedResult
                ints[cell] = excludedResult
                val witness = Sample(BooleanArray(0), ints)
                val ruledOut = reason.any { lit -> ConflictReasonOracle.litTrueUnder(problem, state, lit, witness) }
                assertTrue(ruledOut, "reason failed to rule out idx=$iv with result=$excludedResult")
            }
        }
    }
}
