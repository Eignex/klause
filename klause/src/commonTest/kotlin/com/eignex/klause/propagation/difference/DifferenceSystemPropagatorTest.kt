package com.eignex.klause.propagation.difference

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.formats.flatzinc.FlatZincProgram
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.GuardedIntegerSource
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.extractConflictFactors
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.klause.propagation.seedConflictFactor
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solver.differenceFragmentOf
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DifferenceSystemPropagatorTest {
    private fun relativeExtent(widthMin: Long = 2, widthMax: Long = 30) = parseFlatZinc(
        """
            var 0..14: start;
            var 0..30: middle;
            var 0..30: finish;
            var $widthMin..$widthMax: width;
            var bool: first;
            var bool: second;
            constraint int_lin_eq([1,1,-1], [start,width,finish], 0);
            constraint int_lin_le_reif([1,-1], [start,middle], -5, first);
            constraint int_lin_le_reif([1,-1], [middle,finish], -6, second);
            constraint fzn_diffn([start,15], [0,0], [width,2], [2,2]);
            solve satisfy;
        """.trimIndent(),
    )

    private fun assertExtentGuards(state: PropagationState, input: FlatZincProgram) {
        state.undoLogging = true
        for (name in listOf("first", "second")) {
            val guard = input.boolVarsByName.getValue(name)
            state.levelToDecisionVar.add(guard)
            state.currentLevel = state.levelToDecisionVar.size
            assertTrue(state.pinBool(guard, true))
        }
    }

    @Test
    fun `a guarded relative extent should narrow a movable Diffn origin`() {
        val input = relativeExtent()
        val start = input.intVarsByName.getValue("start")
        val width = input.intVarsByName.getValue("width")
        val first = input.boolVarsByName.getValue("first")
        val second = input.boolVarsByName.getValue("second")
        val session = PropagationSession(input.problem.bake().withDifferenceSystem())

        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))
        assertIs<PropagationResult.Implied>(session.pinBool(first, true))
        assertEquals(2L, session.intDomain(width).min)
        assertEquals(13L, session.intDomain(start).max)

        assertIs<PropagationResult.Implied>(session.pinBool(second, true))

        assertEquals(11L, session.intDomain(width).min)
        assertEquals(4L, session.intDomain(start).max)
        val state = session.explanationState
        val explanation = assertNotNull(state.reasonOf(state.intMinAntecedents[width]))
        assertEquals(setOf(Lit.make(first, false), Lit.make(second, false)), explanation.toSet())

        session.popLast()
        assertEquals(2L, session.intDomain(width).min)
        assertEquals(13L, session.intDomain(start).max)
    }

    @Test
    fun `a guarded relative extent should reach another definition of the same span`() {
        val input = parseFlatZinc(
            """
                var 0..14: start;
                var 0..30: middle;
                var 0..30: finish;
                var 2..30: width;
                var 0..30: span;
                var 0..30: longest;
                var bool: first;
                var bool: second;
                constraint int_lin_eq([1,1,-1], [start,width,finish], 0);
                constraint int_lin_eq([-1,-1,1], [start,span,finish], 2);
                constraint int_lin_le_reif([1,-1], [start,middle], -5, first);
                constraint int_lin_le_reif([1,-1], [middle,finish], -6, second);
                constraint fzn_diffn([start,15], [0,0], [width,2], [2,2]);
                constraint array_int_maximum(longest, [span,4]);
                solve satisfy;
            """.trimIndent(),
        )
        val span = input.intVarsByName.getValue("span")
        val longest = input.intVarsByName.getValue("longest")
        val first = input.boolVarsByName.getValue("first")
        val second = input.boolVarsByName.getValue("second")
        val session = PropagationSession(input.problem.bake().withDifferenceSystem())
        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))
        assertIs<PropagationResult.Implied>(session.pinBool(first, true))
        val previousSpan = session.intDomain(span)
        val previousLongest = session.intDomain(longest)

        assertIs<PropagationResult.Implied>(session.pinBool(second, true))

        assertEquals(9L, session.intDomain(longest).min)
        val state = session.explanationState
        val reason = assertNotNull(state.reasonOf(state.intMinAntecedents[span]))
        assertEquals(setOf(Lit.make(first, false), Lit.make(second, false)), reason.toSet())
        session.popLast()
        assertEquals(previousSpan, session.intDomain(span))
        assertEquals(previousLongest, session.intDomain(longest))
    }

    private fun packingObjective(twoGaps: Boolean = false): FlatZincProgram {
        val secondGap = if (twoGaps) "var 0..30: secondGap;" else ""
        val secondAbs = if (twoGaps) "constraint int_abs(delta, secondGap);" else ""
        val coefficients = if (twoGaps) "1,1,1,1,-1" else "1,1,1,-1"
        val scoreTerms = if (twoGaps) "maxWidth,maxHeight,gap,secondGap,score" else "maxWidth,maxHeight,gap,score"
        return parseFlatZinc(
            """
                var 0..20: start;
                var 0..30: finish;
                var 2..30: width;
                var 1..25: height;
                var 0..30: maxWidth;
                var 0..25: maxHeight;
                var -25..30: delta;
                var 0..30: gap;
                var 0..80: score;
                var bool: separation;
                $secondGap
                constraint int_lin_eq([1,1,-1], [start,width,finish], 0);
                constraint int_lin_le_reif([1,-1], [start,finish], -7, separation);
                constraint fzn_diffn([start,30], [0,0], [width,2], [2,2]);
                constraint array_int_maximum(maxWidth, [width,3]);
                constraint array_int_maximum(maxHeight, [height,1]);
                constraint int_lin_eq([1,-1,-1], [maxWidth,maxHeight,delta], 0);
                constraint int_abs(delta, gap);
                $secondAbs
                constraint int_lin_eq([$coefficients], [$scoreTerms], 0);
                solve minimize score;
            """.trimIndent(),
        )
    }

    @Test
    fun `a packing objective should count the larger extent twice`() {
        val input = packingObjective()
        val score = input.intVarsByName.getValue("score")
        val width = input.intVarsByName.getValue("maxWidth")
        val guard = input.boolVarsByName.getValue("separation")
        val session = PropagationSession(input.problem.bake().withDifferenceSystem(), nativeSat = true)
        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))
        val root = session.intDomain(score)

        assertIs<PropagationResult.Implied>(session.pinBool(guard, true))

        assertEquals(14L, session.intDomain(score).min)
        val state = session.explanationState
        val reason = assertNotNull(state.reasonOf(state.intMinAntecedents[score]))
        assertEquals(listOf(Lit.make(state.atomVarGe(width, 7L), false)), reason.toList())
        session.popLast()
        assertEquals(root, session.intDomain(score))
    }

    @Test
    fun `arithmetic learning should distinguish original and derived packing objective bounds`() {
        val input = packingObjective()
        val score = input.intVarsByName.getValue("score")
        val width = input.intVarsByName.getValue("maxWidth")
        val height = input.intVarsByName.getValue("maxHeight")
        val gap = input.intVarsByName.getValue("gap")
        val guard = input.boolVarsByName.getValue("separation")
        val session = PropagationSession(input.problem.bake().withDifferenceSystem(), nativeSat = true)
        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))
        assertIs<PropagationResult.Implied>(session.pinBool(guard, true))
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(width, 8L))
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(height, 5L))
        val state = session.explanationState
        val factor = state.intMaxReason[score]
        val original = assertNotNull(state.intMaxAntecedents[score])
        val derived = assertNotNull(state.intMinAntecedents[score])
        assertEquals(factor, state.intMinReason[score])
        val sources = GuardedIntegerSource(state)

        val source = sources.source(factor, forBoundReason = true, marker = original)

        assertTrue(gap in assertNotNull(source).variables)
        assertNull(sources.source(factor, forBoundReason = true, marker = derived))
    }

    @Test
    fun `an interrupted aggregate should resume its enclosure bounds`() {
        val input = packingObjective()
        val score = input.intVarsByName.getValue("score")
        val width = input.intVarsByName.getValue("maxWidth")
        val projection = PropagationProblem(input.problem.bake().withDifferenceSystem())
        val state = PropagationState(projection, Assumptions.None)
        val id = projection.problem.factors.indexOfLast { it is Linear && score in it.vars }
        val aggregate = projection.propagators[id]
        assertTrue(state.tightenIntMin(width, 7L))
        state.currentFactor = id
        state.workLimit = state.work + 1L
        assertFailsWith<FinitePropagationInterrupted> { aggregate.propagate(state, id) }

        state.workLimit = state.work + 1L

        assertTrue(aggregate.propagate(state, id))
        assertEquals(14L, state.intDomains[score].min)
    }

    @Test
    fun `a survivor restriction should wake enclosure bounds already visited in a paused pass`() {
        val input = packingObjective(twoGaps = true)
        val score = input.intVarsByName.getValue("score")
        val width = input.intVarsByName.getValue("maxWidth")
        val secondGap = input.intVarsByName.getValue("secondGap")
        val projection = PropagationProblem(input.problem.bake().withDifferenceSystem())
        val state = PropagationState(projection, Assumptions.None)
        val id = projection.problem.factors.indexOfLast { it is Linear && score in it.vars }
        val aggregate = projection.propagators[id]
        assertTrue(state.tightenIntMin(secondGap, 3L))
        state.currentFactor = id
        repeat(2) {
            state.workLimit = state.work + 1L
            assertFailsWith<FinitePropagationInterrupted> { aggregate.propagate(state, id) }
        }

        assertTrue(state.restrictIntToSurvivors(width, longArrayOf(7L, 8L)))
        state.workLimit = Long.MAX_VALUE
        assertTrue(aggregate.propagate(state, id))

        assertEquals(17L, state.intDomains[score].min)
    }

    @Test
    fun `a relative extent sweep should retry an interrupted head`() {
        val input = relativeExtent()
        val problem = input.problem.bake().withDifferenceSystem()
        val projection = PropagationProblem(problem)
        val state = PropagationState(projection, Assumptions.None)
        val factor = systemId(problem)
        val graph = projection.propagators[factor]
        val width = input.intVarsByName.getValue("width")
        assertTrue(graph.propagate(state, factor))
        assertExtentGuards(state, input)
        state.currentFactor = factor
        state.workLimit = state.work + 3

        assertFailsWith<FinitePropagationInterrupted> { graph.propagate(state, factor) }
        assertEquals(2L, state.intDomains[width].min)

        state.workLimit = Long.MAX_VALUE
        assertTrue(graph.propagate(state, factor))
        assertEquals(11L, state.intDomains[width].min)
    }

    @Test
    fun `a relative extent upper bound should refute an open guard`() {
        val input = relativeExtent()
        val width = input.intVarsByName.getValue("width")
        val first = input.boolVarsByName.getValue("first")
        val second = input.boolVarsByName.getValue("second")
        val session = PropagationSession(input.problem.bake().withDifferenceSystem(), nativeSat = true)
        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))
        assertIs<PropagationResult.Implied>(session.pinBool(first, true))
        assertNull(session.boolValue(second))

        assertIs<PropagationResult.Implied>(session.pinIntAtMost(width, 10L))

        assertEquals(false, session.boolValue(second))
        val state = session.explanationState
        val cap = Lit.make(state.atomVarLe(width, 10L), false)
        assertEquals(setOf(Lit.make(first, false), cap), state.boolAntecedents[second]?.toSet())
    }

    @Test
    fun `a relative extent cap should wake the graph at the same decision`() {
        val input = relativeExtent()
        val problem = input.problem.bake().withDifferenceSystem()
        val projection = PropagationProblem(problem)
        val state = PropagationState(projection, Assumptions.None)
        val factor = systemId(problem)
        val graph = projection.propagators[factor]
        val width = input.intVarsByName.getValue("width")
        val first = input.boolVarsByName.getValue("first")
        val second = input.boolVarsByName.getValue("second")
        assertTrue(state.pinBool(first, true))
        state.currentFactor = factor
        assertTrue(graph.propagate(state, factor))
        assertNull(state.boolValues[second])

        assertTrue(state.tightenIntMax(width, 10L))
        assertTrue(graph.propagate(state, factor))

        assertEquals(false, state.boolValues[second])
    }

    @Test
    fun `a relative extent cap should finish its sweep across work grants`() {
        val input = relativeExtent()
        val problem = input.problem.bake().withDifferenceSystem()
        val projection = PropagationProblem(problem)
        val state = PropagationState(projection, Assumptions.None)
        val factor = systemId(problem)
        val graph = projection.propagators[factor]
        val width = input.intVarsByName.getValue("width")
        val first = input.boolVarsByName.getValue("first")
        val second = input.boolVarsByName.getValue("second")
        assertTrue(state.pinBool(first, true))
        state.currentFactor = factor
        assertTrue(graph.propagate(state, factor))
        assertTrue(state.tightenIntMax(width, 10L))
        var completed = false
        var pauses = 0

        while (!completed && pauses < 16) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(graph.propagate(state, factor))
                completed = true
            } catch (_: FinitePropagationInterrupted) {
                pauses++
            }
        }

        assertTrue(pauses > 0)
        assertTrue(completed)
        assertEquals(false, state.boolValues[second])
    }

    @Test
    fun `a relative extent cap should finish its atomic work past a temporary root stop`() {
        val input = relativeExtent()
        val projection = PropagationProblem(input.problem.bake().withDifferenceSystem())
        val state = PropagationState(projection, Assumptions.None)
        val width = input.intVarsByName.getValue("width")
        val first = input.boolVarsByName.getValue("first")
        val second = input.boolVarsByName.getValue("second")
        state.setRootAtomicCancellation(ExecutionControl.Never)
        assertTrue(state.pinBool(first, true))
        assertTrue(state.tightenIntMax(width, 10L))
        state.beginRootFixpoint().forEach { }
        var grants = 0

        while (state.rootFixpointPending && grants++ < 32) {
            val end = state.work + 8L
            val slice = object : ExecutionControl() {
                override val stopPolling = StopPolling(1)
                override fun isCancelled(): Boolean = state.work >= end
            }
            assertNull(state.advanceRootFixpoint(slice))
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(false, state.boolValues[second])
    }

    @Test
    fun `rolling back a relative extent upper bound should release a sibling guard`() {
        val input = relativeExtent()
        val width = input.intVarsByName.getValue("width")
        val first = input.boolVarsByName.getValue("first")
        val second = input.boolVarsByName.getValue("second")
        val session = PropagationSession(input.problem.bake().withDifferenceSystem(), nativeSat = true)
        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))
        assertIs<PropagationResult.Implied>(session.pinBool(first, true))
        assertIs<PropagationResult.Implied>(session.pinIntAtMost(width, 10L))
        assertEquals(false, session.boolValue(second))

        session.popLast()

        assertIs<PropagationResult.Implied>(session.pinBool(second, true))
        assertEquals(11L, session.intDomain(width).min)
    }

    @Test
    fun `a relative extent cap conflict should report its upper bound decision level`() {
        val input = relativeExtent()
        val problem = input.problem.bake().withDifferenceSystem()
        val projection = PropagationProblem(problem)
        val factor = systemId(problem)
        val graph = projection.propagators[factor]
        val width = input.intVarsByName.getValue("width")
        val encodedWidth = problem.numBoolVars + width
        for (capFirst in listOf(true, false)) {
            val state = PropagationState(projection, Assumptions.None)
            state.undoLogging = true
            state.levelToDecisionVar.add(encodedWidth)
            state.currentLevel = 1
            assertTrue(state.tightenIntMax(width, 10L))
            state.levelToDecisionVar.add(encodedWidth)
            state.currentLevel = 2
            assertTrue(state.tightenIntMin(width, 3L))
            if (capFirst) assertTrue(graph.propagate(state, factor))
            assertExtentGuards(state, input)
            state.currentFactor = factor

            assertFalse(graph.propagate(state, factor))

            assertEquals(setOf(1, 3, 4), state.conflictLevels?.toSet())
        }
    }

    @Test
    fun `a relative extent at its live minimum should skip the path query`() {
        val input = relativeExtent(widthMin = 11)
        val problem = input.problem.bake().withDifferenceSystem()
        val projection = PropagationProblem(problem)
        val state = PropagationState(projection, Assumptions.None)
        val factor = systemId(problem)
        val graph = projection.propagators[factor]
        val width = input.intVarsByName.getValue("width")
        assertTrue(graph.propagate(state, factor))
        assertExtentGuards(state, input)
        state.currentFactor = factor
        state.workLimit = state.work + 8

        assertTrue(graph.propagate(state, factor))

        assertEquals(11L, state.intDomains[width].min)
    }

    @Test
    fun `a relative extent conflict should retain both guard levels`() {
        val input = relativeExtent(widthMax = 10)
        val problem = input.problem.bake().withDifferenceSystem()
        val projection = PropagationProblem(problem)
        val state = PropagationState(projection, Assumptions.None)
        val factor = systemId(problem)
        val graph = projection.propagators[factor]
        assertTrue(graph.propagate(state, factor))
        assertExtentGuards(state, input)
        state.currentFactor = factor

        assertFalse(graph.propagate(state, factor))

        assertEquals(setOf(1, 2), assertNotNull(state.conflictLevels).toSet())
        val guards = listOf("first", "second").map { Lit.make(input.boolVarsByName.getValue(it), false) }.toSet()
        assertEquals(guards, assertNotNull(graph.conflictReason(state, factor)).toSet())
        state.seedConflictFactor(factor)
        val definition = problem.factors.indexOfFirst { it is Linear && it.op == LinearOp.EQ }
        assertTrue(definition in state.extractConflictFactors())
    }

    private fun row(aux: Int, hi: Int, lo: Int, bound: Long) =
        ReifiedLinear(aux, longArrayOf(1, -1), intArrayOf(hi, lo), LinearOp.LE, bound)

    private fun problemOf(
        numBools: Int,
        numInts: Int,
        rows: List<ReifiedLinear>,
        domains: Array<IntDomain> = Array(numInts) { IntDomain(Long.MIN_VALUE, Long.MAX_VALUE) },
    ): Problem {
        val bounds = IntBounds.fromFiniteBounds(
            LongArray(numInts) { domains[it].min },
            LongArray(numInts) { domains[it].max },
            BooleanArray(numInts) { domains[it].min == Long.MIN_VALUE },
            BooleanArray(numInts) { domains[it].max == Long.MAX_VALUE },
            null,
            null,
        )
        val fragment = assertNotNull(differenceFragmentOf(Array<Factor>(rows.size) { rows[it] }, numInts, bounds))
        val factors = ArrayList<Factor>(rows)
        factors.add(DifferenceSystem(fragment.edges))
        return Problem(
            numBoolVars = numBools,
            numIntVars = numInts,
            intDomains = domains,
            factors = factors.toTypedArray(),
        )
    }

    private fun boxed(numInts: Int, hi: Long) = Array(numInts) { IntDomain(0, hi) }

    private fun systemId(problem: Problem) = problem.factors.size - 1

    private fun triangle() = problemOf(
        numBools = 3,
        numInts = 3,
        rows = listOf(row(0, 1, 0, -1L), row(1, 2, 1, -1L), row(2, 0, 2, -1L)),
    )

    private fun stateOf(problem: Problem, vararg pins: Int): PropagationState {
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        for (lit in pins) check(state.pinLit(lit)) { "pinning literal $lit failed" }
        return state
    }

    private fun runSystem(problem: Problem, state: PropagationState): Boolean {
        val id = systemId(problem)
        return problem.propagators[id].propagate(state, id)
    }

    @Test
    fun `a sweep should visit distinct heads before its budget expires`() {
        val rows = (0..64).map { row(it, (it + 1) % 65, it, 0L) } +
            (1..64).map { row(64 + it, it, 0, -1L) }
        val problem = problemOf(numBools = 129, numInts = 65, rows = rows)
        val state = stateOf(problem)
        for (aux in 0..64) assertTrue(state.pinLit(Lit.make(aux, true)))

        assertTrue(runSystem(problem, state))

        assertEquals(false, state.boolValues[65])
        assertEquals((1..64).map { Lit.make(it, false) }.toSet(), state.boolAntecedents[65]?.toSet())
    }

    @Test
    fun `closed heads should not consume the refutation budget`() {
        val rows = (0..64).map { row(it, (it + 1) % 65, it, 0L) } + row(65, 64, 0, -1L)
        val problem = problemOf(numBools = 66, numInts = 65, rows = rows)
        val state = stateOf(problem)
        for (aux in 0..64) assertTrue(state.pinLit(Lit.make(aux, true)))

        assertTrue(runSystem(problem, state))

        assertEquals(false, state.boolValues[65])
        assertEquals(listOf(Lit.make(64, false)), state.boolAntecedents[65]?.toList())
    }

    @Test
    fun `a deferred head should be visited after a decision without new graph assertions`() {
        val rows = (1..64).map { row(it - 1, it, 0, 0L) } + row(64, 0, 64, -1L)
        val problem = problemOf(numBools = 65, numInts = 65, rows = rows, domains = boxed(65, 2L))
        val state = stateOf(problem, Lit.make(64, true))
        state.levelToDecisionVar.add(64)
        assertTrue(runSystem(problem, state))
        assertEquals(null, state.boolValues[63])
        state.currentLevel = 2
        state.levelToDecisionVar.add(problem.numBoolVars + 2)
        assertTrue(state.tightenIntMin(2, 1L))

        assertTrue(runSystem(problem, state))

        assertEquals(false, state.boolValues[63])
        assertEquals(listOf(Lit.make(64, false)), state.boolAntecedents[63]?.toList())
    }

    @Test
    fun `a deferred head should survive an assertion in an unrelated component`() {
        val rows = (0..64).map { row(it, 65, it, if (it == 64) 0L else 2L) } +
            row(65, 0, 65, -1L) + (1..64).map { row(65 + it, it, 0, 0L) } + row(130, 66, 67, 0L)
        val problem = problemOf(numBools = 131, numInts = 68, rows = rows)
        val state = stateOf(problem)
        for (aux in 0..65) assertTrue(state.pinLit(Lit.make(aux, true)))
        state.levelToDecisionVar.add(0)
        assertTrue(runSystem(problem, state))
        assertEquals(null, state.boolValues[129])
        state.currentLevel = 2
        state.levelToDecisionVar.add(130)
        assertTrue(state.pinLit(Lit.make(130, true)))

        assertTrue(runSystem(problem, state))

        assertEquals(false, state.boolValues[129])
        assertEquals(setOf(Lit.make(64, false), Lit.make(65, false)), state.boolAntecedents[129]?.toSet())
    }

    @Test
    fun `a sibling should revisit an implication released by rollback at the same depth`() {
        val problem = problemOf(
            numBools = 4,
            numInts = 5,
            rows = listOf(row(0, 1, 0, -1L), row(1, 2, 1, -1L), row(2, 0, 2, -1L), row(3, 3, 4, 0L)),
        )
        val state = stateOf(problem, Lit.make(0, true), Lit.make(1, true))
        state.levelToDecisionVar.add(0)
        val root = state.mark()
        state.currentLevel = 2
        state.levelToDecisionVar.add(3)
        assertTrue(state.pinLit(Lit.make(3, true)))
        assertTrue(runSystem(problem, state))
        assertEquals(false, state.boolValues[2])
        state.undoTo(root)
        assertEquals(null, state.boolValues[2])
        state.currentLevel = 2
        state.levelToDecisionVar.add(3)
        assertTrue(state.pinLit(Lit.make(3, false)))

        assertTrue(runSystem(problem, state))

        assertEquals(false, state.boolValues[2])
        assertEquals(setOf(Lit.make(0, false), Lit.make(1, false)), state.boolAntecedents[2]?.toSet())
    }

    @Test
    fun `two asserted rows should refute the third citing only the rows that forced it`() {
        val problem = triangle()
        val state = stateOf(problem, Lit.make(0, true), Lit.make(1, true))
        assertTrue(runSystem(problem, state))
        assertEquals(false, state.boolValues[2])
        val antecedents = assertNotNull(state.boolAntecedents[2])
        assertEquals(
            setOf(Lit.make(0, false), Lit.make(1, false)),
            antecedents.toSet(),
            "exactly the guards on the refuting path",
        )
    }

    @Test
    fun `a fully asserted negative cycle should conflict naming every row on the cycle`() {
        val problem = triangle()
        val state = stateOf(problem, Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))
        assertFalse(runSystem(problem, state))
        val id = systemId(problem)
        val reason = assertNotNull(problem.propagators[id].conflictReason(state, id))
        assertEquals(setOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false)), reason.toSet())
    }

    @Test
    fun `a false aux should assert the row's negation`() {
        // `¬(x1 − x0 ≤ −5)` is `x1 − x0 ≥ −4`, which the second row's `x1 − x0 ≤ −9` contradicts.
        val problem = problemOf(numBools = 2, numInts = 2, rows = listOf(row(0, 1, 0, -5L), row(1, 1, 0, -9L)))
        val state = stateOf(problem, Lit.make(0, false))
        assertTrue(runSystem(problem, state))
        assertEquals(false, state.boolValues[1])
    }

    @Test
    fun `a range at the unbounded-search clamp should refute nothing`() {
        // The two sides sum past Long. A wrapped sum reads as a hugely negative distance, which would
        // refute every row in the model — the false-UNSAT shape this fold has to refuse outright.
        val clamp = 1L shl 62
        val problem = problemOf(
            numBools = 1,
            numInts = 2,
            rows = listOf(row(0, 1, 0, -6L)),
            domains = Array(2) { IntDomain(-clamp, clamp) },
        )
        val state = stateOf(problem)
        assertTrue(runSystem(problem, state))
        assertEquals(null, state.boolValues[0])
    }

    @Test
    fun `a route through a model row to the constant node should refute citing both segments`() {
        val rows = listOf(
            ReifiedLinear(1, longArrayOf(1, -1), intArrayOf(2, 0), LinearOp.LE, 0L), // aux1: a - y <= 0
            ReifiedLinear(2, longArrayOf(1, -1), intArrayOf(1, 3), LinearOp.LE, 0L), // aux2: x - b <= 0
            row(0, 0, 1, 4L), // aux0: y - x <= 4
        )
        val domains = arrayOf(
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE), // y, open
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE), // x, open
            IntDomain(10, 10), // a
            IntDomain(5, 5), // b
        )
        val problem = problemOf(numBools = 3, numInts = 4, rows = rows, domains = domains)
        val state = stateOf(problem, Lit.make(1, true), Lit.make(2, true))
        assertTrue(runSystem(problem, state))
        assertEquals(false, state.boolValues[0])
        val antecedents = assertNotNull(state.boolAntecedents[0])
        assertEquals(
            setOf(Lit.make(1, false), Lit.make(2, false)),
            antecedents.toSet(),
            "both segments of the route are guarded rows and both must be named",
        )
    }

    @Test
    fun `two states sharing one propagator should keep separate systems`() {
        val problem = triangle()
        val id = systemId(problem)
        val decided = stateOf(problem, Lit.make(0, true), Lit.make(1, true))
        assertTrue(problem.propagators[id].propagate(decided, id))
        val fresh = stateOf(problem, Lit.make(0, true))
        assertTrue(problem.propagators[id].propagate(fresh, id))
        assertEquals(null, fresh.boolValues[2])
    }
}
