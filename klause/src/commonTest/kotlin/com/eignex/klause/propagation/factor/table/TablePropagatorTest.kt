package com.eignex.klause.propagation.factor.table

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.SurvivorsDomain
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.setIntAsDecision
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class TablePropagatorTest {

    @Test
    fun `an interval excluded by one survivor restriction should cite its premise within bounded work`() {
        val table = Table(
            intArrayOf(0, 1),
            longArrayOf(0, 0, 1, 1, 1025, 0),
            hi = longArrayOf(0, 0, 1024, 1, 1025, 0),
        )
        val state = rootPropagatedState(intProblem(table, IntDomain(0, 1025), IntDomain(0, 1), IntDomain(0, 1)))
        check(state.setIntAsDecision(2, 1))
        val premise = Lit.make(state.atomVarGe(2, 1), false)
        check(state.restrictIntToSurvivors(0, longArrayOf(0, 1025), intArrayOf(premise)))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(0L, state.intDomains[1].max)
        state.workLimit = state.work + 256

        val reason = state.reasonOf(assertNotNull(state.intMaxAntecedents[1]))

        assertEquals(listOf(premise), reason?.toList())
    }

    @Test
    fun `an interval reason should retain earlier holes allowed by the restriction and ignore later removals`() {
        val table = Table(
            intArrayOf(0, 1),
            longArrayOf(0, 0, 1, 1),
            hi = longArrayOf(6, 0, 4, 1),
        )
        val state = rootPropagatedState(intProblem(table, IntDomain(0, 6), IntDomain(0, 1), IntDomain(0, 1)))
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 2))
        check(state.setIntAsDecision(2, 1))
        val premise = Lit.make(state.atomVarGe(2, 1), false)
        check(state.restrictIntToSurvivors(0, longArrayOf(0, 2, 5, 6), intArrayOf(premise)))
        assertNull(state.runToFixpoint(allFactors = false))
        val marker = assertNotNull(state.intMaxAntecedents[1])
        check(state.restrictIntToSurvivors(0, longArrayOf(0, 6)))

        val reason = assertNotNull(state.reasonOf(marker))

        assertEquals(setOf(premise, Lit.make(state.atomVarEq(0, 2), true)), reason.toSet())
    }

    @Test
    fun `a smaller table should discard full supports and high words from the preceding sweep`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 130), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2)),
            Table(intArrayOf(0, 1, 2), longArrayOf(0, 0, 0, 1, 130, 1)),
            Table(intArrayOf(3, 4), longArrayOf(1, 1, 1, 2)),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(IntDomain(1, 1), state.intDomains[3])
        assertEquals(IntDomain(1, 2), state.intDomains[4])
        assertFalse(1L in state.intDomains[1])
    }

    @Test
    fun `indexed table deductions should be implied by their historical reasons`() {
        val tuples = LongArray(9 * 16 * 3) { cell ->
            val row = cell / 3 % 9
            when (cell % 3) {
                0 -> (row / 3).toLong()
                1 -> (row % 3).toLong()
                else -> ((row / 3 + row % 3) % 3).toLong()
            }
        }
        val problem = intProblem(Table(intArrayOf(0, 1, 2), tuples), *Array(3) { IntDomain(0, 2) })

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "indexed-delta") { state ->
            state.setInt(0, 0) && state.excludeIntValue(1, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `aliased table positions should filter the domains changed by their own pruning`() {
        val relation = longArrayOf(0, 1, 1, 0, 2, 1)
        val problem = Problem(
            0, 1, arrayOf(IntDomain(0, 2)),
            arrayOf<Factor>(Table(intArrayOf(0, 0), LongArray(384) { relation[it % relation.size] })),
        )
        val session = PropagationSession(problem)

        val result = session.pinInt(0, 1)

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `indexed live supports should cold start after restoring above their construction branch`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2 % 4).toLong() })),
        )
        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true, skipExpensiveBake = true))
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.setInt(0, 0))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(IntDomain(0, 0), state.intDomains[1])
        state.undoTo(root)
        state.currentLevel = 1
        check(state.setInt(0, 3))

        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(IntDomain(3, 3), state.intDomains[1])
    }

    @Test
    fun `indexed delta filtering should restore interior supports in a sibling branch`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 3) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2 % 4).toLong() })),
        )
        val state = rootPropagatedState(problem)
        val root = state.mark()
        state.currentLevel = 1
        check(state.excludeIntValue(0, 1))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(1L !in state.intDomains[1])
        state.undoTo(root)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 2))

        assertNull(state.runToFixpoint(allFactors = false))

        assertTrue(1L in state.intDomains[1])
        assertTrue(2L !in state.intDomains[1])
    }

    @Test
    fun `interrupted cold table preparation should resume its required filtering`() {
        for (limit in listOf(3, 6, 10)) {
            val problem = Problem(
                0, 2, Array(2) { IntDomain(0, 511) },
                arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2 * 2).toLong() })),
            )
            val state = PropagationState(problem, Assumptions.None)
            state.beginRootFixpoint().forEach { }
            var polls = 0

            assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= limit }))

            assertTrue(state.rootFixpointPending)
            assertFalse(state.runCancelled)
            assertEquals(limit, polls)
            while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            for (col in 0..1) assertEquals(256L, state.intDomains[col].valueCount)
        }
    }

    @Test
    fun `interrupted table filtering should preserve sibling supports after undo`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 255) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2).toLong() })),
        )
        val state = rootPropagatedState(problem, resumable = true)
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMax(0, 63))
        state.beginSeedFixpoint().forEach { }
        var polls = 0
        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 5 }))
        assertTrue(state.rootFixpointPending)
        state.undoTo(root)
        state.currentLevel = 1
        check(state.tightenIntMin(0, 192))

        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(192L, state.intDomains[1].min)
        assertEquals(255L, state.intDomains[1].max)
    }

    @Test
    fun `interrupted delayed table reasons should withhold partial premises`() {
        val problem = Problem(
            0, 2, arrayOf(IntDomain(0, 127), IntDomain(0, 2)),
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(256) { cell ->
                val row = cell / 2
                if (cell % 2 == 0) row.toLong() else when (row) {
                    0 -> 0L
                    127 -> 2L
                    else -> 1L
                }
            })),
        )
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.setInt(0, 0))
        assertNull(state.runToFixpoint(allFactors = false))
        val reason = assertNotNull(state.intMaxAntecedents[1])
        var polls = 0
        state.finiteWork.cancellation = ExecutionControl { ++polls >= 2 }

        assertNull(state.reasonOf(reason))

        assertTrue(state.runCancelled)
        assertFalse(state.lazyReasonMemo.containsKey(reason))
    }

    @Test
    fun `bounded unary supports should constrain local search root domains`() {
        val cases = listOf(
            Table(intArrayOf(0), longArrayOf(10, 1, 5, 5)) to listOf(1L, 5L, 10L),
            Table(intArrayOf(0), longArrayOf(1, 8), longArrayOf(3, 10)) to listOf(1L, 3L, 8L, 9L, 10L),
        )
        for ((table, expected) in cases) {
            val domain = IntDomain(0, 14).excludeValue(2)
            val problem = Problem(0, 1, arrayOf(domain), arrayOf<Factor>(table))

            val model = LocalSearchModel.of(problem.bake())

            assertEquals(expected, (0L..14L).filter { it in model.domains[0] })
            assertEquals(domain, problem.intDomainOrNull(0))
        }
    }

    @Test
    fun `large unary supports should remain deferred during bake`() {
        val cases = listOf(
            Table(intArrayOf(0), longArrayOf(1), longArrayOf(5_000)),
            Table(intArrayOf(0), longArrayOf(Long.MIN_VALUE), longArrayOf(Long.MAX_VALUE)),
            Table(intArrayOf(0), LongArray(4_097) { 1L }),
        )
        for (table in cases) {
            val problem = Problem(0, 1, arrayOf(IntDomain(0, 14)), arrayOf<Factor>(table))

            val baked = problem.bake()

            assertEquals(IntDomain(0, 14), baked.rootIntDomain(0))
        }
    }

    @Test
    fun `bounded unary supports should preserve Long endpoints`() {
        val cases = listOf(
            Triple(Long.MIN_VALUE, Long.MIN_VALUE, Long.MIN_VALUE + 1),
            Triple(Long.MAX_VALUE - 2, Long.MAX_VALUE - 1, Long.MAX_VALUE),
        )
        for ((base, lower, upper) in cases) {
            val problem = intProblem(
                Table(intArrayOf(0), longArrayOf(lower), longArrayOf(upper)),
                IntDomain(base, base + 2),
            )

            val baked = problem.bake()

            assertEquals(IntDomain(lower, upper), baked.rootIntDomain(0))
        }
    }

    @Test
    fun `wide table support iteration should stop at the upper Long endpoint`() {
        for (lower in listOf(Long.MAX_VALUE, Long.MAX_VALUE - 1)) {
            val problem = intProblem(
                Table(intArrayOf(0, 1), longArrayOf(0, lower), longArrayOf(0, Long.MAX_VALUE)),
                IntDomain(0, 0), IntDomain(Long.MAX_VALUE - 2, Long.MAX_VALUE),
            )
            val state = PropagationState(problem, Assumptions.None)

            val conflict = state.runToFixpoint(allFactors = true)

            assertNull(conflict)
            assertEquals(IntDomain(lower, Long.MAX_VALUE), state.intDomains[1])
        }
    }

    @Test
    fun `an interval column should prune to values within the range and domain`() {
        val problem = intProblem(
            Table(xs = intArrayOf(0, 1), tuples = longArrayOf(0, 2), hi = longArrayOf(0, 5)),
            IntDomain(0, 0), IntDomain(0, 3),
        )
        val results = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints.map { v -> v.toInt() } }.toList().toSet()
        assertEquals(setOf(listOf(0, 2), listOf(0, 3)), results)
    }

    @Test
    fun `an empty live tuple prefix should restore after conflict rollback`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            val problem = intProblem(
                Table(xs = intArrayOf(0, 1), tuples = longArrayOf(0, base, 1, base + 1)),
                IntDomain(0, 1), IntDomain(base, base + 1),
            )
            val state = PropagationState(problem, Assumptions.None)
            state.runToFixpoint(allFactors = true)
            state.undoLogging = true
            val mark = state.mark()
            state.currentLevel = 1
            assertTrue(state.tightenIntMax(0, 0))
            assertTrue(state.tightenIntMin(1, base + 1))
            assertNotNull(state.runToFixpoint(allFactors = false))
            state.undoTo(mark)

            state.currentLevel = 1
            assertTrue(state.tightenIntMin(0, 1))
            assertNull(state.runToFixpoint(allFactors = false))

            assertEquals(base + 1, state.intDomains[1].min)
            assertEquals(base + 1, state.intDomains[1].max)
        }
    }

    @Test
    fun `duplicate ground supports should leave unsupported sparse values filtered`() {
        val problem = intProblem(
            Table(xs = intArrayOf(0, 1), tuples = longArrayOf(0, -10, 0, -10, 1, 64, 1, 64, 0, 130)),
            IntDomain(0, 1), SurvivorsDomain(-10, 130, longArrayOf(-10, 63, 64, 130)),
        )

        val session = PropagationSession(problem)

        assertEquals(listOf(-10L, 64L, 130L), listOf(-10L, 63L, 64L, 130L).filter { it in session.intDomain(1) })
        assertIs<PropagationResult.Implied>(session.pinInt(0, 1))
        assertEquals(64L, session.intDomain(1).min)
        assertEquals(64L, session.intDomain(1).max)
        session.popLast()
        assertIs<PropagationResult.Implied>(session.pinInt(0, 0))
        assertEquals(listOf(-10L, 130L), listOf(-10L, 64L, 130L).filter { it in session.intDomain(1) })
    }

    @Test
    fun `interval supports should preserve exact word boundaries over sparse domains`() {
        val ranges = listOf(0 to 0, 0 to 63, 63 to 64, 1 to 190, 64 to 127, 65 to 129)
        for ((first, last) in ranges) {
            val base = -73L
            val members = (0..191).filter { it != 62 && it != 66 }.map { base + it }.toLongArray()
            val problem = intProblem(
                Table(
                    xs = intArrayOf(0, 1),
                    tuples = longArrayOf(0, base + first, 0, base + 189),
                    hi = longArrayOf(0, base + last, 0, base + 191),
                ),
                IntDomain(0, 0), SurvivorsDomain(base, base + 191, members),
            )

            val state = PropagationState(problem, Assumptions.None)
            state.runToFixpoint(allFactors = true)

            val expected = members.filter { it - base in first.toLong()..last.toLong() || it - base >= 189 }
            val actual = (base..base + 191).filter { it in state.intDomains[1] }
            assertEquals(expected, actual, "range $first..$last")
        }
    }

    @Test
    fun `nested table filtering should restore supports after failed and sibling branches`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            val members = longArrayOf(base, base + 63, base + 64, base + 130)
            val problem = intProblem(
                Table(
                    xs = intArrayOf(0, 1, 2),
                    tuples = longArrayOf(0, 0, base, 0, 1, base + 64, 1, 0, base + 63, 2, 1, base + 130),
                    hi = longArrayOf(0, 0, base + 63, 0, 1, base + 130, 1, 0, base + 64, 2, 1, base + 130),
                ),
                IntDomain(0, 2), IntDomain(0, 1), SurvivorsDomain(base, base + 130, members),
            )
            val session = PropagationSession(problem)
            assertIs<PropagationResult.Implied>(session.pinInt(0, 0))
            assertIs<PropagationResult.Implied>(session.pinInt(1, 0))
            assertEquals(listOf(base, base + 63), members.filter { it in session.intDomain(2) })
            assertIs<PropagationResult.Unsat>(session.pinInt(2, base + 130))
            session.popLast()
            assertIs<PropagationResult.Implied>(session.pinInt(1, 1))
            assertEquals(listOf(base + 64, base + 130), members.filter { it in session.intDomain(2) })
            session.popToLevel(0)
            assertIs<PropagationResult.Implied>(session.pinInt(0, 1))
            assertEquals(listOf(base + 63, base + 64), members.filter { it in session.intDomain(2) })
            session.popLast()
            assertIs<PropagationResult.Implied>(session.pinInt(0, 2))
            assertEquals(listOf(base + 130), members.filter { it in session.intDomain(2) })
        }
    }

    @Test
    fun `interval deductions across support words should be implied by sparse domain reasons`() {
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1),
                tuples = longArrayOf(0, 0, 0, 64, 1, 63),
                hi = longArrayOf(0, 63, 0, 130, 1, 64),
            ),
            IntDomain(0, 1), SurvivorsDomain(0, 130, longArrayOf(0, 63, 64, 130)),
        )

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "interval words") { state ->
            state.excludeIntValue(1, 63) && state.tightenIntMin(0, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `a table prune should cite only what ruled out the tuples holding the removed values`() {
        val problem = intProblem(
            Table(xs = intArrayOf(0, 1, 2), tuples = longArrayOf(0, 0, 0, 1, 0, 0, 2, 1, 0, 3, 2, 0, 4, 3, 0)),
            IntDomain(0, 4), IntDomain(0, 3), IntDomain(0, 1),
        )
        val state = recordingState(problem, level = 1)
        check(state.excludeIntValue(0, 2L) && state.tightenIntMax(0, 3L) && state.tightenIntMax(2, 0L))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.holeReasonFor(1, 1L))
        assertEquals(setOf(Triple(0, AtomKind.EQ, 2L)), cited.toSet())
    }

    @Test
    fun `one ground deduction should cite two distinct holes in the same column`() {
        val table = Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1, 1, 2, 2, 3))
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 2), IntDomain(0, 3)), listOf(table))
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(problem.numBoolVars + 1)
        state.currentLevel = 1
        check(state.excludeIntValue(1, 1) && state.excludeIntValue(1, 2))

        assertNull(state.runToFixpoint(allFactors = false))
        val reason = assertNotNull(state.reasonOf(assertNotNull(state.holeReasonFor(0, 1))))

        assertEquals(listOf(1L, 2L), reason.map { state.atoms.threshold[Lit.variable(it)] }.sorted())
    }

    @Test
    fun `historical ground support should ignore later removals in repeated cells`() {
        for (shortSupport in listOf(false, true)) {
            val tuples = longArrayOf(0, 0, 0, 1, 1, 1, 2, 1, 2, 3, 2, 3)
            val problem = intProblem(
                Table(intArrayOf(0, 1, 2), tuples, hi = if (shortSupport) tuples else null),
                *Array(3) { IntDomain(0, 3) },
            )
            val state = rootPropagatedState(problem)
            state.levelToDecisionVar.add(0)
            state.currentLevel = 1
            check(state.excludeIntValue(0, 1))
            assertNull(state.runToFixpoint(allFactors = false))
            val reason = assertNotNull(state.holeReasonFor(2, 1))
            check(state.excludeIntValue(0, 2))
            assertNull(state.runToFixpoint(allFactors = false))

            val cited = state.citedAtoms(reason)

            assertEquals(listOf(Triple(0, AtomKind.EQ, 1L)), cited)
        }
    }

    @Test
    fun `delayed table reasons should retain historical holes across sibling branches`() {
        for (base in listOf(1L, 5_000_000_000L)) {
            val values = longArrayOf(0, base, base + 1, base + 2, base + 3)
            val problem = intProblem(
                Table(xs = intArrayOf(0, 1), tuples = values.flatMap { listOf(it, it) }.toLongArray()),
                *Array<IntDomain>(2) { SurvivorsDomain(0, base + 3, values) },
            )
            val state = rootPropagatedState(problem)
            val mark = state.mark()
            state.levelToDecisionVar.add(problem.numBoolVars)
            state.currentLevel = 1
            check(state.excludeIntValue(0, base) && state.excludeIntValue(0, base + 1))
            assertNull(state.runToFixpoint(allFactors = false))
            val reason = assertNotNull(state.holeReasonFor(1, base))
            val second = assertNotNull(state.holeReasonFor(1, base + 1))
            check(state.excludeIntValue(0, base + 2) && state.tightenIntMax(0, base + 2))

            val cited = state.citedAtoms(reason)

            assertEquals(listOf(Triple(0, AtomKind.EQ, base)), cited)
            val secondCited = state.citedAtoms(second)
            assertEquals(listOf(Triple(0, AtomKind.EQ, base + 1)), secondCited)
            state.undoTo(mark)
            state.levelToDecisionVar.add(problem.numBoolVars)
            state.currentLevel = 1
            check(state.excludeIntValue(0, base + 2))
            assertNull(state.runToFixpoint(allFactors = false))
            assertTrue(base in state.intDomains[1] && base + 1 in state.intDomains[1])
            val sibling = state.citedAtoms(state.holeReasonFor(1, base + 2))
            assertEquals(listOf(Triple(0, AtomKind.EQ, base + 2)), sibling)
        }
    }

    @Test
    fun `table deductions should be implied by their reasons under carved holes`() {
        val tuples = longArrayOf(0, 1, 2, 1, 2, 3, 2, 0, 1, 3, 3, 0)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(Table(intArrayOf(0, 1, 2), tuples)))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "table-deduction") { state ->
            state.excludeIntValue(1, 2) && state.tightenIntMin(0, 1) && state.tightenIntMax(2, 2)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "table-conflict") { state ->
            state.excludeIntValue(1, 2) && state.tightenIntMin(0, 1) && state.tightenIntMax(2, 2) &&
                state.excludeIntValue(0, 2) && state.tightenIntMax(1, 2)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `interval table deductions should be implied by their reasons under carved holes`() {
        val lo = longArrayOf(0, 1, 2, 2, 0, 4, 4, 3, 0, 1, 4, 2)
        val hi = longArrayOf(1, 2, 3, 3, 1, 5, 5, 4, 1, 2, 5, 4)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 5) }, listOf(Table(intArrayOf(0, 1, 2), lo, hi = hi)))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "interval-table-deduction") { state ->
            state.excludeIntValue(0, 2) && state.tightenIntMin(1, 2) && state.tightenIntMax(2, 4)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "interval-table-conflict") { state ->
            state.tightenIntMin(0, 3) && state.tightenIntMax(1, 2) && state.excludeIntValue(0, 3)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `wide wildcard support should survive overflowing interval span with a hole`() {
        val domain = IntDomain(Long.MIN_VALUE, 0L).excludeValue(-1L)
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1),
                tuples = longArrayOf(Long.MIN_VALUE, 1L),
                hi = longArrayOf(Long.MAX_VALUE, 1L),
            ),
            domain,
            IntDomain(1L, 1L),
        )
        val state = PropagationState(problem, Assumptions.None)

        val conflict = state.runToFixpoint(allFactors = true)

        assertNull(conflict)
        assertEquals(domain, state.intDomains[0])
        assertEquals(IntDomain(1L, 1L), state.intDomains[1])
    }

    @Test
    fun `historical explanation should treat overflowing wildcard cell with a hole as live`() {
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1, 2),
                tuples = longArrayOf(Long.MIN_VALUE, 1L, 0L, 0L, 0L, 1L),
                hi = longArrayOf(Long.MAX_VALUE, 1L, 0L, 0L, 0L, 1L),
            ),
            IntDomain(Long.MIN_VALUE, 0L),
            IntDomain(0L, 1L),
            IntDomain(0L, 1L),
        )
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(problem.numBoolVars)
        state.currentLevel = 1
        check(state.excludeIntValue(0, -1L) && state.setInt(1, 0L))

        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(IntDomain(1L, 1L), state.intDomains[2])
        val cited = state.citedAtoms(state.intMinAntecedents[2])

        assertEquals(listOf(Triple(1, AtomKind.LE, 0L)), cited)
    }

    @Test
    fun `wide partial interval cell should tighten bounds without enumerating its span`() {
        val upper = 1_000_000_000_000L
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1),
                tuples = longArrayOf(0L, 0L),
                hi = longArrayOf(0L, upper),
            ),
            IntDomain(0L, 0L),
            IntDomain(0L, upper + 1L),
        )
        val state = PropagationState(problem, Assumptions.None)
        var polls = 0

        val conflict = state.runToFixpoint(allFactors = true, cancellation = ExecutionControl { ++polls >= 1_000 })

        assertNull(conflict)
        assertFalse(state.runCancelled)
        assertEquals(IntDomain(0L, upper), state.intDomains[1])
    }

    @Test
    fun `wide interval supports should prune unsupported values over sparse domains and Long endpoints`() {
        val mid = 500_000_000_000L
        val members = longArrayOf(Long.MIN_VALUE, 0L, mid, Long.MAX_VALUE - 1L, Long.MAX_VALUE)
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1),
                tuples = longArrayOf(0L, 0L, 0L, Long.MAX_VALUE - 1L),
                hi = longArrayOf(0L, mid - 1L, 0L, Long.MAX_VALUE),
            ),
            IntDomain(0L, 0L),
            SurvivorsDomain(Long.MIN_VALUE, Long.MAX_VALUE, members),
        )
        val state = PropagationState(problem, Assumptions.None)
        var polls = 0

        val conflict = state.runToFixpoint(allFactors = true, cancellation = ExecutionControl { ++polls >= 1_000 })

        assertNull(conflict)
        assertFalse(state.runCancelled)
        assertEquals(listOf(0L, Long.MAX_VALUE - 1L, Long.MAX_VALUE), members.filter { it in state.intDomains[1] })
    }

    @Test
    fun `wide interval supports should prune interior holes after bounds narrow to walkable span`() {
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1),
                tuples = longArrayOf(0L, 15L, 0L, 10L),
                hi = longArrayOf(0L, 17L, 0L, 12L),
            ),
            IntDomain(0L, 0L),
            IntDomain(0L, 1_000_000_000_000L),
        )
        val state = PropagationState(problem, Assumptions.None)

        val conflict = state.runToFixpoint(allFactors = true)

        assertNull(conflict)
        assertEquals(listOf(10L, 11L, 12L, 15L, 16L, 17L), (10L..17L).filter { it in state.intDomains[1] })
        assertEquals(10L, state.intDomains[1].min)
        assertEquals(17L, state.intDomains[1].max)
    }

    @Test
    fun `unsupported columns without deductions should preserve domains and skip coarse antecedents`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            for (interval in listOf(false, true)) {
                val tuples = longArrayOf(0, base, base, 0, base + 1L, base + 1L, 1, base + 2L, base + 2L)
                val problem = intProblem(
                    Table(intArrayOf(0, 1, 2), tuples, hi = if (interval) tuples else null),
                    IntDomain(0, 1),
                    IntDomain(base, base + 2L),
                    IntDomain(base, base + 2L),
                )
                for (undoLogging in listOf(false, true)) {
                    val state = PropagationState(problem, Assumptions.None)
                    assertNull(state.runToFixpoint(allFactors = true))
                    state.undoLogging = undoLogging
                    state.levelToDecisionVar.add(problem.numBoolVars)
                    state.currentLevel = 1
                    check(state.tightenIntMax(0, 0L))
                    check(state.tightenIntMax(1, base + 1L))
                    check(state.tightenIntMax(2, base + 1L))
                    val atomsBefore = state.atoms.intVar.size

                    assertNull(state.runToFixpoint(allFactors = false))

                    assertEquals(IntDomain(base, base + 1L), state.intDomains[1])
                    assertEquals(IntDomain(base, base + 1L), state.intDomains[2])
                    assertEquals(atomsBefore, state.atoms.intVar.size)
                    assertNull(state.intMinAntecedents[1])
                    assertNull(state.intMaxAntecedents[1])
                }
            }
        }
    }

    @Test
    fun `an unsupported column with unchanged bounds should record sound reasons for interior exclusions`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            for (interval in listOf(false, true)) {
                val tuples = longArrayOf(0, base, 0, base + 2L, 1, base + 1L)
                val problem = intProblem(
                    Table(intArrayOf(0, 1), tuples, hi = if (interval) tuples else null),
                    IntDomain(0, 1),
                    IntDomain(base, base + 2L),
                )

                val label = "hole-only-$base-$interval"
                val outcome = PropagationReasonOracle.assertReasonsImply(problem, label) { state ->
                    state.tightenIntMax(0, 0L)
                }

                assertEquals(Outcome.DEDUCTION, outcome)
            }
        }
    }

    @Test
    fun `a table sweep without undo logging should record coarse reasons after a no-op column`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            for (interval in listOf(false, true)) {
                val tuples = longArrayOf(
                    0, 0, base + 1L,
                    1, 0, base + 3L,
                    0, 1, base,
                    1, 1, base + 2L,
                    0, 1, base + 4L,
                )
                val problem = intProblem(
                    Table(intArrayOf(0, 1, 2), tuples, hi = if (interval) tuples else null),
                    IntDomain(0, 1),
                    IntDomain(0, 1),
                    IntDomain(base, base + 4L),
                )
                val state = PropagationState(problem, Assumptions.None)
                assertNull(state.runToFixpoint(allFactors = true))
                state.levelToDecisionVar.add(problem.numBoolVars + 1)
                state.currentLevel = 1
                check(state.tightenIntMax(1, 0L))

                assertNull(state.runToFixpoint(allFactors = false))

                assertEquals(IntDomain(0, 1), state.intDomains[0])
                assertEquals(base + 1L, state.intDomains[2].min)
                assertEquals(base + 3L, state.intDomains[2].max)
                assertFalse((base + 2L) in state.intDomains[2])
                val minReason = assertNotNull(state.intMinAntecedents[2])
                val maxReason = assertNotNull(state.intMaxAntecedents[2])
                val holeReason = assertNotNull(state.holeReasonFor(2, base + 2L))
                assertSame(minReason, maxReason)
                assertSame(minReason, holeReason)
                assertEquals(listOf(Triple(1, AtomKind.LE, 0L)), state.citedAtoms(minReason))
            }
        }
    }

    @Test
    fun `an interval column should share one lazy reason across bound tightening and interior exclusions`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            val tuples = longArrayOf(0, base + 1L, 0, base + 3L, 1, base, 1, base + 2L, 1, base + 4L)
            val problem = intProblem(
                Table(intArrayOf(0, 1), tuples, hi = tuples),
                IntDomain(0, 1),
                IntDomain(base, base + 4L),
            )
            val state = recordingState(problem, level = 1)
            check(state.tightenIntMax(0, 0L))
            state.currentFactor = 0

            assertTrue(state.factorAt(0).propagate(state, 0))

            val minReason = assertNotNull(state.intMinAntecedents[1])
            val maxReason = assertNotNull(state.intMaxAntecedents[1])
            val holeReason = assertNotNull(state.holeReasonFor(1, base + 2L))
            assertSame(minReason, maxReason)
            assertSame(minReason, holeReason)
            assertEquals(listOf(Triple(0, AtomKind.LE, 0L)), state.citedAtoms(minReason))
        }
    }
}
