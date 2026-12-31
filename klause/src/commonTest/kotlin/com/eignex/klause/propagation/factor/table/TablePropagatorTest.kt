package com.eignex.klause.propagation.factor.table

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.SurvivorsDomain
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class TablePropagatorTest {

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
}
