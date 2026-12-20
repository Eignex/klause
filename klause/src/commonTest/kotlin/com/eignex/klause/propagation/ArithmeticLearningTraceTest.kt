package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchConflictResolution
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchSession
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ArithmeticLearningTraceTest {
    @Test
    fun `focused capture should retain branch attempts within its allowance`() {
        for (family in listOf("integer", "pb")) {
            for (kind in listOf("traversal.pick", "traversal.attempt")) {
                val trace = ArithmeticLearningTrace(maxEvents = 4, maxWords = 16).apply {
                    captureFirstInteger = family == "integer"
                    captureFirstPb = family == "pb"
                }
                trace.stored(4, family)
                trace.record(kind, 1)
                repeat(8) { trace.record(kind, 2) }

                trace.pin(4, 0, 2, "upper", 2)
                trace.record(kind, 3)

                assertEquals(4, trace.events.size)
                assertContentEquals(longArrayOf(1, 3), trace.events.filter { it.kind == kind }
                    .map { it.data[0] }.toLongArray())
                assertEquals(8L, trace.omittedObservations)
                assertFalse(trace.truncated)
            }
        }
    }

    @Test
    fun `focused capture should retain a derivation and later consumers within its allowance`() {
        val state = PropagationState(Problem(0, 1, arrayOf(IntDomain(0, 6)), emptyArray()), Assumptions.None)
        val row = requireNotNull(IntegerConflictRow.source(LinearPropagator(intArrayOf(), intArrayOf(0),
            longArrayOf(1), intArrayOf(0), LinearOp.LE, 6), useLo = true))
        val trace = ArithmeticLearningTrace().apply { captureFirstInteger = true }
        trace.record("prefix", 1)
        trace.beginConflict(0, 1, 0)
        trace.row("integer.derived", row, state)
        trace.stored(4, "integer")
        trace.pin(4, 0, 1, "upper", 1)
        trace.record("traversal.pick", 2)
        repeat(2_000) {
            trace.beginConflict(0, 2, 0)
            trace.record("traversal.pick", 2)
        }

        trace.pin(4, 0, 2, "upper", 2)
        trace.remap(3, intArrayOf(-1, -1))

        assertTrue(trace.events.any { it.kind == "integer.derived.endpoint" })
        assertContentEquals(longArrayOf(1, 2), trace.events.filter { it.kind == "consumer.upper" }
            .map { it.data[3] }.toLongArray())
        assertEquals(1, trace.events.count { it.kind == "traversal.pick" })
        assertEquals(-1L, trace.events.last().data[2])
        assertEquals(1L, trace.discardedWindows)
        assertTrue(trace.omittedObservations >= 2_000L)
        assertFalse(trace.truncated)
    }

    @Test
    fun `capture should own payloads and stop at its word allowance`() {
        val trace = ArithmeticLearningTrace(maxEvents = 4, maxWords = 3)
        val payload = longArrayOf(1, 2)
        trace.record("seed", *payload)
        payload[0] = 9

        trace.record("overflow", 3, 4)
        repeat(10) { trace.record("later", 5) }

        assertContentEquals(longArrayOf(1, 2), trace.events.single().data)
        assertEquals(2, trace.words)
        assertTrue(trace.truncated)
        assertEquals("words", trace.truncationCause)
    }

    @Test
    fun `bounded capture should preserve conflict fallback and later row deduction`() {
        val work = mutableListOf<Long>()
        for (capture in 0..3) {
            val native = PropagationSession(Problem(0, 3,
                arrayOf(IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 24)), arrayOf(
                    Linear(intArrayOf(2, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
                    Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
                )), pbLearning = false).apply { enableIntegerRowLearning() }
            val trace = ArithmeticLearningTrace().apply {
                captureFirstInteger = capture >= 2
                captureFirstIntegerAttachment = capture == 3
            }
            if (capture != 0) native.explanationState.arithmeticLearningTrace = trace
            val cp = CpSearchComponent(native)
            val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(shared.initialize())
            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(2, 7)))
            assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.IntAtLeast(0, 2)))
            val learned = assertIs<SearchConflictResolution.Backjump>(cp.resolveConflict(shared)).conflict
            shared.popTo(learned.decisionLevel)
            assertIs<SearchLearnedConflictResult.Resume>(learned.apply(shared))
            shared.popTo(0)

            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(2, 11)))

            assertEquals(2L, native.intDomain(0).max)
            assertTrue(native.learnedLifecycle().getValue("learningIntegerAdmitted") > 0L)
            assertTrue(native.learnedLifecycle().getValue("learningIntegerConsumed") > 0L)
            work.add(native.explanationState.work)
            if (capture != 0) {
                assertTrue(trace.events.any { it.kind == "analysis.seed-endpoint" })
                assertTrue(trace.events.any { it.kind == "integer.pivot-row" })
                assertTrue(trace.events.any { it.kind == "integer.fallback" })
                assertTrue(trace.events.any { it.kind == "analysis.mapped-target" })
                assertTrue(trace.events.any { it.kind == "consumer.upper" && it.data[3] == 2L })
                assertFalse(trace.truncated)
            }
            if (capture == 3) {
                val kinds = trace.events.map { it.kind }
                assertTrue(kinds.indexOf("attachment.begin") < kinds.indexOf("attachment.row"))
                val end = kinds.indexOf("attachment.clause")
                assertTrue(end > kinds.indexOf("attachment.row"))
                assertTrue(trace.events.any {
                    it.kind == "attachment.row.upper" && it.data[0] == 0L && it.data[2] == 1L
                })
                assertTrue(trace.events.drop(end + 1).any { it.kind == "consumer.upper" && it.data[3] == 2L })
            }
        }
        assertEquals(1, work.distinct().size)
    }
}
