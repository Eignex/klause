package com.eignex.klause.portfolio

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SharedClausePoolPbRowTest {
    @Test
    fun `short learned PB rows should share across arms and credit peer uses`() {
        for (native in listOf(false, true)) {
            val problem = Problem(6, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(5, true), Lit.make(5, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            val tally = ContributionTally()
            val producerExchange = PoolClauseExchange(pool, origin = 1, tally = tally)
            val consumerExchange = PoolClauseExchange(pool, origin = 2, tally = tally)
            val producer = PropagationSession(problem, nativeSat = native, pbLearning = true)
            assertEquals(native, producer.usesNativeSat)
            // 2·x0 + 2·x1 + x2 >= 3 (limit = 2): falsifying either x0 or x1 forces the other two.
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    longArrayOf(2L, 2L, 1L),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    degree = 3L,
                    lbd = 2,
                ),
            )

            producerExchange.onSearchEnd(producer)
            val consumer = PropagationSession(problem, nativeSat = native, pbLearning = false)
            consumerExchange.onSearchStart(consumer)
            assertIs<PropagationResult.Implied>(consumer.pinBool(0, false))
            assertEquals(true, consumer.boolValue(1))
            assertEquals(true, consumer.boolValue(2))

            consumer.popToLevel(0)
            assertIs<PropagationResult.Implied>(consumer.pinBool(1, false))
            assertEquals(true, consumer.boolValue(0))
            assertEquals(true, consumer.boolValue(2))

            consumerExchange.onSearchEnd(consumer)
            val credited = HashMap<Pair<Contribution, Int>, Double>()
            tally.drain { kind, origin, amount -> credited[kind to origin] = amount }
            assertEquals(mapOf((Contribution.Clause to 1) to 1.0), credited)
        }
    }

    @Test
    fun `wide learned PB rows should share across both lanes`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        for (native in listOf(false, true)) {
            val problem = Problem(5, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(4, true), Lit.make(4, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            val producer = PropagationSession(problem, nativeSat = native, pbLearning = true)
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    arrayOf(scale * bigIntOf(2), scale * bigIntOf(2), scale),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    scale * bigIntOf(3),
                    lbd = 2,
                ),
            )

            PoolClauseExchange(pool, origin = 1).onSearchEnd(producer)
            val consumer = PropagationSession(problem, nativeSat = native, pbLearning = false)
            PoolClauseExchange(pool, origin = 2).onSearchStart(consumer)
            assertIs<PropagationResult.Implied>(consumer.pinBool(0, false))

            assertEquals(true, consumer.boolValue(1))
            assertEquals(true, consumer.boolValue(2))
        }
    }

    @Test
    fun `long learned PB rows should export a weakened clausal projection when the heaviest prefix suffices`() {
        for (native in listOf(false, true)) {
            val problem = Problem(8, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(7, true), Lit.make(7, false)))))
            val pool = SharedClausePool(shareMaxLbd = 6, shareMaxLen = 4, booleanOnly = true)
            val producer = PropagationSession(problem, nativeSat = native, pbLearning = true)
            // 5·x0 + 4·x1 + x2 + x3 + x4 + x5 >= 7 (total = 13, limit = 6, len = 6 > 4):
            // heaviest prefix 5 + 4 = 9 > 6 implies (x0 ∨ x1).
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    longArrayOf(1L, 4L, 1L, 1L, 5L, 1L),
                    intArrayOf(
                        Lit.make(4, true), Lit.make(1, true), Lit.make(2, true),
                        Lit.make(3, true), Lit.make(0, true), Lit.make(5, true),
                    ),
                    degree = 7L,
                    lbd = 3,
                ),
            )
            // Uniform long row x0 + x1 + x2 + x3 + x4 + x5 >= 1 (limit = 5): no 4-literal prefix exceeds 5.
            assertIs<PropagationResult.Implied>(
                producer.addLearnedPb(
                    longArrayOf(1L, 1L, 1L, 1L, 1L, 1L),
                    intArrayOf(
                        Lit.make(0, false), Lit.make(1, false), Lit.make(2, false),
                        Lit.make(3, false), Lit.make(4, false), Lit.make(5, false),
                    ),
                    degree = 1L,
                    lbd = 3,
                ),
            )

            PoolClauseExchange(pool, origin = 1).onSearchEnd(producer)
            val drained = pool.drainSince(0).clauses
            assertEquals(1, drained.size)
            assertNull(drained.single().pb)
            assertEquals(setOf(Lit.make(0, true), Lit.make(1, true)), drained.single().boolLits.toSet())

            val consumer = PropagationSession(problem, nativeSat = native)
            PoolClauseExchange(pool, origin = 2).onSearchStart(consumer)
            assertIs<PropagationResult.Implied>(consumer.pinBool(0, false))
            assertEquals(true, consumer.boolValue(1))
        }
    }

    @Test
    fun `PB sharing keys should be order independent and distinct from clauses over the same literals`() {
        val clause = SharedClause(intArrayOf(0, 2, 4), LongArray(0), lbd = 2)
        val pbA = SharedClause.compactPb(intArrayOf(0, 2, 4), longArrayOf(2L, 1L, 1L), degree = 2L, lbd = 2)
        val pbReordered = SharedClause.compactPb(intArrayOf(4, 0, 2), longArrayOf(1L, 2L, 1L), degree = 2L, lbd = 2)
        val pbHigherDegree = SharedClause.compactPb(intArrayOf(0, 2, 4), longArrayOf(2L, 1L, 1L), degree = 3L, lbd = 2)

        assertEquals(pbA.key, pbReordered.key)
        assertNotEquals(clause.key, pbA.key)
        assertNotEquals(pbA.key, pbHigherDegree.key)

        val pool = SharedClausePool(booleanOnly = true)
        assertEquals(3, pool.publish(listOf(clause, pbA, pbReordered, pbHigherDegree)))
    }

    @Test
    fun `conditioned exchanges should withhold permanent learned PB rows`() {
        for (native in listOf(false, true)) {
            val problem = Problem(5, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(4, true), Lit.make(4, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            val exchange = PoolClauseExchange(pool, conditioned = true)
            val session = PropagationSession(problem, nativeSat = native, pbLearning = true)
            assertIs<PropagationResult.Implied>(
                session.addLearnedPb(
                    longArrayOf(2L, 2L, 1L),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    degree = 3L,
                    lbd = 1,
                    permanent = true,
                ),
            )

            exchange.onSearchStart(session)

            assertTrue(pool.drainSince(0).clauses.isEmpty())
        }
    }

    @Test
    fun `interrupted wide PB import should flag cancellation and defer the row`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val widePb = SharedClause.exactPb(
            intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
            arrayOf(scale * bigIntOf(2), scale * bigIntOf(2), scale),
            scale * bigIntOf(3),
            lbd = 2,
        )
        for (native in listOf(false, true)) {
            val problem = Problem(5, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(4, true), Lit.make(4, false)))))
            val pool = SharedClausePool(booleanOnly = true)
            pool.publish(listOf(widePb), origin = 1)
            val exchange = PoolClauseExchange(pool, origin = 2)
            val consumer = PropagationSession(problem, nativeSat = native)
            consumer.withWorkLimit(0L) {
                exchange.onRestart(consumer)
            }
            assertTrue(consumer.fixpointCancelled)
            assertEquals(0, consumer.learnedClauseCount)
            assertEquals(0, nativePbRowCount(consumer))

            exchange.onRestart(consumer)
            assertEquals(1, if (native) nativePbRowCount(consumer) else consumer.learnedClauseCount)

            val fresh = PropagationSession(problem, nativeSat = native)
            exchange.onSearchStart(fresh)
            assertIs<PropagationResult.Implied>(fresh.pinBool(0, false))
            assertEquals(true, fresh.boolValue(1))
            assertEquals(true, fresh.boolValue(2))
        }
    }

    private fun nativePbRowCount(session: PropagationSession): Int =
        session.explanationState.nativeEngine?.pbRows?.count ?: 0
}
