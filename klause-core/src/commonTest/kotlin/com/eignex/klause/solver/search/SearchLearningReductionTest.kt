package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SearchLearningReductionTest {
    @Test
    fun `default count cap should retire eligible clauses across small funded windows`() {
        val cap = 4_000
        val grant = 512L
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = cap, glueLbd = 0,
            reclamationWork = grant))
        val host = SearchSession(emptyList())
        host.push(SearchDecision.Bool(0))
        repeat(3) { learning.learn(intArrayOf(0, (it + 1) * 2), host) }
        assertIs<ComponentResult.Consistent>(learning.propagate(host, SearchTrail()))
        repeat(cap) { learning.learn(intArrayOf((it + 4) * 2), host) }

        repeat(40) {
            var charged = 0L
            learning.onRestart({ false }) { charged += it }
            assertTrue(charged <= grant)
        }

        assertEquals(cap, learning.size)
    }

    @Test
    fun `count windows should preserve retirement progress across appended clauses`() {
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = 4, glueLbd = 0,
            reclamationWork = 512L))
        val host = SearchSession(emptyList())
        repeat(10) { learning.learn(intArrayOf(it * 4, it * 4 + 2), host) }
        learning.propagate(host, SearchTrail())

        repeat(20) {
            learning.onRestart()
            learning.learn(intArrayOf((it + 10) * 4, (it + 10) * 4 + 2), host)
            learning.propagate(host, SearchTrail())
        }
        val afterGrowth = learning.size
        repeat(128) { learning.onRestart() }

        assertTrue(afterGrowth < 30)
        assertEquals(4, learning.size)
    }

    @Test
    fun `a retired clause should be relearnable before its old payload release finishes`() {
        val session = SearchSession(emptyList(), learnedDb = SearchLearnedDbParams(maxClauses = 0,
            glueLbd = 0, reclamationWork = 512L))
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.propagate()
        session.restart()

        session.learn(SearchExplanation(intArrayOf(2, 0)))
        session.push(SearchDecision.Bool(1))

        assertEquals(1, session.learnedClauseCount)
        assertEquals(0L, session.learnedClauseStats().relearned)
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `cancellation after one retirement should leave the rest to later restarts`() {
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = 0, glueLbd = 0,
            reclamationWork = 512L))
        val host = SearchSession(emptyList())
        repeat(8) { learning.learn(intArrayOf(it * 4, it * 4 + 2), host) }
        learning.propagate(host, SearchTrail())

        learning.onRestart({ learning.size < 8 })
        val partial = learning.size
        repeat(128) { learning.onRestart() }

        assertEquals(7, partial)
        assertEquals(0, learning.size)
    }

    @Test
    fun `a count reduction should keep a pending assertion under any cleanup allowance`() {
        listOf(0L to 1_048_576L, 65_536L to 0L, 65_536L to 1_048_576L).forEach { (work, scratch) ->
            val learning = SearchLearning(SearchLearnedDbParams(
                maxClauses = 0, glueLbd = 0, reclamationWork = work, reclamationScratchBytes = scratch,
            ))
            learning.learn(intArrayOf(0, 2), SearchSession(emptyList()))

            learning.onRestart()

            assertEquals(1, learning.size)
        }
    }

    @Test
    fun `a count reduction should keep the clause behind a root assertion`() {
        val session = SearchSession(emptyList(), learnedDb = SearchLearnedDbParams(maxClauses = 0, glueLbd = 0))
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.learn(SearchExplanation(intArrayOf(1)))
        assertIs<ComponentResult.Consistent>(session.propagate())

        repeat(2) { assertIs<ComponentResult.Consistent>(session.restart()) }

        assertEquals(2, session.learnedClauseCount)
        assertEquals(true, session.boolValue(1))
        assertEquals(setOf(0, 2), requireNotNull(session.reasonFor(1)).literals.toSet())
    }

    @Test
    fun `reduction should keep the oldest clause when LBDs tie`() {
        val session = SearchSession(
            emptyList(),
            learnedDb = SearchLearnedDbParams(maxClauses = 1, glueLbd = 0),
        )
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.learn(SearchExplanation(intArrayOf(4, 6)))
        session.learn(SearchExplanation(intArrayOf(8, 10)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.restart())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))

        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `reduction should prefer lower LBD over insertion order`() {
        listOf(3, 10).forEach { levels ->
            val session = SearchSession(
                emptyList(),
                learnedDb = SearchLearnedDbParams(maxClauses = 1, glueLbd = 0),
            )
            for (variable in 0 until levels) {
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(variable * 2)))
            }
            session.learn(SearchExplanation(IntArray(levels) { it * 2 }))
            session.learn(SearchExplanation(intArrayOf(levels * 2, (levels + 1) * 2)))
            assertIs<ComponentResult.Consistent>(session.propagate())
            assertIs<ComponentResult.Consistent>(session.restart())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(levels * 2 + 1)))

            assertEquals(true, session.boolValue(levels + 1), "levels=$levels")
        }
    }

    @Test
    fun `growing shared retirement should leave copied historical reasons intact through sibling undo`() {
        val session = SearchSession(emptyList(), learnedDb = SearchLearnedDbParams(maxClauses = 0, glueLbd = 0))
        repeat(1000) { session.learn(SearchExplanation(intArrayOf(it * 4 + 8, it * 4 + 10))) }
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.push(SearchDecision.Bool(1))
        val reason = requireNotNull(session.reasonFor(1))

        repeat(40) { session.restart() }
        session.push(SearchDecision.Bool(0))

        assertEquals(0, session.learnedClauseCount)
        assertEquals(null, session.boolValue(1))
        assertEquals(setOf(0, 2), reason.literals.toSet())
    }

    @Test
    fun `a shared nonunit assertion should be restored over an unchanged root premise`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(1)))
        session.propagate()
        session.push(SearchDecision.Bool(4))
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.propagate()
        session.popTo(0)

        session.propagate()

        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `growth past the count cap should retire the excess within the production grant`() {
        val cap = 4000
        val excess = 500
        val params = SearchLearnedDbParams(maxClauses = cap, glueLbd = 0)
        val learning = SearchLearning(params)
        val host = SearchSession(emptyList())
        repeat(cap + excess) { learning.learn(intArrayOf(it * 4, it * 4 + 2), host) }
        assertIs<ComponentResult.Consistent>(learning.propagate(host, SearchTrail()))

        repeat(excess / 10) {
            var charged = 0L
            learning.onRestart({ false }) { charged += it }
            assertTrue(charged <= params.reclamationWork)
        }

        assertEquals(cap, learning.size)
    }

    @Test
    fun `LBD tier reduction should retire local clauses before middle tier and promote used clauses`() {
        val session = SearchSession(
            emptyList(),
            learnedDb = SearchLearnedDbParams(maxClauses = 1, glueLbd = 2),
        )
        // Establish 7 distinct decision levels so we can control clause LBD precisely.
        for (v in 0 until 7) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(v * 2)))
        }
        // Clause A: local tier (LBD 8 > 6), never used.
        val localUnused = intArrayOf(1, 3, 5, 7, 9, 11, 13, 20, 22)
        // Clause B: local tier (LBD 8 > 6), implies variable 8 and is promoted on use.
        val localUsed = intArrayOf(1, 3, 5, 7, 9, 11, 13, 16)
        // Clause C: middle tier (LBD 4 <= 6), never used.
        val midUnused = intArrayOf(1, 3, 5, 18, 24)

        session.learn(SearchExplanation(localUnused))
        session.learn(SearchExplanation(localUsed))
        session.learn(SearchExplanation(midUnused))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(8))

        assertIs<ComponentResult.Consistent>(session.restart())

        assertEquals(1, session.learnedClauseCount)
        for (v in 0 until 7) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(v * 2)))
        }
        assertEquals(true, session.boolValue(8))
    }

    @Test
    fun `compaction after retiring many clauses should keep live watches and deduplication intact`() {
        val session = SearchSession(
            emptyList(),
            learnedDb = SearchLearnedDbParams(maxClauses = 2, glueLbd = 2),
        )
        // Add 2 core glue clauses (LBD 1, protected) and 1200 reducible clauses (LBD 3 > glueLbd=2).
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.learn(SearchExplanation(intArrayOf(4)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(6)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(8)))
        for (i in 0 until 1200) {
            val fresh = (i + 10) * 2
            session.learn(SearchExplanation(intArrayOf(7, 9, fresh)))
        }
        assertIs<ComponentResult.Consistent>(session.propagate())

        repeat(4) { assertIs<ComponentResult.Consistent>(session.restart()) }

        assertEquals(2, session.learnedClauseCount)
        assertEquals(true, session.boolValue(2))
        // Surviving binary clause (0, 2) still propagates and deduplicates after compaction.
        session.learn(SearchExplanation(intArrayOf(2, 0)))
        assertEquals(2, session.learnedClauseCount)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `incremental reclamation should recycle clause slots and literal pool across small budgets`() {
        val grant = 256L
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = 2, glueLbd = 2, reclamationWork = grant))
        val host = SearchSession(emptyList())
        learning.learn(intArrayOf(0, 2), host)
        learning.learn(intArrayOf(4, 6), host)
        assertIs<ComponentResult.Consistent>(learning.propagate(host, SearchTrail()))
        assertIs<ComponentResult.Consistent>(host.push(SearchDecision.Bool(8)))
        assertIs<ComponentResult.Consistent>(host.push(SearchDecision.Bool(10)))
        for (i in 0 until 1200) {
            val base = (i + 10) * 4
            learning.learn(intArrayOf(9, 11, base, base + 2), host)
        }
        assertIs<ComponentResult.Consistent>(learning.propagate(host, SearchTrail()))
        host.popTo(0)

        repeat(200) {
            var charged = 0L
            learning.onRestart({ false }) { charged += it }
            assertTrue(charged <= grant)
        }

        assertEquals(2, learning.size)
        val slotsAfterReclaim = learning.allocatedClauseSlots
        val literalsAfterReclaim = learning.usedLiteralInts
        assertTrue(literalsAfterReclaim < 64)

        // Newly learned clauses must reuse recycled slots instead of growing allocatedClauseSlots.
        for (i in 0 until 50) {
            learning.learn(intArrayOf((i + 6000) * 2, (i + 6001) * 2), host)
        }
        assertEquals(slotsAfterReclaim, learning.allocatedClauseSlots)
    }

    @Test
    fun `repeated binding scopes should reclaim retired storage between neighborhoods`() {
        val learning = SearchLearning(SearchLearnedDbParams())
        val host = SearchSession(emptyList())
        learning.learn(intArrayOf(0, 2), host)
        assertIs<ComponentResult.Consistent>(learning.propagate(host, SearchTrail()))

        repeat(15) { round ->
            learning.beginBindingScope()
            for (i in 0 until 100) {
                val base = (round * 100 + i + 4) * 2
                learning.learn(intArrayOf(base, base + 2), host)
            }
            assertIs<ComponentResult.Consistent>(learning.propagate(host, SearchTrail()))
            learning.endBindingScope()
        }

        assertEquals(1, learning.size)
        assertTrue(learning.usedLiteralInts < 2000)
    }

    @Test
    fun `reclaiming pending rechecks should fund the queue before reusing its ids`() {
        val work = ArrayList<Long>()
        for (relearn in listOf(false, true)) {
            val params = SearchLearnedDbParams(
                maxClauses = 0, glueLbd = 0, reclamationWork = 64, reclamationScratchBytes = 64,
            )
            val learning = SearchLearning(params)
            val host = SearchSession(emptyList())
            val trail = SearchTrail()
            repeat(LEARNED_COMPACTION_MIN_RETIRED) { learning.learn(intArrayOf(0, 2 * it + 2), host) }
            learning.propagate(host, trail)
            if (relearn) {
                repeat(LEARNED_COMPACTION_MIN_RETIRED) { learning.learn(intArrayOf(0, 2 * it + 2), host) }
            }

            var charged = 0L
            repeat(500) { learning.onRestart { charged += it } }

            work.add(charged)
            assertEquals(0, learning.usedLiteralInts)
            learning.learn(intArrayOf(0, 2), host)
            assertIs<ComponentResult.Consistent>(learning.propagate(host, trail))
            assertEquals(LEARNED_COMPACTION_MIN_RETIRED, learning.allocatedClauseSlots)
        }
        assertTrue(work.last() > work.first())
    }

    @Test
    fun `learned clauses with more than three literals at deep levels should classify glue accurately`() {
        val session = SearchSession(emptyList())
        // Imply vars 100, 101 at level 70 (from var 69) and var 102 at level 75 (from var 74).
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(69 * 2, 100 * 2))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(69 * 2, 101 * 2))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(74 * 2, 102 * 2))))
        assertIs<ComponentResult.Consistent>(session.propagate())
        for (i in 0 until 80) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(i * 2 + 1)))
        }
        val glueBefore = session.glueClauseCount

        // Five distinct literals spanning only levels 70 and 75 must be classified as glue (LBD 2).
        session.learn(SearchExplanation(intArrayOf(69 * 2, 100 * 2 + 1, 101 * 2 + 1, 74 * 2, 102 * 2 + 1)))
        // Five distinct literals spanning five deep levels must not be classified as glue (LBD 5).
        session.learn(SearchExplanation(intArrayOf(64 * 2, 68 * 2, 72 * 2, 76 * 2, 79 * 2)))

        assertEquals(glueBefore + 1L, session.glueClauseCount)
    }
}
