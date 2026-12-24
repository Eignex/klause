package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SearchLearningTest {
    @Test
    fun `default count cap should retire eligible clauses across small funded windows`() {
        val cap = 4_000
        val grant = 512L
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = cap, glueLbd = 0,
            reclamationWork = grant))
        val host = SearchSession(emptyList())
        host.push(SearchDecision.Bool(0))
        repeat(3) { learning.learn(intArrayOf(0, (it + 1) * 2), host) }
        assertIs<ComponentResult.Consistent>(learning.propagate(host, IntArrayList()))
        repeat(cap) { learning.learn(intArrayOf((it + 4) * 2), host) }

        repeat(40) {
            var charged = 0L
            learning.onRestart({ false }) { charged++ }
            assertTrue(charged <= grant)
        }

        assertEquals(cap, learning.size)
        assertEquals(3L, learning.snapshot().dropped)
    }

    @Test
    fun `count windows should preserve retirement progress across appended clauses`() {
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = 4, glueLbd = 0,
            reclamationWork = 512L))
        val host = SearchSession(emptyList())
        repeat(10) { learning.learn(intArrayOf(it * 4, it * 4 + 2), host) }
        learning.propagate(host, IntArrayList())

        repeat(20) {
            learning.onRestart()
            learning.learn(intArrayOf((it + 10) * 4, (it + 10) * 4 + 2), host)
            learning.propagate(host, IntArrayList())
        }
        val duringGrowth = learning.snapshot().dropped
        repeat(128) { learning.onRestart() }

        assertTrue(duringGrowth > 0L)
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
        learning.propagate(host, IntArrayList())

        learning.onRestart({ learning.size < 8 })
        val partial = learning.size
        repeat(128) { learning.onRestart() }

        assertEquals(7, partial)
        assertEquals(0, learning.size)
        assertEquals(0L, restartWork(learning))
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
    fun `a cancelled count reduction should retire nothing`() {
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = 0, glueLbd = 0))
        val host = SearchSession(emptyList())
        repeat(3) { learning.learn(intArrayOf(it * 4, it * 4 + 2), host) }
        assertIs<ComponentResult.Consistent>(learning.propagate(host, IntArrayList()))

        learning.onRestart({ true })

        assertEquals(3, learning.size)
        assertEquals(0L, learning.snapshot().dropped)
    }

    @Test
    fun `release should drop shared clauses and copied reasons while preserving lifecycle counts`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.push(SearchDecision.Bool(1))
        val lifecycle = session.learnedLifecycle()
        val watchVisits = session.learnedClauseStats().watchVisits

        session.releaseLearning()

        assertEquals(0, session.learnedClauseCount)
        assertEquals(null, session.reasonFor(1))
        assertEquals(lifecycle, session.learnedLifecycle())
        assertEquals(watchVisits, session.learnedClauseStats().watchVisits)
    }

    @Test
    fun `cancellation should preserve pending learning until the search resumes`() {
        var cancelled = false
        val session = initializedSession(cancellation = ExecutionControl { cancelled })
        val run = session.openRun(1, lifecycle = pauseOnCancellation)
        session.learn(SearchExplanation(intArrayOf(0)))
        cancelled = true
        assertIs<SearchRunEvent.Paused>(run.next())
        assertEquals(null, session.learnedLifecycle()["learningClauseConsumed"])

        cancelled = false
        assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(true, session.boolValue(0))
        assertEquals(1L, session.learnedLifecycle()["learningClauseConsumed"])
    }

    @Test
    fun `learned clause should imply its last unfalsified literal`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(0, 2, 4)))

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))

        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `learned clause should conflict when propagation falsifies every literal`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.learn(SearchExplanation(intArrayOf(0, 3)))

        val result = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(1)))

        assertEquals(setOf(0, 3), result.explanation?.literals?.toSet())
    }

    @Test
    fun `learned clause should imply again after its watches are refalsified in another order`() {
        val session = SearchSession(emptyList())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        session.learn(SearchExplanation(intArrayOf(0, 2, 4)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        session.popTo(0)

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(5)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))

        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `learned unit clause should be reimplied after the level that learned it is retracted`() {
        val session = SearchSession(emptyList())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        session.learn(SearchExplanation(intArrayOf(0)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        session.popTo(0)
        assertEquals(null, session.boolValue(0))

        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `permuted explanation should not enter the database twice`() {
        val session = SearchSession(emptyList())

        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.learn(SearchExplanation(intArrayOf(2, 0)))

        assertEquals(1, session.learnedClauseCount)
    }

    @Test
    fun `restart reduction over the learned database cap should keep glue clauses`() {
        listOf(0 to 1, 1 to 2).forEach { (glueLbd, expectedCount) ->
            val session = SearchSession(
                emptyList(),
                learnedDb = SearchLearnedDbParams(maxClauses = 1, glueLbd = glueLbd),
            )
            session.learn(SearchExplanation(intArrayOf(0, 2)))
            session.learn(SearchExplanation(intArrayOf(4, 6)))
            assertIs<ComponentResult.Consistent>(session.propagate())

            assertIs<ComponentResult.Consistent>(session.restart())

            assertEquals(expectedCount, session.learnedClauseCount, "glueLbd=$glueLbd")
        }
    }

    @Test
    fun `learned clause telemetry should record a reduction at its restart boundary`() {
        val session = SearchSession(
            emptyList(),
            learnedDb = SearchLearnedDbParams(maxClauses = 1, glueLbd = 0),
        )
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.learn(SearchExplanation(intArrayOf(4, 6)))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertIs<ComponentResult.Consistent>(session.restart())

        val stats = session.learnedClauseStats()
        assertEquals(2L, stats.learned)
        assertEquals(1L, stats.restarts)
        assertEquals(1L, stats.reductions)
        assertEquals(1L, stats.dropped)
        assertEquals(1L, stats.retained)
        assertEquals(2L, stats.peakRetained)
    }

    @Test
    fun `glue should count the distinct learned clauses spanning at most two levels`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(6, 8)))
        session.learn(SearchExplanation(intArrayOf(6, 8)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(5)))

        session.learn(SearchExplanation(intArrayOf(0, 2, 4)))

        assertEquals(1L, session.glueClauseCount)
    }

    @Test
    fun `root fixings should count only the Booleans assigned below every decision`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(0)))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))

        assertEquals(1, session.rootFixedCount)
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
    fun `lifecycle counts should distinguish duplicate construction and first consumption`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.learn(SearchExplanation(intArrayOf(2, 0)))
        session.push(SearchDecision.Bool(1))
        session.popTo(0)

        session.push(SearchDecision.Bool(1))

        assertEquals(true, session.boolValue(1))
        assertEquals(mapOf("learningClauseConstructed" to 2L, "learningClauseAdmitted" to 1L,
            "learningClauseAsserted" to 1L, "learningClauseConsumed" to 1L), session.learnedLifecycle())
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
        assertEquals(1001L, session.learnedLifecycle()["learningClauseRetired"])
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
    fun `growth past the count cap should release the excess within the production grant`() {
        val cap = 4000
        val excess = 500
        val params = SearchLearnedDbParams(maxClauses = cap, glueLbd = 0)
        val learning = SearchLearning(params)
        val host = SearchSession(emptyList())
        repeat(cap + excess) { learning.learn(intArrayOf(it * 4, it * 4 + 2), host) }
        assertIs<ComponentResult.Consistent>(learning.propagate(host, IntArrayList()))

        repeat(excess / 10) {
            var charged = 0L
            learning.onRestart({ false }) { charged++ }
            assertTrue(charged <= params.reclamationWork)
        }

        assertEquals(cap, learning.size)
        assertEquals(excess.toLong(), learning.snapshot().dropped)
        assertEquals(0L, restartWork(learning))
    }

    @Test
    fun `clauses appended during unfinished release should be released by later restarts`() {
        val learning = SearchLearning(SearchLearnedDbParams(maxClauses = 0, glueLbd = 0))
        val host = SearchSession(emptyList())

        repeat(4) { round ->
            repeat(250) { learning.learn(intArrayOf((round * 250 + it) * 4, (round * 250 + it) * 4 + 2), host) }
            learning.propagate(host, IntArrayList())
            learning.onRestart()
        }
        val growing = learning.size
        repeat(200) { learning.onRestart() }

        assertTrue(growing > 0)
        assertEquals(0, learning.size)
        assertEquals(0L, restartWork(learning))
    }

    // Work one restart charges: none once every retired clause is released and the store is within its cap.
    private fun restartWork(learning: SearchLearning): Long {
        var charged = 0L
        learning.onRestart({ false }) { charged++ }
        return charged
    }
}
