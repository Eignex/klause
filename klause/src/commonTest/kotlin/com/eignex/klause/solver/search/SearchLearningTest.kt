package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SearchLearningTest {
    @Test
    fun `attaching a learned clause should preserve a reason supplied before propagation`() {
        val session = SearchSession(emptyList())
        session.push(SearchDecision.Bool(1))
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        session.implied(0, 2)

        session.propagate()

        assertContentEquals(intArrayOf(0, 2), session.reasonFor(1)?.literals)
    }

    @Test
    fun `rechecking a lemma should preserve the original implication reason order`() {
        val session = SearchSession(emptyList())
        val lemma = SearchExplanation(intArrayOf(0, 2))
        session.addLemma(lemma)
        session.push(SearchDecision.Bool(1))

        session.addLemma(lemma)

        assertContentEquals(intArrayOf(0, 2), session.reasonFor(1)?.literals)
    }

    @Test
    fun `a redundant implication should leave an existing decision without a reason`() {
        val session = SearchSession(emptyList())
        session.push(SearchDecision.Bool(0))
        session.addLemma(SearchExplanation(intArrayOf(0)))

        session.implied(0, 0)

        assertEquals(null, session.reasonFor(0))
    }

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
        learning.propagate(host, SearchTrail())

        repeat(20) {
            learning.onRestart()
            learning.learn(intArrayOf((it + 10) * 4, (it + 10) * 4 + 2), host)
            learning.propagate(host, SearchTrail())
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
            learning.onRestart({ false }) { charged++ }
            assertTrue(charged <= params.reclamationWork)
        }

        assertEquals(cap, learning.size)
        assertEquals(excess.toLong(), learning.snapshot().dropped)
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
    fun `dynamic atom permanent lemmas should branch without scanning satisfied prefixes`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(sourceBooleanCount = 0))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val vars = IntArray(40) { requireNotNull(session.allocateBoolean()) }
        // Chain of permanent lemmas: (x0 v x1), (~x0 v x2), ..., plus a blocking contradiction on x0=true, x1=false.
        for (i in 0 until vars.size - 1) {
            assertIs<ComponentResult.Consistent>(
                session.addLemma(SearchExplanation(intArrayOf(vars[i] shl 1, vars[i + 1] shl 1))),
            )
        }
        // Force x0 = false via (x0 v x1) and (~x0 v ~x1) and (~x0 v x1): x0 must be false, x1 must be true.
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf((vars[0] shl 1) or 1, (vars[1] shl 1) or 1))),
        )
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf((vars[0] shl 1) or 1, vars[1] shl 1))),
        )

        val result = assertIs<SearchResult.Satisfied>(session.solve(numBoolVars = 0))

        assertEquals(false, result.model.valueOf(SearchBoolValue(vars[0])))
        assertEquals(true, result.model.valueOf(SearchBoolValue(vars[1])))
        for (i in 0 until vars.size - 1) {
            val a = result.model.valueOf(SearchBoolValue(vars[i])) == true
            val b = result.model.valueOf(SearchBoolValue(vars[i + 1])) == true
            assertTrue(a || b)
        }
    }

    @Test
    fun `binding scope end should retire scoped clauses and keep pre binding and permanent clauses`() {
        val session = SearchSession(emptyList())
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(4)))
        session.beginBindingScope()
        session.learn(SearchExplanation(intArrayOf(6, 8)))
        session.learn(SearchExplanation(intArrayOf(10)))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(12, 14))))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(4, session.learnedClauseCount)

        session.popTo(0)
        session.endBindingScope()

        assertEquals(2, session.learnedClauseCount)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertEquals(true, session.boolValue(1))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(13)))
        assertEquals(true, session.boolValue(7))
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
            learning.onRestart({ false }) { charged++ }
            assertTrue(charged <= grant)
        }

        assertEquals(2, learning.size)
        assertTrue(learning.snapshot().reductions >= 1L)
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
    fun `ending an empty binding above root should keep permanent lemma cursor aligned with trail depth`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(sourceBooleanCount = 0))
        val a = session.allocateBoolean()!! shl 1
        val b = session.allocateBoolean()!! shl 1
        val x = session.allocateBoolean()!! shl 1
        val y = session.allocateBoolean()!! shl 1
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(a)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(b)))
        session.beginBindingScope()
        session.learn(SearchExplanation(intArrayOf(x, y)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        session.popTo(1)
        session.endBindingScope()

        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(x, y))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(x)))
        assertEquals(null, session.unassignedLemmaBranch())

        session.popTo(1)

        assertTrue(session.unassignedLemmaBranch() != null)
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
    fun `recheck should repair falsified watches so later falsification still implies the remaining literal`() {
        val session = SearchSession(emptyList())
        // Level 1: falsify literal 0 (var 0 = false), Level 2: falsify literal 2 (var 1 = false),
        // Level 3: falsify literal 4 (var 2 = false).
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(5)))
        // Attach permanent clause (0 \/ 2 \/ 4) while all literals are false: watches sit on 4@3 and 2@2,
        // with a deferred recheck queued for retracting below level 3.
        assertIs<ComponentResult.Conflict>(session.addLemma(SearchExplanation(intArrayOf(0, 2, 4))))

        // Retract to level 1 (so 2 and 4 are unassigned while 0 remains false at level 1), then propagate so
        // recheck runs and must move the falsified watch off 0 onto the two unassigned literals (2, 4).
        session.popTo(1)
        assertIs<ComponentResult.Consistent>(session.propagate())

        // Now falsifying literal 2 at level 2 must immediately imply literal 4 (var 2 = true).
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `recheck satisfied at a higher level should still defer recheck for lower backtracking`() {
        val session = SearchSession(emptyList())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(5)))
        assertIs<ComponentResult.Conflict>(session.addLemma(SearchExplanation(intArrayOf(0, 2, 4))))
        session.popTo(2)

        // Decide literal 4 true at level 3 before propagate drains the queued recheck: recheck sees 4=T@3, 2=F@2.
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(4)))

        // Retracting back to level 2 unassigns 4 while 0 and 2 remain false, so 4 must be implied at level 2.
        session.popTo(2)
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `relearning an already stored clause should still recheck and imply its unit literal`() {
        val session = SearchSession(emptyList())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(5)))
        assertIs<ComponentResult.Conflict>(session.addLemma(SearchExplanation(intArrayOf(0, 2, 4))))
        session.popTo(2)

        session.learn(SearchExplanation(intArrayOf(0, 2, 4)))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertEquals(1, session.learnedClauseCount)
        assertEquals(true, session.boolValue(2))
    }

    @Test
    fun `level zero satisfied unit clauses should stay true across backjumps without repropagating`() {
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { false },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(emptyList(), cancellation = control)
        val unitCount = 80
        for (i in 0 until unitCount) {
            assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(i * 2))))
        }
        assertIs<ComponentResult.Consistent>(session.propagate())

        val workBeforeBackjumps = charged
        val scratchVar = unitCount + 1
        repeat(20) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(scratchVar * 2)))
            session.popTo(0)
            assertIs<ComponentResult.Consistent>(session.propagate())
        }
        val backjumpWork = charged - workBeforeBackjumps

        // Root-satisfied units must not be re-walked on every backjump (80 * 20 = 1600 if re-walked).
        assertTrue(backjumpWork < 200L, "Expected level-0 units to skip backjump recheck, got work $backjumpWork")
        for (i in 0 until unitCount) {
            assertEquals(true, session.boolValue(i))
        }
    }

    @Test
    fun `root satisfied permanent lemmas should charge work once and not rescan across backtracks`() {
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { false },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(emptyList(), cancellation = control)
        val lemmaCount = 200
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0))))
        assertIs<ComponentResult.Consistent>(session.propagate())
        for (i in 1..lemmaCount) {
            assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0, i * 2))))
        }

        val unrelatedLit = (lemmaCount + 2) * 2
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(unrelatedLit)))
        val workBeforeFirstScan = charged
        assertEquals(null, session.unassignedLemmaBranch())
        val firstScanWork = charged - workBeforeFirstScan
        assertTrue(firstScanWork >= lemmaCount.toLong())
        session.popTo(0)

        val workBeforeRepeat = charged
        repeat(50) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(unrelatedLit)))
            assertEquals(null, session.unassignedLemmaBranch())
            session.popTo(0)
        }
        val repeatWork = charged - workBeforeRepeat
        assertTrue(repeatWork < lemmaCount.toLong())
    }

    @Test
    fun `permanent lemma cursor should preserve surviving non root witnesses and rewind retracted ones`() {
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { false },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(emptyList(), cancellation = control)
        val rootLemmaCount = 120
        val aLit = 2
        val bLit = 4
        val cLit = (rootLemmaCount + 4) * 2
        val dLit = (rootLemmaCount + 5) * 2

        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0))))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(aLit, bLit))))
        for (i in 0 until rootLemmaCount) {
            assertIs<ComponentResult.Consistent>(
                session.addLemma(SearchExplanation(intArrayOf(0, (i + 3) * 2))),
            )
        }
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(cLit, dLit))))

        // Level 1 satisfies (a \/ b); level 2 satisfies (c \/ d); root satisfies all middle lemmas.
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(aLit)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(cLit)))
        assertEquals(null, session.unassignedLemmaBranch())

        // Retracting to level 1 keeps (a \/ b) satisfied and must re-expose (c \/ d) without rescanning root lemmas.
        session.popTo(1)
        val workBeforeLevel1Branch = charged
        val level1Branch = requireNotNull(session.unassignedLemmaBranch())
        assertEquals(SearchDecision.Bool(cLit), level1Branch.first())
        assertTrue(charged - workBeforeLevel1Branch < 16L)

        // Retracting to level 0 must rewind past (a \/ b) so it is branched again.
        session.popTo(0)
        val level0Branch = requireNotNull(session.unassignedLemmaBranch())
        assertEquals(SearchDecision.Bool(aLit), level0Branch.first())
    }

    @Test
    fun `permanent lemma scan should poll cancellation and charge work on watch and witness fast paths`() {
        var cancelEnabled = false
        var polls = 0
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = {
                if (!cancelEnabled) return@ExecutionControl false
                polls++
                polls >= 2
            },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(emptyList(), cancellation = control)
        val lemmaCount = CANCELLATION_POLL_MAX_INTERVAL * 2
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        for (i in 1..lemmaCount) {
            assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0, i * 2))))
        }

        // True-watch fast path: poll cancellation and never report Feasible when cancelled mid-scan.
        cancelEnabled = true
        val workBeforeWatchScan = charged
        assertEquals(ComponentCheck.Indeterminate, session.check())
        assertTrue(polls >= 2)
        assertTrue(charged > workBeforeWatchScan)

        // Finish one uncancelled scan at level 1 to populate cached witnesses, then retract and re-assert at level 1.
        cancelEnabled = false
        assertEquals(null, session.unassignedLemmaBranch())
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        // Cached-witness fast path: poll cancellation, charge work, and keep check indeterminate.
        polls = 0
        cancelEnabled = true
        val workBeforeWitnessScan = charged
        assertEquals(ComponentCheck.Indeterminate, session.check())
        assertTrue(polls >= 2)
        assertTrue(charged > workBeforeWitnessScan)
    }

    @Test
    fun `shallow backtracks should skip level one deferred watch rechecks and charge work when due`() {
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = { false },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(emptyList(), cancellation = control)
        val lemmaCount = 200
        for (i in 1..lemmaCount) {
            assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(i * 2 + 1))))
        }
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        for (i in 1..lemmaCount) {
            assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0, i * 2))))
        }

        val unrelatedLit = (lemmaCount + 2) * 2
        val workBeforeShallowPops = charged
        repeat(50) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(unrelatedLit)))
            session.popTo(1)
        }
        val shallowPopWork = charged - workBeforeShallowPops

        val workBeforeDuePop = charged
        session.popTo(0)
        val duePopWork = charged - workBeforeDuePop
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertTrue(shallowPopWork < lemmaCount.toLong())
        assertTrue(duePopWork >= lemmaCount.toLong())
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `multi level deferred watch rechecks should drain only due levels and keep lower levels pending`() {
        val session = SearchSession(emptyList())
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(3))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(5))))
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0, 2))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(6)))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(6, 4))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(8)))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0, 4))))

        session.popTo(1)
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(3))
        assertEquals(null, session.boolValue(4))

        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(0))
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `due deferred watch rechecks should poll cancellation and resume without losing clauses`() {
        var cancelEnabled = false
        var polls = 0
        var charged = 0L
        val control = ExecutionControl(
            cancellationPredicate = {
                if (!cancelEnabled) return@ExecutionControl false
                polls++
                polls >= 2
            },
            accounting = WorkMeter { charged += it },
        )
        val session = SearchSession(emptyList(), cancellation = control)
        val lemmaCount = CANCELLATION_POLL_MAX_INTERVAL * 2
        for (i in 2 until lemmaCount + 2) {
            assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(i * 2 + 1))))
        }
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))
        for (i in 2 until lemmaCount + 2) {
            assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(0, i * 2))))
        }
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(2, 4))))

        session.popTo(0)
        cancelEnabled = true
        val workBeforePropagate = charged
        assertIs<ComponentResult.Indeterminate>(session.propagate())
        assertTrue(polls >= 2)
        assertTrue(charged > workBeforePropagate)
        assertEquals(null, session.boolValue(1))

        cancelEnabled = false
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(0))
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `sweeping retired deferred watch clauses should keep recycled clause ids sound`() {
        val session = SearchSession(emptyList())
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(3))))
        session.learn(SearchExplanation(intArrayOf(20, 22)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(10)))

        session.beginBindingScope()
        session.learn(SearchExplanation(intArrayOf(0, 2)))
        for (i in 0 until LEARNED_COMPACTION_MIN_RETIRED + 64) {
            val base = (i + 20) * 4
            session.learn(SearchExplanation(intArrayOf(base, base + 2)))
        }
        assertIs<ComponentResult.Consistent>(session.propagate())
        session.popTo(1)
        session.endBindingScope()

        session.learn(SearchExplanation(intArrayOf(24, 26)))
        assertIs<ComponentResult.Consistent>(session.propagate())
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.propagate())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(25)))
        assertEquals(true, session.boolValue(13))
    }
}
