package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class HeuristicBranchingTest {

    @Test
    fun `tiered VSIDS should keep integers secondary when cutoff equals Boolean count`() {
        val vsids = Vsids.tiered(priorityBoolCutoff = 2)
        val boolUnassigned = booleanArrayOf(true, true)
        val state = object : BranchingState {
            override val numBoolVars: Int = 2
            override val numIntVars: Int = 1
            override fun needsBoolDecision(variable: Int): Boolean = boolUnassigned[variable]
            override fun needsIntDecision(variable: Int): Boolean = true
        }
        val rng = Random(0)

        assertEquals(VarRef.Bool(0), vsids.pick(state, rng))
        vsids.onUnassign(VarRef.Bool(0))
        vsids.onConflict(VarRef.IntVar(0), BranchingConflict(intArrayOf(), intArrayOf(0)))

        val first = assertIs<VarRef.Bool>(vsids.pick(state, rng))
        boolUnassigned[first.varId] = false
        val second = assertIs<VarRef.Bool>(vsids.pick(state, rng))
        boolUnassigned[second.varId] = false
        assertEquals(setOf(0, 1), setOf(first.varId, second.varId))
        assertEquals(VarRef.IntVar(0), vsids.pick(state, rng))
    }

    @Test
    fun `tiered VSIDS should decide priority Booleans before higher activity secondary atoms`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 2)
        val session = SearchSession(emptyList(), atoms = atoms)
        val atom = assertNotNull(session.registerAtom(TestAtomDecision(1), TestAtomDecision(-1)))
        val atomVar = atom.positive.literal ushr 1
        val branching = HeuristicBooleanBranching(atoms, prioritizeSourceBools = true)
        session.openRun(numBoolVars = 2, booleanBranching = branching, observer = branching)

        branching.alternatives(session)
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(atom.positive.literal)))
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(1 shl 1)))

        assertEquals(listOf(1, 1), branching.splitVariables(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1 shl 1)))
        assertEquals(listOf(0, 0), branching.splitVariables(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        val atomSplit = assertNotNull(branching.alternatives(session))
        assertEquals(listOf(SearchDecision.Theory(atom.negative), SearchDecision.Theory(atom.positive)), atomSplit)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(atom.positive)))
        assertNull(branching.alternatives(session))

        session.popTo(2)
        val restoredSplit = assertNotNull(branching.alternatives(session))
        assertEquals(
            listOf(SearchDecision.Theory(atom.positive), SearchDecision.Theory(atom.negative)),
            restoredSplit,
        )
        val restoredDecision = (restoredSplit[0] as SearchDecision.Theory).decision as RegisteredTheoryDecision
        assertEquals(atomVar, restoredDecision.literal ushr 1)
    }

    @Test
    fun `untiered dynamic atom branching should allow bumped atoms ahead of source Booleans`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 2)
        val session = SearchSession(emptyList(), atoms = atoms)
        val atom = assertNotNull(session.registerAtom(TestAtomDecision(1), TestAtomDecision(-1)))
        val branching = HeuristicBooleanBranching(atoms, prioritizeSourceBools = false)
        session.openRun(numBoolVars = 2, booleanBranching = branching, observer = branching)

        branching.alternatives(session)
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(atom.positive.literal)))

        val split = assertNotNull(branching.alternatives(session))
        assertEquals(listOf(SearchDecision.Theory(atom.negative), SearchDecision.Theory(atom.positive)), split)
    }

    @Test
    fun `dynamic atom growth should preserve existing VSIDS activities and saved phases`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 2)
        val session = SearchSession(emptyList(), atoms = atoms)
        val branching = HeuristicBooleanBranching(atoms, prioritizeSourceBools = true)
        session.openRun(numBoolVars = 2, booleanBranching = branching, observer = branching)

        branching.alternatives(session)
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(1 shl 1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1 shl 1)))
        session.popTo(0)

        val registered = (1..24).map { id ->
            assertNotNull(session.registerAtom(TestAtomDecision(id), TestAtomDecision(-id)))
        }
        assertEquals(
            listOf(SearchDecision.Bool(1 shl 1), SearchDecision.Bool((1 shl 1) or 1)),
            branching.alternatives(session),
        )

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1 shl 1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        val targetAtom = registered.last()
        branching.alternatives(session)
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(targetAtom.positive.literal)))

        val split = assertNotNull(branching.alternatives(session))
        assertEquals(
            listOf(SearchDecision.Theory(targetAtom.negative), SearchDecision.Theory(targetAtom.positive)),
            split,
        )
    }

    @Test
    fun `tiered VSIDS should rescale both heaps without losing ordering`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 2)
        val session = SearchSession(emptyList(), atoms = atoms)
        val firstAtom = assertNotNull(session.registerAtom(TestAtomDecision(1), TestAtomDecision(-1)))
        val secondAtom = assertNotNull(session.registerAtom(TestAtomDecision(2), TestAtomDecision(-2)))
        val vsids = Vsids.tiered(priorityBoolCutoff = 2, decay = 0.5, rescaleThreshold = 4.0)
        val branching = HeuristicBooleanBranching(
            vsids,
            atoms.booleanCount,
            Random(0),
            ByteArray(atoms.booleanCount),
            atoms,
        )
        session.openRun(numBoolVars = 2, booleanBranching = branching, observer = branching)

        branching.alternatives(session)
        repeat(4) {
            branching.onConflict(null)
            branching.onLearnedConflict(asserting(intArrayOf(1 shl 1, secondAtom.positive.literal)))
        }

        assertEquals(listOf(1, 1), branching.splitVariables(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1 shl 1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        val atomSplit = assertNotNull(branching.alternatives(session))
        assertEquals(
            listOf(SearchDecision.Theory(secondAtom.negative), SearchDecision.Theory(secondAtom.positive)),
            atomSplit,
        )
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(secondAtom.negative)))
        val nextSplit = assertNotNull(branching.alternatives(session))
        assertEquals(
            listOf(SearchDecision.Theory(firstAtom.negative), SearchDecision.Theory(firstAtom.positive)),
            nextSplit,
        )
    }

    @Test
    fun `tiered VSIDS should pick a retracted primary variable ahead of open secondary variables`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 2)
        val session = SearchSession(emptyList(), atoms = atoms)
        val firstAtom = assertNotNull(session.registerAtom(TestAtomDecision(1), TestAtomDecision(-1)))
        val secondAtom = assertNotNull(session.registerAtom(TestAtomDecision(2), TestAtomDecision(-2)))
        val branching = HeuristicBooleanBranching(atoms, prioritizeSourceBools = true)
        session.openRun(numBoolVars = 2, booleanBranching = branching, observer = branching)

        branching.alternatives(session)
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(secondAtom.positive.literal)))
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(1 shl 1)))

        assertEquals(listOf(1, 1), branching.splitVariables(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1 shl 1)))
        assertEquals(listOf(0, 0), branching.splitVariables(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        val atomSplit = assertNotNull(branching.alternatives(session))
        assertEquals(
            listOf(SearchDecision.Theory(secondAtom.negative), SearchDecision.Theory(secondAtom.positive)),
            atomSplit,
        )
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(secondAtom.positive)))

        session.popTo(1)
        assertEquals(listOf(0, 0), branching.splitVariables(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        val secondAtomAgain = assertNotNull(branching.alternatives(session))
        assertEquals(
            listOf(SearchDecision.Theory(secondAtom.positive), SearchDecision.Theory(secondAtom.negative)),
            secondAtomAgain,
        )
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(secondAtom.positive)))
        val firstAtomSplit = assertNotNull(branching.alternatives(session))
        assertEquals(
            listOf(SearchDecision.Theory(firstAtom.negative), SearchDecision.Theory(firstAtom.positive)),
            firstAtomSplit,
        )

        assertIs<ComponentResult.Consistent>(session.restart())
        branching.onRestart(decisions = 3L)
        assertEquals(listOf(1, 1), branching.splitVariables(session))
    }

    @Test
    fun `tiered VSIDS should not rescan pinned primary variables on each secondary pick`() {
        val primaryCount = 400
        val secondaryCount = 400
        val vsids = Vsids.tiered(priorityBoolCutoff = primaryCount)
        val open = BooleanArray(primaryCount + secondaryCount) { it >= primaryCount }
        var primaryProbes = 0
        val state = object : BranchingState {
            override val numBoolVars: Int = open.size
            override val numIntVars: Int = 0

            override fun needsBoolDecision(variable: Int): Boolean {
                if (variable < primaryCount) primaryProbes++
                return open[variable]
            }

            override fun needsIntDecision(variable: Int): Boolean = false
        }
        val rng = Random(0)

        val pickedSecondary = HashSet<Int>(secondaryCount)
        for (step in 0 until secondaryCount) {
            val picked = assertIs<VarRef.Bool>(vsids.pick(state, rng))
            assertTrue(picked.varId >= primaryCount)
            open[picked.varId] = false
            pickedSecondary.add(picked.varId)
            if (step == secondaryCount / 2) {
                open[7] = true
                vsids.onUnassign(VarRef.Bool(7))
                val reopened = assertIs<VarRef.Bool>(vsids.pick(state, rng))
                assertEquals(7, reopened.varId)
                open[7] = false
            }
        }

        assertEquals(secondaryCount, pickedSecondary.size)
        assertNull(vsids.pick(state, rng))
        assertTrue(primaryProbes < primaryCount * 4, "expected linear primary probes, got $primaryProbes")
    }

    @Test
    fun `EMA search restart should wait for warmup and trigger on LBD spike`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 0.05,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 4,
        )
        policy.beginRun()

        repeat(3) {
            policy.recordConflict(lbd = 2, trailSize = 10)
            assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        }
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 10, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))

        policy.onRestart()
        policy.beginRun()
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        repeat(3) {
            policy.recordConflict(lbd = 10, trailSize = 10)
            assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        }
        policy.recordConflict(lbd = 10, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should block restarts on deep trails and clear on solution`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 0.05,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 2,
        )
        policy.beginRun()
        policy.recordConflict(lbd = 2, trailSize = 10)
        policy.recordConflict(lbd = 2, trailSize = 10)

        policy.recordConflict(lbd = 12, trailSize = 20)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 12, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))

        policy.onSolution()
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should debias slow LBD after an outlier first conflict`() {
        val policy = EmaSearchRestart()
        policy.beginRun()

        policy.recordConflict(lbd = 100, trailSize = 10)
        repeat(100) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        repeat(20) {
            policy.recordConflict(lbd = 20, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should debias slow trail average after an outlier first conflict`() {
        val policy = EmaSearchRestart()
        policy.beginRun()

        policy.recordConflict(lbd = 2, trailSize = 1_000)
        repeat(99) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }

        repeat(5) {
            policy.recordConflict(lbd = 20, trailSize = 40)
        }
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 20, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should unblock after a sustained deeper trail plateau`() {
        val policy = EmaSearchRestart()
        policy.beginRun()

        repeat(2_000) {
            policy.recordConflict(lbd = 10, trailSize = 100)
        }
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        policy.recordConflict(lbd = 50, trailSize = 300)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))

        var steps = 0
        while (steps < 200 && !policy.shouldRestart(decisionsThisRun = 1L)) {
            policy.recordConflict(lbd = 50, trailSize = 300)
            steps++
        }
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should reset fast LBD on restart`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 1.0 / 1_024.0,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 0,
        )
        policy.beginRun()

        repeat(30) {
            policy.recordConflict(lbd = 2, trailSize = 10)
        }
        repeat(5) {
            policy.recordConflict(lbd = 40, trailSize = 10)
        }
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))

        policy.onRestart()
        policy.beginRun()
        policy.recordConflict(lbd = 2, trailSize = 10)
        assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `EMA search restart should preserve conflict interval across beginRun resumes`() {
        val policy = EmaSearchRestart(
            fastAlpha = 0.5,
            slowAlpha = 0.05,
            restartMargin = 0.8,
            blockingFactor = 1.4,
            warmupConflicts = 4,
        )
        policy.beginRun()

        repeat(3) {
            policy.recordConflict(lbd = 2, trailSize = 10)
            assertFalse(policy.shouldRestart(decisionsThisRun = 1L))
        }

        policy.beginRun()
        policy.recordConflict(lbd = 20, trailSize = 10)
        assertTrue(policy.shouldRestart(decisionsThisRun = 1L))
    }

    @Test
    fun `search session should invoke clause exchange hooks without exporting imported or scoped clauses`() {
        val exported = mutableListOf<Pair<IntArray, Int>>()
        var closed = false
        var pendingImport: IntArray? = null
        val session = SearchSession(emptyList())
        session.attachClauseExchange(
            object : SearchClauseExchange {
                override fun onLearnedClause(literals: IntArray, lbd: Int) {
                    exported += literals.copyOf() to lbd
                }

                override fun onExchangeAtRoot(importClause: (IntArray) -> Unit) {
                    pendingImport?.let {
                        pendingImport = null
                        importClause(it)
                    }
                }

                override fun onClose() {
                    closed = true
                }
            },
        )
        assertIs<ComponentResult.Consistent>(session.initialize())

        session.learn(SearchExplanation(intArrayOf(0, 2)))
        assertEquals(1, exported.size)
        assertContentEquals(intArrayOf(0, 2), exported[0].first)

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(4)))
        session.beginBindingScope()
        session.learn(SearchExplanation(intArrayOf(1, 3)))
        session.popTo(0)
        session.endBindingScope()
        assertEquals(1, exported.size)

        pendingImport = intArrayOf(6)
        assertIs<ComponentResult.Consistent>(session.restart())
        assertEquals(true, session.boolValue(3))
        assertEquals(1, exported.size)

        session.releaseLearning()
        assertTrue(closed)
    }

    @Test
    fun `Luby search restart should follow the Luby sequence scaled by base`() {
        val policy = LubySearchRestart(base = 3L)
        val expected = listOf(3L, 3L, 6L, 3L, 3L, 6L, 12L)

        for (budget in expected) {
            policy.beginRun()
            assertEquals(false, policy.shouldRestart(budget - 1L))
            assertEquals(true, policy.shouldRestart(budget))
            policy.onRestart()
        }
    }

    @Test
    fun `hinted heuristic branching should fall back to saved phase when hints have no preference`() {
        val session = SearchSession(emptyList())
        val branching = HeuristicBooleanBranching(Vsids(), numBoolVars = 2)
        session.openRun(numBoolVars = 2, booleanBranching = branching)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(2)))
        session.popTo(0)

        val hinted = HintedBooleanBranching(branching) { variable -> if (variable == 0) false else null }

        assertEquals(listOf(SearchDecision.Bool(1), SearchDecision.Bool(0)), hinted.alternatives(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertEquals(listOf(SearchDecision.Bool(2), SearchDecision.Bool(3)), hinted.alternatives(session))
    }

    @Test
    fun `heuristic branching should offer the false polarity before the true one`() {
        val session = SearchSession(emptyList())
        val branching = HeuristicBooleanBranching(Vsids(), numBoolVars = 1)

        val split = branching.alternatives(session)

        assertEquals(listOf(SearchDecision.Bool(1), SearchDecision.Bool(0)), split)
    }

    @Test
    fun `heuristic branching should split the failed decision variable when no clause was learned`() {
        val session = SearchSession(emptyList())
        val branching = HeuristicBooleanBranching(Vsids(), numBoolVars = 4)
        branching.alternatives(session)

        branching.onConflict(SearchDecision.Bool(2 shl 1))
        branching.onConflict(null)

        assertEquals(listOf(2, 2), branching.splitVariables(session))
    }

    @Test
    fun `heuristic branching should re-offer a freed variable ahead of one no conflict touched`() {
        val session = SearchSession(emptyList())
        val branching = HeuristicBooleanBranching(Vsids(), numBoolVars = 4)
        session.openRun(numBoolVars = 4, booleanBranching = branching)
        branching.alternatives(session)
        branching.onConflict(null)
        branching.onLearnedConflict(asserting(intArrayOf(3 shl 1)))
        assertEquals(listOf(3, 3), branching.splitVariables(session))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3 shl 1)))

        session.popTo(0)

        assertEquals(listOf(3, 3), branching.splitVariables(session))
    }

    @Test
    fun `heuristic branching should report no split once every Boolean is assigned`() {
        val session = SearchSession(emptyList())
        val branching = HeuristicBooleanBranching(Vsids(), numBoolVars = 1)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(0)))

        assertNull(branching.alternatives(session))
    }

    @Test
    fun `heuristic branching should find a model when the first branch conflicts`() {
        val session = SearchSession(
            listOf(ClauseSearchComponent(listOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 3))))),
        )
        val branching = HeuristicBooleanBranching(Vsids(), numBoolVars = 3)
        assertIs<ComponentResult.Consistent>(session.initialize())

        val result = session.solve(numBoolVars = 3, booleanBranching = branching, observer = branching)

        assertIs<SearchResult.Satisfied>(result)
        assertEquals(true, session.boolValue(0))
    }

    private fun HeuristicBooleanBranching.splitVariables(context: SearchContext): List<Int>? =
        alternatives(context)?.map { (it as SearchDecision.Bool).literal ushr 1 }

    private fun asserting(literals: IntArray): SearchLearnedConflict = object : SearchLearnedConflict {
        override val decisionLevel: Int = 0
        override val asserting: Boolean = true
        override val lbd: Int = 1
        override val guardLiterals: IntArray = literals
        override val decisionLevels: IntArray = IntArray(0)
        override fun apply(session: SearchSession): SearchLearnedConflictResult = SearchLearnedConflictResult.Resume
    }

    private data class TestAtomDecision(val tag: Int) : SearchTheoryDecision
}
