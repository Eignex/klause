package com.eignex.klause.solver.search

import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class WatchedLiteralPoolTest {
    private class RecordingWatchHost(
        private val stopAfterImplications: Int = Int.MAX_VALUE,
    ) : ClauseWatchHost {
        private val assigned = HashMap<Int, Boolean>()
        val impliedLiterals = ArrayList<Int>()
        val conflictedClauses = ArrayList<Int>()

        fun assignLiteral(literal: Int, value: Boolean) {
            assigned[literal ushr 1] = if ((literal and 1) == 0) value else !value
        }

        fun unassignLiteral(literal: Int) {
            assigned.remove(literal ushr 1)
        }

        override fun truth(literal: Int): Boolean? {
            val variableValue = assigned[literal ushr 1] ?: return null
            return if ((literal and 1) == 0) variableValue else !variableValue
        }

        override fun levelOf(literal: Int): Int = if (assigned.containsKey(literal ushr 1)) 1 else 0

        override fun implied(clause: Int, literal: Int): ComponentResult {
            impliedLiterals.add(literal)
            if (impliedLiterals.size >= stopAfterImplications) return ComponentResult.Indeterminate
            return ComponentResult.Consistent
        }

        override fun conflicted(clause: Int): ComponentResult {
            conflictedClauses.add(clause)
            return ComponentResult.Conflict(SearchExplanation(intArrayOf(clause)))
        }
    }

    private class TrailWatchHost(
        val trail: SearchTrail = SearchTrail(),
        private val assignImplied: Boolean = false,
    ) : ClauseWatchHost {
        val impliedLiterals = ArrayList<Int>()

        fun assignLiteral(literal: Int) {
            trail.assignBool(literal ushr 1, if ((literal and 1) == 0) 1 else 0, source = null, atoms = null)
        }

        override fun truth(literal: Int): Boolean? = when (trail.literalTruth(literal)) {
            1 -> true
            0 -> false
            else -> null
        }

        override fun levelOf(literal: Int): Int = trail.levelOf(literal)

        override fun implied(clause: Int, literal: Int): ComponentResult {
            impliedLiterals.add(literal)
            if (assignImplied && truth(literal) == null) assignLiteral(literal)
            return ComponentResult.Consistent
        }

        override fun conflicted(clause: Int): ComponentResult =
            ComponentResult.Conflict(SearchExplanation(intArrayOf(clause)))
    }

    private class WatchTieCase(
        val clause: IntArray,
        val trueLiterals: IntArray,
        val falseLiterals: IntArray,
        val expectedWatches: IntArray,
        val unwatched: Int,
    )

    @Test
    fun `first watch conflict should skip suffix compaction while a leading hole charges suffix compaction`() {
        val suffixCount = 2_000
        var charged = 0L
        val store = FlatLearnedClauseStore(glueLbd = 0, charge = WorkMeter { charged += it })
        val host = TrailWatchHost()
        val movable = store.add(intArrayOf(0, 6, 8), lbd = 1)
        val conflictClause = store.add(intArrayOf(0, 2), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(movable, host))
        assertIs<ComponentResult.Consistent>(store.attach(conflictClause, host))
        for (i in 0 until suffixCount) {
            val id = store.add(intArrayOf(0, (i + 5) * 2), lbd = 1)
            assertIs<ComponentResult.Consistent>(store.attach(id, host))
        }
        host.assignLiteral(1)
        host.assignLiteral(3)

        val beforeHoleConflict = charged
        assertIs<ComponentResult.Conflict>(store.propagate(0, host, host.trail))
        val holeConflictWork = charged - beforeHoleConflict

        val beforeNoHoleConflict = charged
        assertIs<ComponentResult.Conflict>(store.propagate(0, host, host.trail))
        val noHoleConflictWork = charged - beforeNoHoleConflict

        assertTrue(holeConflictWork >= suffixCount.toLong())
        assertTrue(noHoleConflictWork < 64L)

        val verifyHost = TrailWatchHost()
        verifyHost.assignLiteral(1)
        assertIs<ComponentResult.Consistent>(store.propagate(0, verifyHost, verifyHost.trail))
        assertEquals(suffixCount + 1, verifyHost.impliedLiterals.size)
        assertEquals(2, verifyHost.impliedLiterals[0])
        assertEquals((suffixCount + 4) * 2, verifyHost.impliedLiterals[suffixCount])
    }

    @Test
    fun `first watch binary conflict on a large list should preserve every remaining watch`() {
        val suffixCount = 4_000
        val store = WatchedClauseStore()
        val host = RecordingWatchHost()
        val firstClause = store.add(intArrayOf(0, 2))
        assertIs<ComponentResult.Consistent>(store.attach(firstClause, host))
        for (i in 0 until suffixCount) {
            val id = store.add(intArrayOf(0, (i + 2) * 2))
            assertIs<ComponentResult.Consistent>(store.attach(id, host))
        }
        host.assignLiteral(0, false)
        host.assignLiteral(2, false)

        repeat(4) {
            assertIs<ComponentResult.Conflict>(store.propagate(0, host))
        }
        host.unassignLiteral(2)
        assertIs<ComponentResult.Consistent>(store.propagate(0, host))

        assertEquals(4, host.conflictedClauses.size)
        assertEquals(suffixCount + 1, host.impliedLiterals.size)
        assertEquals(2, host.impliedLiterals[0])
        assertEquals(4, host.impliedLiterals[1])
        assertEquals((suffixCount + 1) * 2, host.impliedLiterals[suffixCount])
    }

    @Test
    fun `first watch non binary conflict should keep suffix watches intact`() {
        val store = WatchedClauseStore()
        val host = RecordingWatchHost()
        val conflictClause = store.add(intArrayOf(0, 2, 4))
        val tailA = store.add(intArrayOf(0, 6))
        val tailB = store.add(intArrayOf(0, 8))
        assertIs<ComponentResult.Consistent>(store.attach(conflictClause, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailA, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailB, host))
        host.assignLiteral(0, false)
        host.assignLiteral(2, false)
        host.assignLiteral(4, false)

        assertIs<ComponentResult.Conflict>(store.propagate(0, host))
        host.unassignLiteral(2)
        assertIs<ComponentResult.Consistent>(store.propagate(0, host))

        assertContentEquals(intArrayOf(2, 6, 8), host.impliedLiterals.toIntArray())
    }

    @Test
    fun `mixed watch move hole and early conflict should compact holes and preserve suffix order`() {
        val store = WatchedClauseStore()
        val host = RecordingWatchHost()
        val movableClause = store.add(intArrayOf(0, 4, 6))
        val conflictClause = store.add(intArrayOf(0, 2))
        val tailA = store.add(intArrayOf(0, 8))
        val tailB = store.add(intArrayOf(0, 10))
        assertIs<ComponentResult.Consistent>(store.attach(movableClause, host))
        assertIs<ComponentResult.Consistent>(store.attach(conflictClause, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailA, host))
        assertIs<ComponentResult.Consistent>(store.attach(tailB, host))
        host.assignLiteral(0, false)
        host.assignLiteral(2, false)

        assertIs<ComponentResult.Conflict>(store.propagate(0, host))
        host.unassignLiteral(2)
        assertIs<ComponentResult.Consistent>(store.propagate(0, host))

        assertContentEquals(intArrayOf(2, 8, 10), host.impliedLiterals.toIntArray())
        host.impliedLiterals.clear()
        host.assignLiteral(6, false)
        assertIs<ComponentResult.Consistent>(store.propagate(6, host))
        assertContentEquals(intArrayOf(4), host.impliedLiterals.toIntArray())
    }

    @Test
    fun `early indeterminate stop should preserve suffix watches with and without holes`() {
        for (withLeadingHole in listOf(false, true)) {
            val store = WatchedClauseStore()
            val stoppingHost = RecordingWatchHost(stopAfterImplications = 1)
            if (withLeadingHole) {
                val movable = store.add(intArrayOf(0, 12, 14))
                assertIs<ComponentResult.Consistent>(store.attach(movable, stoppingHost))
            }
            val first = store.add(intArrayOf(0, 2))
            val second = store.add(intArrayOf(0, 4))
            val third = store.add(intArrayOf(0, 6))
            assertIs<ComponentResult.Consistent>(store.attach(first, stoppingHost))
            assertIs<ComponentResult.Consistent>(store.attach(second, stoppingHost))
            assertIs<ComponentResult.Consistent>(store.attach(third, stoppingHost))
            stoppingHost.assignLiteral(0, false)

            assertIs<ComponentResult.Indeterminate>(store.propagate(0, stoppingHost))
            assertContentEquals(intArrayOf(2), stoppingHost.impliedLiterals.toIntArray())

            val resumingHost = RecordingWatchHost()
            resumingHost.assignLiteral(0, false)
            assertIs<ComponentResult.Consistent>(store.propagate(0, resumingHost))
            assertContentEquals(intArrayOf(2, 4, 6), resumingHost.impliedLiterals.toIntArray())
        }
    }

    @Test
    fun `short grants should reach the implication after satisfied learned blockers`() {
        var work = 0L
        val learning = SearchLearning(SearchLearnedDbParams(), WorkMeter { work += it })
        val host = TrailWatchHost()
        repeat(3 * CANCELLATION_POLL_MAX_INTERVAL) {
            learning.learn(intArrayOf(1, 2, 6 + 2 * it), host)
        }
        learning.learn(intArrayOf(1, 4), host)
        assertIs<ComponentResult.Consistent>(learning.propagate(host, host.trail))
        host.assignLiteral(2)
        host.assignLiteral(0)

        work = 0
        assertIs<ComponentResult.Indeterminate>(learning.propagate(host, host.trail) { work >= 32 })
        assertTrue(host.impliedLiterals.isEmpty())
        for (grant in 1..40) {
            work = 0
            if (learning.propagate(host, host.trail) { work >= 32 } is ComponentResult.Consistent) break
        }

        assertEquals(listOf(4), host.impliedLiterals)
    }

    @Test
    fun `bounded polling should interrupt short watch lists and resume without repeating implications`() {
        val learning = SearchLearning(SearchLearnedDbParams())
        val host = TrailWatchHost()
        val count = CANCELLATION_POLL_MAX_INTERVAL / 2 + 1
        repeat(count) { learning.learn(intArrayOf(4 * it + 1, 4 * it + 2), host) }
        assertIs<ComponentResult.Consistent>(learning.propagate(host, host.trail))
        repeat(count) { host.assignLiteral(4 * it) }
        var polls = 0

        assertIs<ComponentResult.Indeterminate>(
            learning.propagate(host, host.trail, boundedPolling = true) { ++polls > 1 },
        )
        assertTrue(host.impliedLiterals.size in 2 until count)
        assertIs<ComponentResult.Consistent>(learning.propagate(host, host.trail, boundedPolling = true))

        assertEquals(List(count) { 4 * it + 2 }, host.impliedLiterals)
    }

    @Test
    fun `a stopped Boolean trail should leave later assignments pending`() {
        val learning = SearchLearning(SearchLearnedDbParams())
        val host = TrailWatchHost()
        learning.learn(intArrayOf(1, 2), host)
        assertIs<ComponentResult.Consistent>(learning.propagate(host, host.trail))
        repeat(3 * CANCELLATION_POLL_MAX_INTERVAL) { host.assignLiteral(4 + 2 * it) }
        host.assignLiteral(0)

        var polls = 0
        assertIs<ComponentResult.Indeterminate>(learning.propagate(host, host.trail) { ++polls > 1 })
        assertTrue(host.impliedLiterals.isEmpty())
        for (grant in 1..16) {
            polls = 0
            if (learning.propagate(host, host.trail) { ++polls > 64 } is ComponentResult.Consistent) break
        }

        assertEquals(listOf(2), host.impliedLiterals)
    }

    @Test
    fun `a watch replacement scan should resume past a hole and retry the unfinished clause`() {
        var work = 0L
        val store = FlatLearnedClauseStore(0, WorkMeter { work += it })
        val host = TrailWatchHost()
        val movable = store.add(intArrayOf(0, 4, 6), 1)
        val wide = IntArray(3 * CANCELLATION_POLL_MAX_INTERVAL) { if (it < 2) it * 2 else 2 * it + 4 }
        val waiting = store.add(wide, 1)
        store.attach(movable, host)
        store.attach(waiting, host)
        host.assignLiteral(1)
        for (i in 2 until wide.size) host.assignLiteral(wide[i] xor 1)

        work = 0
        assertIs<ComponentResult.Indeterminate>(store.propagate(0, host, host.trail) { work >= 32 })
        assertTrue(host.impliedLiterals.isEmpty())
        for (grant in 1..8) {
            work = 0
            if (store.propagate(0, host, host.trail) { work >= 32 } is ComponentResult.Consistent) break
        }

        assertEquals(listOf(2), host.impliedLiterals)
        host.assignLiteral(7)
        assertIs<ComponentResult.Consistent>(store.propagate(6, host, host.trail))
        assertEquals(listOf(2, 4), host.impliedLiterals)
    }

    @Test
    fun `short grants should finish attaching a wide learned clause and imply its unit literal`() {
        var work = 0L
        val learning = SearchLearning(SearchLearnedDbParams(), WorkMeter { work += it })
        val host = TrailWatchHost(assignImplied = true)
        val width = 4 * CANCELLATION_POLL_MAX_INTERVAL
        val clause = IntArray(width) { 2 * it }
        for (i in 0 until width - 1) host.assignLiteral(clause[i] xor 1)
        learning.learn(clause, host)

        var completed = false
        for (grant in 1..16) {
            work = 0L
            val result = learning.propagate(host, host.trail) { work >= CANCELLATION_POLL_MAX_INTERVAL }
            if (result is ComponentResult.Consistent) {
                completed = true
                break
            }
        }

        assertTrue(completed)
        assertEquals(listOf(clause.last()), host.impliedLiterals)
    }

    @Test
    fun `retraction during paused watch ordering should restart against the restored assignment`() {
        var work = 0L
        val learning = SearchLearning(SearchLearnedDbParams(), WorkMeter { work += it })
        val host = TrailWatchHost(assignImplied = true)
        val width = 4 * CANCELLATION_POLL_MAX_INTERVAL
        val clause = IntArray(width) { 2 * it }
        host.trail.enter(SearchDecision.Bool(clause[0] xor 1))
        for (i in 0 until width - 1) host.assignLiteral(clause[i] xor 1)
        learning.learn(clause, host)

        work = 0L
        assertIs<ComponentResult.Indeterminate>(
            learning.propagate(host, host.trail) { work >= CANCELLATION_POLL_MAX_INTERVAL },
        )
        host.trail.retractTo(0, listener = null)
        learning.onRetraction(host.trail.boolTrail.size, host.trail.decisionLevel)
        for (i in 1 until width) host.assignLiteral(clause[i] xor 1)

        assertIs<ComponentResult.Consistent>(learning.propagate(host, host.trail))
        assertEquals(listOf(clause[0]), host.impliedLiterals)
    }

    @Test
    fun `second watch tie should keep the earliest tied literal when a later literal outranks it`() {
        val cases = listOf(
            WatchTieCase(
                clause = intArrayOf(0, 2, 4),
                trueLiterals = intArrayOf(4),
                falseLiterals = intArrayOf(),
                expectedWatches = intArrayOf(4, 0),
                unwatched = 2,
            ),
            WatchTieCase(
                clause = intArrayOf(0, 6, 2, 4),
                trueLiterals = intArrayOf(4),
                falseLiterals = intArrayOf(6),
                expectedWatches = intArrayOf(4, 0),
                unwatched = 2,
            ),
            WatchTieCase(
                clause = intArrayOf(0, 6, 4, 2),
                trueLiterals = intArrayOf(4),
                falseLiterals = intArrayOf(6),
                expectedWatches = intArrayOf(4, 0),
                unwatched = 2,
            ),
            WatchTieCase(
                clause = intArrayOf(0, 2, 4),
                trueLiterals = intArrayOf(),
                falseLiterals = intArrayOf(0, 2),
                expectedWatches = intArrayOf(4, 0),
                unwatched = 2,
            ),
        )

        for (case in cases) {
            val store = WatchedClauseStore()
            val host = RecordingWatchHost()
            for (lit in case.trueLiterals) host.assignLiteral(lit, true)
            for (lit in case.falseLiterals) host.assignLiteral(lit, false)
            val clauseId = store.add(case.clause)

            assertIs<ComponentResult.Consistent>(store.attach(clauseId, host))

            val ordered = store.explanationOf(clauseId).literals
            assertContentEquals(case.expectedWatches, ordered.copyOfRange(0, 2))

            val verifyHost = RecordingWatchHost()
            for (lit in case.clause) verifyHost.assignLiteral(lit, false)
            assertIs<ComponentResult.Consistent>(store.propagate(case.unwatched, verifyHost))
            assertTrue(verifyHost.conflictedClauses.isEmpty())
            assertIs<ComponentResult.Conflict>(store.propagate(case.expectedWatches[1], verifyHost))
        }
    }

    @Test
    fun `short grants should preserve earliest second watch tie across paused wide clause attachment`() {
        for (falsifiedTie in listOf(false, true)) {
            var work = 0L
            val store = FlatLearnedClauseStore(glueLbd = 0, charge = WorkMeter { work += it })
            val host = TrailWatchHost()
            val width = 4 * CANCELLATION_POLL_MAX_INTERVAL
            val clause = IntArray(width) { 2 * it }
            if (falsifiedTie) {
                host.trail.enter(SearchDecision.Bool(clause[2] xor 1))
                for (i in 2 until width - 1) host.assignLiteral(clause[i] xor 1)
                host.trail.enter(SearchDecision.Bool(clause[0] xor 1))
                host.assignLiteral(clause[0] xor 1)
                host.assignLiteral(clause[1] xor 1)
            } else {
                for (i in 2 until width - 1) host.assignLiteral(clause[i] xor 1)
                host.assignLiteral(clause.last())
            }
            val clauseId = store.add(clause, lbd = 1)
            val trailSize = host.trail.boolTrail.size
            val budget = { work >= CANCELLATION_POLL_MAX_INTERVAL }

            work = 0L
            assertIs<ComponentResult.Indeterminate>(store.attach(clauseId, host, budget, trailSize))
            var completed = false
            for (grant in 1..16) {
                work = 0L
                if (store.attach(clauseId, host, budget, trailSize) is ComponentResult.Consistent) {
                    completed = true
                    break
                }
            }

            assertTrue(completed)
            val ordered = store.explanationOf(clauseId).literals
            assertEquals(clause.last(), ordered[0])
            assertEquals(clause[0], ordered[1])
            if (falsifiedTie) assertEquals(listOf(clause.last()), host.impliedLiterals)

            val verifyHost = TrailWatchHost()
            verifyHost.assignLiteral(clause[1] xor 1)
            for (i in 2 until width) verifyHost.assignLiteral(clause[i] xor 1)
            assertIs<ComponentResult.Consistent>(store.propagate(clause[1], verifyHost, verifyHost.trail))
            assertTrue(verifyHost.impliedLiterals.isEmpty())
            assertIs<ComponentResult.Consistent>(store.propagate(clause.last(), verifyHost, verifyHost.trail))
            assertEquals(listOf(clause[0]), verifyHost.impliedLiterals)
        }
    }

    @Test
    fun `learned watch propagation should refresh cached truth words when implication grows dense array`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val host = TrailWatchHost(assignImplied = true)
        val farLit = 200
        val first = store.add(intArrayOf(0, farLit), lbd = 1)
        val second = store.add(intArrayOf(0, farLit xor 1), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(first, host))
        assertIs<ComponentResult.Consistent>(store.attach(second, host))

        host.assignLiteral(1)
        val result = store.propagate(0, host, host.trail)
        assertIs<ComponentResult.Conflict>(result)
        assertEquals(listOf(farLit), host.impliedLiterals)
    }

    @Test
    fun `learned watch propagation should refresh cached truth words when implication spills to sparse trail`() {
        val store = FlatLearnedClauseStore(glueLbd = 0)
        val host = TrailWatchHost(assignImplied = true)
        val sparseLit = TRAIL_DENSE_BOOL_LIMIT shl 1
        val first = store.add(intArrayOf(0, sparseLit), lbd = 1)
        val second = store.add(intArrayOf(0, sparseLit xor 1), lbd = 1)
        assertIs<ComponentResult.Consistent>(store.attach(first, host))
        assertIs<ComponentResult.Consistent>(store.attach(second, host))

        host.assignLiteral(1)
        val result = store.propagate(0, host, host.trail)
        assertIs<ComponentResult.Conflict>(result)
        assertEquals(listOf(sparseLit), host.impliedLiterals)
    }

    @Test
    fun `watch posting packing should round trip blocker clause and binary bit`() {
        val binary = packWatchPosting(blocker = 123_456, clause = 78_901, binary = true)
        val nary = packWatchPosting(blocker = 9, clause = 42, binary = false)

        assertEquals(123_456, watchPostingBlocker(binary))
        assertEquals(78_901, watchPostingClause(binary))
        assertTrue(watchPostingIsBinary(binary))
        assertEquals(9, watchPostingBlocker(nary))
        assertEquals(42, watchPostingClause(nary))
        assertFalse(watchPostingIsBinary(nary))
    }

    @Test
    fun `selectTwoWatches should pick open literals first and deepest false watches on conflict`() {
        val clause = intArrayOf(0, 2, 4, 6)
        val levels = intArrayOf(1, 4, 2, 3)

        var w0 = -1
        var w1 = -1
        var open = -1
        selectTwoWatches(clause, 0, clause.size, isFalse = { it != 4 }, levelOf = { levels[it ushr 1] }) { a, b, c ->
            w0 = a
            w1 = b
            open = c
        }
        assertEquals(2, w0)
        assertEquals(1, w1)
        assertEquals(1, open)

        selectTwoWatches(clause, 0, clause.size, isFalse = { true }, levelOf = { levels[it ushr 1] }) { a, b, c ->
            w0 = a
            w1 = b
            open = c
        }
        assertEquals(1, w0)
        assertEquals(3, w1)
        assertEquals(0, open)
    }

    @Test
    fun `findCircularWatchReplacement should wrap around and skip both watched slots`() {
        val clause = intArrayOf(0, 2, 4, 6, 8)
        val found = findCircularWatchReplacement(
            literals = clause,
            start = 0,
            len = clause.size,
            watchA = 1,
            watchB = 3,
            scanStart = 3,
        ) { it != 0 }

        assertEquals(0, found)

        val none = findCircularWatchReplacement(
            literals = clause,
            start = 0,
            len = clause.size,
            watchA = 1,
            watchB = 3,
            scanStart = 2,
        ) { it != 2 && it != 6 }
        assertEquals(-1, none)
    }

    @Test
    fun `evaluateClauseSlice should classify conflict and track second highest false level`() {
        val clause = intArrayOf(0, 2, 4)
        val levels = intArrayOf(2, 5, 3)
        var open = -1
        var maxLvl = -1
        var secondLvl = -1

        evaluateClauseSlice(clause, 0, clause.size, truth = { 0 }, levelOf = { levels[it ushr 1] }) { o, _, _, m, s ->
            open = o
            maxLvl = m
            secondLvl = s
        }

        assertEquals(0, open)
        assertEquals(5, maxLvl)
        assertEquals(3, secondLvl)
    }

    @Test
    fun `flat watch table should sweep retired postings trim sparse lists and remap surviving clauses`() {
        val table = FlatWatchTable(initialDirectoryCapacity = 4, initialListCapacity = 4, trimDivisor = 2)
        val retired = BooleanArray(32)
        for (id in 0 until 32) {
            table.add(lit = 2, clause = id, blocker = id * 2, binary = id % 2 == 0) {}
        }
        val peakCap = table.backingCapacity(2)
        for (id in 0 until 30) retired[id] = true
        table.markRetired(2)

        val partners = ArrayList<Int>()
        table.forEachBinaryPartner(2, onVisit = {}, isRetired = { retired[it] }) { partners.add(it) }
        assertEquals(listOf(60), partners)

        val budget = ReclamationPreparation(10_000L, 10_000L, { false }, {})
        table.sweepRetired(retiredCount = 30, budget = budget) { retired[it] }
        assertEquals(2, table.postingSize(2))
        assertTrue(table.backingCapacity(2) < peakCap)
        assertFalse(table.hasRetired(2))

        val remap = IntArray(32) { -1 }
        remap[30] = 0
        remap[31] = 1
        table.remap(remap, retiredSurvivors = false) {}
        assertEquals(2, table.postingSize(2))
        val remappedClauses = setOf(
            watchPostingClause(table.lists[2]!![0]),
            watchPostingClause(table.lists[2]!![1]),
        )
        assertEquals(setOf(0, 1), remappedClauses)
    }
}
