package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpExactStateTest {
    @Test
    fun `replaced declared bounds should not inherit an asserted witness`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0L, 10L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        val side = ExactLpSide(ExactLpNumber.of(4L))
        val parent = LpExactState(source, listOf(LpBoundAssertion(0, false, side, 7L, 0)))
        val replacement = source.withBoundColumns(listOf(source.column(0).copy(
            bounds = ExactLpBounds(side, source.column(0).bounds.upper),
        )))

        val next = LpExactState(replacement,
            listOf(LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(3L)), 8L, 0)), previous = parent)

        val conflict = assertNotNull(next.conflict)
        assertEquals(-1L, conflict.lower.witness)
        assertEquals(8L, conflict.upper.witness)
        assertEquals(7L, parent.activeSide(0, false)?.witness)
    }

    @Test
    fun `assertion captures should remain independent across empty scopes and later edits`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0L, 10L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        val assertion = LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(4L)), 1L, 0)
        val supplied = mutableListOf(assertion)
        val parent = LpExactState(source, supplied)
        val trail = LpBoundTrail(parent)
        assertTrue(trail.push())
        val emptyScope = trail.state
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(7L)), 2L))

        supplied.clear()

        assertEquals(listOf(assertion), parent.assertions)
        assertEquals(listOf(assertion), emptyScope.assertions)
        assertEquals(2, trail.state.assertions.size)
        assertEquals(BigFraction.ofLong(7L), trail.state.activeSide(0, false)?.side?.number?.value)
        assertTrue(trail.pop(0))
        assertEquals(listOf(assertion), trail.state.assertions)
    }

    @Test
    fun `single appended bounds match a fresh exact replay`() {
        val source = assertNotNull(LpBuilder().apply { repeat(2) { addVar(0L, 10L) } }
            .build(Sense.MINIMIZE).authoritativeModel())
        val root = LpExactState(source)
        val existing = LpBoundAssertion(1, false, ExactLpSide(ExactLpNumber.of(4L)), 1L, 0)
        val parent = LpExactState(source, listOf(existing), previous = root)
        val cases = listOf(
            Triple(0, false, ExactLpSide(ExactLpNumber.of(2L))),
            Triple(0, true, ExactLpSide(ExactLpNumber.of(8L))),
            Triple(0, false, ExactLpSide(ExactLpNumber.of(-1L))),
            Triple(0, true, ExactLpSide(ExactLpNumber.of(11L))),
            Triple(0, false, ExactLpSide(ExactLpNumber.of(0L), strict = true)),
            Triple(0, true, ExactLpSide(ExactLpNumber.of(10L), strict = true)),
            Triple(1, false, ExactLpSide(ExactLpNumber.of(5L))),
            Triple(1, true, ExactLpSide(ExactLpNumber.of(3L))),
        )
        for ((column, upper, side) in cases) {
            val assertions = parent.assertions + LpBoundAssertion(column, upper, side, 2L, 0)

            val incremental = LpExactState(source, assertions, previous = parent)
            val fresh = LpExactState(source, assertions)

            for (j in 0 until source.numVars) {
                assertEquals(fresh.model.column(j), incremental.model.column(j))
                assertEquals(fresh.activeSide(j, false), incremental.activeSide(j, false))
                assertEquals(fresh.activeSide(j, true), incremental.activeSide(j, true))
            }
            assertEquals(fresh.conflict, incremental.conflict)
        }
    }

    @Test
    fun `appended conflicts retain the first column and its exact witnesses`() {
        for (order in listOf(listOf(0, 1), listOf(1, 0))) {
            val source = assertNotNull(LpBuilder().apply { repeat(2) { addVar(0L, 10L) } }
                .build(Sense.MINIMIZE).authoritativeModel())
            var state = LpExactState(source)
            for (column in order) {
                val assertion = LpBoundAssertion(column, false,
                    ExactLpSide(ExactLpNumber.of(11L)), column.toLong(), 0)
                state = LpExactState(source, state.assertions + assertion, previous = state)
            }
            val upper = LpBoundAssertion(0, true, ExactLpSide(ExactLpNumber.of(9L)), 2L, 0)

            val tightened = LpExactState(source, state.assertions + upper, previous = state)

            val conflict = assertNotNull(tightened.conflict)
            assertEquals(0, conflict.column)
            assertEquals(0L, conflict.lower.witness)
            assertEquals(2L, conflict.upper.witness)
            assertEquals(ExactLpNumber.of(11L), conflict.lower.side.number)
            assertEquals(ExactLpNumber.of(9L), conflict.upper.side.number)
        }
    }

    @Test
    fun `multi chunk column bounds match a fresh exact replay across batches and backjumps`() {
        val columns = List(1060) { index ->
            if (index < 4) exactColumn(0L, 20L) else exactColumn()
        }
        val source = exactModel(columns)
        val trail = LpBoundTrail(source)
        val snapshots = ArrayList<LpExactState>()
        snapshots.add(trail.state)

        assertTrue(trail.push())
        assertEquals(
            LpBoundBatchResult.Applied(6),
            trail.assertBounds(
                listOf(
                    LpBoundAssertion(0, false, ExactLpSide(ExactLpNumber.of(2L)), 1L, 1),
                    LpBoundAssertion(31, true, ExactLpSide(ExactLpNumber.of(15L)), 2L, 1),
                    LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(4L)), 3L, 1),
                    LpBoundAssertion(1023, true, ExactLpSide(ExactLpNumber.of(9L)), 4L, 1),
                    LpBoundAssertion(1024, false, ExactLpSide(ExactLpNumber.of(3L), strict = true), 5L, 1),
                    LpBoundAssertion(1059, true, ExactLpSide(ExactLpNumber.of(8L)), 6L, 1),
                ),
            ),
        )
        snapshots.add(trail.state)

        assertTrue(trail.push())
        assertEquals(
            LpBoundBatchResult.Applied(5),
            trail.assertBounds(
                listOf(
                    LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(2L)), 7L, 2),
                    LpBoundAssertion(32, false, ExactLpSide(ExactLpNumber.of(6L)), 8L, 2),
                    LpBoundAssertion(1024, false, ExactLpSide(ExactLpNumber.of(3L)), 9L, 2),
                    LpBoundAssertion(1024, true, ExactLpSide(ExactLpNumber.of(7L)), 10L, 2),
                    LpBoundAssertion(1059, false, ExactLpSide(ExactLpNumber.of(5L)), 11L, 2),
                ),
            ),
        )
        snapshots.add(trail.state)

        assertTrue(trail.pop(1))
        snapshots.add(trail.state)
        assertTrue(trail.pop(0))
        snapshots.add(trail.state)

        for (state in snapshots) {
            val fresh = LpExactState(
                state.baseModel,
                state.assertions,
                state.scopes,
                matrixRevision = state.matrixRevision,
                boundRevision = state.boundRevision,
                objectiveRevision = state.objectiveRevision,
                popRevision = state.popRevision,
                changedColumns = state.changedColumns,
                rows = state.rows,
                rowRevision = state.rowRevision,
            )
            assertTrue(fresh.fullAuthorityEquals(state))
            assertEquals(fresh.conflict, state.conflict)
            for (j in listOf(0, 1, 31, 32, 33, 500, 1023, 1024, 1025, 1059)) {
                assertEquals(fresh.model.column(j), state.model.column(j))
                assertEquals(fresh.activeSide(j, false), state.activeSide(j, false))
                assertEquals(fresh.activeSide(j, true), state.activeSide(j, true))
            }
        }
    }

    @Test
    fun `diverging assertion prefixes match a fresh replay and preserve conflict order`() {
        val source = exactModel(List(40) { exactColumn(0L, 10L) })
        val shared = LpBoundAssertion(35, false, ExactLpSide(ExactLpNumber.of(12L)), 1L, 0)
        val first = LpBoundAssertion(2, false, ExactLpSide(ExactLpNumber.of(11L)), 2L, 0)
        val parent = LpExactState(source, listOf(shared, first))
        assertEquals(2, assertNotNull(parent.conflict).column)

        val replaced = listOf(
            shared,
            LpBoundAssertion(2, false, ExactLpSide(ExactLpNumber.of(4L)), 3L, 0),
            LpBoundAssertion(35, true, ExactLpSide(ExactLpNumber.of(9L)), 4L, 0),
        )
        val incremental = LpExactState(source, replaced, previous = parent)
        val fresh = LpExactState(source, replaced)

        assertTrue(fresh.fullAuthorityEquals(incremental))
        assertEquals(35, assertNotNull(incremental.conflict).column)
        assertEquals(fresh.conflict, incremental.conflict)
        assertEquals(ExactLpNumber.of(4L), incremental.activeSide(2, false)?.side?.number)
        assertEquals(ExactLpNumber.of(11L), parent.activeSide(2, false)?.side?.number)
    }

    @Test
    fun `assertion trail boundaries preserve order across appends and truncations`() {
        val source = exactModel(List(4) { exactColumn() })
        val trail = LpBoundTrail(source)
        val checkpoints = LinkedHashMap<Int, LpExactState>()

        for (index in 0 until 1030) {
            if (index == 0 || index == 31 || index == 32 || index == 33 || index == 1023 || index == 1024) {
                assertTrue(trail.push())
            }
            val col = index and 3
            val bound = ExactLpNumber.of((index / 4).toLong())
            assertTrue(trail.assertBound(col, false, ExactLpSide(bound), index.toLong()))
            if (index + 1 in listOf(32, 33, 1024, 1025, 1030)) {
                checkpoints[index + 1] = trail.state
            }
        }

        for ((expectedSize, snapshot) in checkpoints) {
            assertEquals(expectedSize, snapshot.assertions.size)
            assertEquals((expectedSize - 1).toLong(), snapshot.assertions.last().witness)
            assertEquals(0L, snapshot.assertions.first().witness)
        }

        assertTrue(trail.pop(5))
        assertEquals(1024, trail.state.assertions.size)
        assertTrue(trail.pop(2))
        assertEquals(32, trail.state.assertions.size)
        assertEquals(31L, trail.state.assertions.last().witness)
        assertTrue(trail.pop(0))
        assertTrue(trail.state.assertions.isEmpty())
        assertNull(trail.state.activeSide(0, false))
        assertEquals(1030, checkpoints.getValue(1030).assertions.size)
    }

    @Test
    fun `checkChangedBounds covers multi-step assertions retractions and sibling branches across chunks`() {
        val columns = List(1060) { index ->
            if (index in listOf(0, 31, 32, 1023, 1024, 1059)) exactColumn(0L, 20L) else exactColumn()
        }
        val trail = LpBoundTrail(exactModel(columns))
        val root = trail.state

        assertTrue(trail.push())
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(2L)), 1L))
        assertTrue(trail.push())
        assertTrue(trail.assertBound(1059, true, ExactLpSide(ExactLpNumber.of(15L)), 2L))
        val twoStep = trail.state

        val visitedTwoStep = ArrayList<Int>()
        assertEquals(
            true,
            twoStep.checkChangedBounds(root) {
                visitedTwoStep.add(it)
                true
            },
        )
        assertEquals(setOf(0, 1059), visitedTwoStep.toSet())
        assertEquals(visitedTwoStep.size, visitedTwoStep.toSet().size)

        assertTrue(trail.push())
        assertTrue(trail.assertBound(31, false, ExactLpSide(ExactLpNumber.of(3L)), 3L))
        assertTrue(trail.assertBound(32, true, ExactLpSide(ExactLpNumber.of(12L)), 4L))
        assertTrue(trail.assertBound(1023, false, ExactLpSide(ExactLpNumber.of(4L), strict = true), 5L))
        assertTrue(trail.assertBound(1024, true, ExactLpSide(ExactLpNumber.of(9L)), 6L))
        assertTrue(trail.assertBound(1024, true, ExactLpSide(ExactLpNumber.of(11L)), 7L))
        val multiStep = trail.state

        val visitedMulti = ArrayList<Int>()
        assertEquals(
            true,
            multiStep.checkChangedBounds(root) {
                visitedMulti.add(it)
                true
            },
        )
        assertEquals(listOf(0, 31, 32, 1023, 1024, 1059), visitedMulti)

        val stoppedAt = ArrayList<Int>()
        assertEquals(
            false,
            multiStep.checkChangedBounds(root) { col ->
                stoppedAt.add(col)
                col != 32
            },
        )
        assertEquals(listOf(0, 31, 32), stoppedAt)

        // Popping back to depth 1 and taking a sibling branch diverges from multiStep.
        assertTrue(trail.pop(1))
        val poppedToOne = trail.state
        assertTrue(trail.push())
        assertTrue(trail.assertBound(500, false, ExactLpSide(ExactLpNumber.of(1L)), 8L))
        val sibling = trail.state

        val visitedSiblingVsRoot = ArrayList<Int>()
        assertEquals(
            true,
            sibling.checkChangedBounds(root) {
                visitedSiblingVsRoot.add(it)
                true
            },
        )
        assertEquals(setOf(0, 500), visitedSiblingVsRoot.toSet())

        val visitedSiblingVsMulti = ArrayList<Int>()
        assertEquals(
            true,
            sibling.checkChangedBounds(multiStep) {
                visitedSiblingVsMulti.add(it)
                true
            },
        )
        val expectedDiff = (0 until columns.size).filter {
            sibling.model.column(it) != multiStep.model.column(it)
        }
        assertTrue(visitedSiblingVsMulti.toSet().containsAll(expectedDiff))
        assertEquals(setOf(31, 32, 500, 1023, 1024, 1059), visitedSiblingVsMulti.toSet())

        // Popping all the way back to root leaves zero effective bound differences.
        assertTrue(trail.pop(0))
        val unwound = trail.state
        val visitedUnwound = ArrayList<Int>()
        assertEquals(
            true,
            unwound.checkChangedBounds(root) {
                visitedUnwound.add(it)
                true
            },
        )
        assertTrue(visitedUnwound.isEmpty())

        // Objective replacement preserves the region without reporting spurious bound changes.
        assertTrue(
            trail.replaceObjective(
                ExactLpObjective(List(columns.size) { ExactLpNumber.of(if (it == 0) 1L else 0L) }),
            ),
        )
        val visitedObj = ArrayList<Int>()
        assertEquals(
            true,
            trail.state.checkChangedBounds(poppedToOne) {
                visitedObj.add(it)
                true
            },
        )
        assertEquals(listOf(0), visitedObj)
    }

    // The state before any edit, and the trail after one bound, one unscoped row and one bound on its logical.
    private fun trailWithAppendedRow(): Pair<LpExactState, LpBoundTrail> {
        val one = ExactLpNumber.of(1L)
        val trail = LpBoundTrail(exactModel(List(10) { exactColumn(0L, 10L) }))
        val root = trail.state

        assertTrue(trail.push())
        assertTrue(trail.assertBound(1, false, ExactLpSide(one), 1L))
        assertTrue(trail.append(LpScopedRow(10L, listOf(0 to one), one, exactColumn()), scoped = false))
        assertTrue(trail.assertBound(10, true, ExactLpSide(ExactLpNumber.of(5L)), 2L))
        return root to trail
    }

    @Test
    fun `checkChangedBounds tracks pure row appends`() {
        val one = ExactLpNumber.of(1L)
        val (root, trail) = trailWithAppendedRow()
        val afterAppend = trail.state

        val visited = ArrayList<Int>()
        assertEquals(true, afterAppend.checkChangedBounds(root) { visited.add(it) })
        assertEquals(setOf(1, 10), visited.toSet())
        assertEquals(visited.size, visited.toSet().size)

        // Three or more assertions plus a second appended row exercise the general appended-region path.
        assertTrue(trail.assertBound(2, true, ExactLpSide(ExactLpNumber.of(8L)), 3L))
        assertTrue(trail.append(LpScopedRow(11L, listOf(1 to one), one, exactColumn()), scoped = false))
        val afterTwoAppends = trail.state
        val visitedMany = ArrayList<Int>()
        assertEquals(true, afterTwoAppends.checkChangedBounds(root) { visitedMany.add(it) })
        assertEquals(setOf(1, 2, 10, 11), visitedMany.toSet())
        assertEquals(visitedMany.size, visitedMany.toSet().size)
    }

    @Test
    fun `checkChangedBounds declines incompatible layout edits`() {
        val one = ExactLpNumber.of(1L)
        val (root, appendedTrail) = trailWithAppendedRow()
        val afterAppend = appendedTrail.state
        val fork = LpBoundTrail(root)
        assertTrue(fork.append(LpScopedRow(10L, listOf(2 to one), one, exactColumn(0L, 2L)), scoped = false))
        val withCol = LpBoundTrail(afterAppend)
        assertTrue(withCol.append(listOf(LpStructuralColumn(exactColumn())), emptyList(), scoped = false))
        val scopedRowTrail = LpBoundTrail(root)
        assertTrue(scopedRowTrail.push())
        assertTrue(scopedRowTrail.append(LpScopedRow(11L, listOf(0 to one), one, exactColumn()), scoped = true))
        val withScoped = scopedRowTrail.state
        assertTrue(scopedRowTrail.pop(0))
        val recentered = LpBoundTrail(root)
        assertTrue(recentered.recenter(List(10) { if (it == 0) one else ExactLpNumber.of(0L) }))
        val deactivatedTrail = LpBoundTrail(afterAppend)
        assertTrue(deactivatedTrail.pop(0))
        assertTrue(deactivatedTrail.deactivate(10L))
        val deactivated = deactivatedTrail.state
        assertTrue(deactivatedTrail.compact())
        val edits = listOf(
            Triple("fewer columns than its base", root, afterAppend),
            Triple("base with another appended row", afterAppend, fork.state),
            Triple("another appended row than its base", fork.state, afterAppend),
            Triple("appended column", withCol.state, afterAppend),
            Triple("popped scoped row against the root", scopedRowTrail.state, root),
            Triple("popped scoped row against its scope", scopedRowTrail.state, withScoped),
            Triple("recentered columns", recentered.state, root),
            Triple("deactivated row", deactivated, afterAppend),
            Triple("compacted rows", deactivatedTrail.state, afterAppend),
        )

        for ((edit, state, base) in edits) {
            assertNull(state.checkChangedBounds(base) { true }, edit)
        }
    }
}
