package com.eignex.klause.lp.backtrack

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpDirectionalHistoryTest {
    @Test
    fun `a challenger prospect uses the latest checked gains`() {
        val history = LpDirectionalHistory({})
        val variable = VarRef.IntVar(0)
        for ((down, up) in listOf(4.0 to 1.0, 1.0 to 9.0)) {
            val parent = Any()
            history.beginNode(0)
            history.record(0.0, parent)
            history.recordProbe(variable, 0.5, false, down, parent)
            history.recordProbe(variable, 0.5, true, up, parent)
        }

        assertEquals(3.0, history.prospectiveScore(variable, 0.5), 1e-12)
    }

    @Test
    fun `one parent cannot supply two reliability observations for a direction`() {
        val history = LpDirectionalHistory({})
        val variable = VarRef.IntVar(0)
        val parent = Any()
        history.beginNode(0)
        history.record(0.0, parent)

        repeat(2) {
            history.recordProbe(variable, 0.5, false, 1.0, parent)
            history.recordProbe(variable, 0.5, true, 1.0, parent)
        }

        assertTrue(history.score(variable, 0.5).isNaN())
    }

    @Test
    fun `discarding a duplicate paid parent removes its reliable side order`() {
        val history = LpDirectionalHistory({})
        val variable = VarRef.IntVar(0)
        val previous = Any()
        val duplicate = Any()
        for (parent in listOf(previous, duplicate)) {
            history.beginNode(0)
            history.record(0.0, parent)
            history.recordProbe(variable, 0.5, false, 4.0, parent)
            history.recordProbe(variable, 0.5, true, 1.0, parent)
        }
        assertEquals(true, history.preferGainDirection(variable, 0.5))

        history.discardDuplicatePair(variable, previous, duplicate)

        assertNull(history.preferGainDirection(variable, 0.5))
    }

    @Test
    fun `reset during a charged candidate visit stops the old traversal`() {
        for (reset in listOf(false, true)) {
            var visiting = false
            var current = true
            lateinit var history: LpDirectionalHistory
            history = LpDirectionalHistory({}, charge = {
                if (visiting) {
                    visiting = false
                    if (reset) history.clear() else current = false
                }
            })
            for (variable in listOf(VarRef.Bool(0), VarRef.Bool(1))) {
                history.branchAt(0, 10.0, variable, 0.5)
                repeat(2) {
                    for (up in listOf(false, true)) {
                        history.observeChild(SearchDecision.Bool(variable.varId * 2 + if (up) 0 else 1), 12.0)
                    }
                }
            }
            val visited = ArrayList<VarRef>()
            visiting = true

            history.forEachCandidate({ current }, visited::add)

            assertTrue(visited.isEmpty())
        }
    }

    @Test
    fun `geometric scores survive an underflowed child product`() {
        val history = LpDirectionalHistory({})
        val variable = VarRef.Bool(0)
        history.branchAt(0, 0.0, variable, 0.75)
        repeat(2) {
            for ((literal, gain) in listOf(1 to Double.MIN_VALUE, 0 to 1.0e300)) {
                history.observeChild(SearchDecision.Bool(literal), gain)
            }
        }

        val score = history.score(variable, 0.25)

        assertTrue(score.isFinite() && score > 0.0)
    }

    @Test
    fun `positive unrepresentable scores cannot supply a measured zero reference`() {
        val history = LpDirectionalHistory({})
        val variable = VarRef.Bool(0)
        repeat(2) {
            for (up in listOf(false, true)) {
                history.branchAt(0, 0.0, variable, if (up) 0.25 else 0.75)
                history.observeChild(SearchDecision.Bool(if (up) 0 else 1), Double.MIN_VALUE)
            }
        }

        val score = history.estimate(variable, 0.25)

        assertTrue(score.isNaN())
    }

    @Test
    fun `directional stability respects factor two agreement at floating extremes`() {
        for ((observations, available) in listOf(
            (0.0 to 0.0) to true,
            (0.0 to Double.MIN_VALUE) to false,
            (Double.MIN_VALUE to Double.MIN_VALUE) to true,
            (3.0 * Double.MIN_VALUE to 7.0 * Double.MIN_VALUE) to false,
            (1.0e308 to 1.2e308) to true,
        )) {
            val history = LpDirectionalHistory({})
            val variable = VarRef.Bool(0)
            history.branchAt(0, 0.0, variable, 0.25)
            for (gain in listOf(observations.first, observations.second)) {
                history.observeChild(SearchDecision.Bool(1), 1.0)
                history.observeChild(SearchDecision.Bool(0), gain)
            }
            history.beginNode(0)
            history.record(0.0)

            assertEquals(available, history.preferGainDirection(variable, 0.25) != null, "gains=$observations")
        }
    }

    @Test
    fun `reliable child preference seeks lower gains`() {
        for (cheaperUp in listOf(false, true)) {
            val history = LpDirectionalHistory({})
            history.branchAt(0, 10.0, VarRef.Bool(0), 0.75)
            repeat(2) {
                for (up in listOf(false, true)) {
                    history.observeChild(SearchDecision.Bool(if (up) 0 else 1), if (up == cheaperUp) 10.0 else 13.0)
                }
            }

            history.beginNode(0)
            history.record(10.0)

            assertEquals(cheaperUp, history.preferGainDirection(VarRef.Bool(0), 0.75))
        }
    }

    @Test
    fun `unusable observations do not satisfy two sided sample availability`() {
        for (value in listOf(9.0, Double.NaN, Double.POSITIVE_INFINITY)) {
            val history = LpDirectionalHistory({})
            for (up in listOf(false, false, true)) {
                history.branchAt(0, 10.0, VarRef.IntVar(0), 2.25)
                history.observeChild(
                    if (up) SearchDecision.IntAtLeast(0, 3) else SearchDecision.IntAtMost(0, 2),
                    if (up) 13.0 else 11.0,
                )
            }
            history.branchAt(0, 10.0, VarRef.IntVar(0), 2.25)
            history.commit(SearchDecision.IntAtLeast(0, 3), 1)
            history.beginNode(1)

            history.record(value)

            assertFalse(history.hasReliableHistory)
        }
    }

    @Test
    fun `samples from different variables do not admit reliable scoring`() {
        val history = LpDirectionalHistory({})
        for (up in listOf(false, true)) {
            repeat(2) {
                val variable = if (up) 1 else 0
                history.branchAt(0, 10.0, VarRef.IntVar(variable), 2.25)
                history.observeChild(
                    if (up) SearchDecision.IntAtLeast(variable, 3) else SearchDecision.IntAtMost(variable, 2),
                    if (up) 13.0 else 11.0,
                )
            }
        }

        assertFalse(history.hasReliableHistory)
        assertTrue(history.score(VarRef.IntVar(0), 2.25).isNaN())
        assertTrue(history.score(VarRef.IntVar(1), 2.25).isNaN())
    }

    @Test
    fun `both directions need two observations before scoring`() {
        val history = LpDirectionalHistory({})
        val variable = VarRef.IntVar(0)
        repeat(2) {
            history.branchAt(0, 10.0, variable, 2.25)
            history.observeChild(SearchDecision.IntAtMost(0, 2), 11.0)
            assertTrue(history.score(variable, 2.25).isNaN())
            history.observeChild(SearchDecision.IntAtLeast(0, 3), 13.0)
        }

        assertEquals(sqrt(3.0), history.score(variable, 2.25), 1e-9)
    }

    @Test
    fun `a gain in only one child keeps ordinary scoring`() {
        for (improvingUp in listOf(false, true)) {
            val history = LpDirectionalHistory({})
            history.branchAt(0, 10.0, VarRef.Bool(0), 0.5)
            repeat(2) {
                for (up in listOf(false, true)) {
                    history.observeChild(SearchDecision.Bool(if (up) 0 else 1), if (up == improvingUp) 110.0 else 10.0)
                }
            }

            assertTrue(history.score(VarRef.Bool(0), 0.5).isNaN())
        }
    }

    @Test
    fun `refreshing one direction cannot renew the scope scoring gate`() {
        val history = LpDirectionalHistory({}, maxAge = 4L)
        history.branchAt(0, 10.0, VarRef.Bool(0), 0.5)
        repeat(2) {
            for (literal in listOf(0, 1)) {
                history.observeChild(SearchDecision.Bool(literal), 12.0)
            }
        }
        assertTrue(history.hasReliableHistory)

        repeat(5) {
            history.observeChild(SearchDecision.Bool(0), 12.0)
        }

        assertFalse(history.hasReliableHistory)
    }

    @Test
    fun `aging an older observation removes two sample reliability`() {
        for (firstUp in listOf(false, true)) {
            val history = LpDirectionalHistory({}, maxAge = 4L)
            history.branchAt(0, 10.0, VarRef.Bool(0), 0.5)
            repeat(2) {
                for (up in listOf(firstUp, !firstUp)) {
                    history.observeChild(SearchDecision.Bool(if (up) 0 else 1), 12.0)
                }
            }
            assertTrue(history.hasReliableHistory)

            repeat(2) { history.beginNode(1) }

            assertFalse(history.hasReliableHistory)
            assertTrue(history.score(VarRef.Bool(0), 0.5).isNaN())
        }
    }

    @Test
    fun `disagreeing gains withhold advice until recent observations stabilize`() {
        val history = LpDirectionalHistory({})
        for ((gain, expected) in listOf(
            4.0 to Double.NaN, 8.0 to 4.0, 100.0 to Double.NaN, 6.0 to Double.NaN, 6.0 to 6.0,
        )) {
            history.branchAt(0, 10.0, VarRef.Bool(0), 0.5)
            for (literal in listOf(0, 1)) {
                history.observeChild(SearchDecision.Bool(literal), 10.0 + gain)
            }

            val score = history.score(VarRef.Bool(0), 0.5)

            if (expected.isNaN()) assertTrue(score.isNaN()) else assertEquals(expected, score, 1e-9)
        }
    }
}

// Opens the node at `level` with a relaxation objective and branches it on `variable` at an LP value.
internal fun LpDirectionalHistory.branchAt(level: Int, objective: Double, variable: VarRef, value: Double) {
    beginNode(level)
    record(objective)
    branch(variable, value)
}

internal fun LpDirectionalHistory.observeChild(decision: SearchDecision, objective: Double) {
    commit(decision, 1)
    beginNode(1)
    record(objective)
}
