package com.eignex.klause.localsearch

import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class LocalSearchPhaseTimerTest {
    @Test
    fun `interrupted scoring should retain elapsed pick time without suspended gaps`() {
        var clock = 0L
        val timer = LocalSearchPhaseTimer { clock }
        timer.measureScoringPick {
            clock += 2L
            Move.BoolFlip(0)
        }
        val before = timer.objectiveScoringSnapshot()
        clock += 1000L

        assertFailsWith<LocalSearchScoringInterrupted> {
            timer.measureScoringPick {
                clock += 7L
                throw LocalSearchScoringInterrupted
            }
        }
        val after = timer.objectiveScoringSnapshot()

        assertEquals(0L, before.getValue("selection-interruptions"))
        assertEquals(2L, after.getValue("selection-picks"))
        assertEquals(1L, after.getValue("selection-interruptions"))
        assertEquals(7L, after.getValue("selection-interrupted-ns"))
    }

    @Test
    fun `generic functional scoring should report completed evaluator calls`() {
        val problem = com.eignex.klause.ir.Problem(
            3,
            0,
            emptyArray(),
            arrayOf(
                com.eignex.klause.factor.bool.Clause(intArrayOf(0, 2, 4)),
                com.eignex.klause.factor.bool.Clause(intArrayOf(1, 5)),
                com.eignex.klause.factor.bool.Clause(intArrayOf(3, 5)),
            ),
        )
        val folds = listOf(
            com.eignex.klause.ir.BoolFoldDefinition.takeLiterals(2, intArrayOf(1, 3), isAnd = true),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, boolFolds = folds))
        val objective = assertIs<FunctionalObjective>(
            sweep.functionalObjective(LinearObjective(boolWeights = longArrayOf(0L, 0L, 7L))),
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        val timer = LocalSearchPhaseTimer { 0L }
        state.phaseTimer = timer

        state.objectiveDelta(objective, Move.BoolFlip(0))
        state.objectiveDelta(objective, Move.BoolFlip(1))

        assertEquals(2L, timer.objectiveScoringSnapshot().getValue("generic"))
    }

    @Test
    fun `suspended sequence time should be excluded from its active phase`() {
        var clock = 0L
        val timer = LocalSearchPhaseTimer { clock }
        val source = sequence {
            timer.inPhase("seeding") {
                clock += 2L
                yield(1)
                clock += 3L
                yield(2)
            }
        }.withActiveLocalSearchTime(timer).iterator()

        assertEquals(1, source.next())
        clock += 1000L
        assertEquals(2L, timer.snapshot().getValue("seeding"))
        assertEquals(2, source.next())
        clock += 1000L
        assertFalse(source.hasNext())
        assertFailsWith<NoSuchElementException> { source.next() }

        assertEquals(5L, timer.snapshot().getValue("seeding"))
        assertEquals(5L, timer.snapshot().values.sum())
    }

    @Test
    fun `nested phases should account elapsed time without counting it twice`() {
        var clock = 0L
        val timer = LocalSearchPhaseTimer { clock }
        timer.resume()

        timer.inPhase("seeding") {
            clock += 2L
            timer.inPhase("selection") { clock += 3L }
            clock += 5L
        }
        timer.pause()

        assertEquals(7L, timer.snapshot().getValue("seeding"))
        assertEquals(3L, timer.snapshot().getValue("selection"))
        assertEquals(10L, timer.snapshot().values.sum())
    }

    @Test
    fun `an interrupted sequence should stop accruing time`() {
        var clock = 0L
        val timer = LocalSearchPhaseTimer { clock }
        val source = sequence<Int> {
            timer.inPhase("preparation") {
                clock += 7L
                error("cancelled")
            }
        }.withActiveLocalSearchTime(timer).iterator()

        assertFailsWith<IllegalStateException> { source.hasNext() }
        clock += 1000L

        assertEquals(7L, timer.snapshot().getValue("preparation"))
        assertEquals(7L, timer.snapshot().values.sum())
    }
}
