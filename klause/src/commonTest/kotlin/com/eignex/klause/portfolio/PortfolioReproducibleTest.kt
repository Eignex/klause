package com.eignex.klause.portfolio

import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioReproducibleTest {
    @Test
    fun `reproducible portfolio should match schedule and incumbents across differing arm durations`() {
        val runs = listOf(1L to 5L, 1_500L to 17L).map { (arm0Ms, arm1Ms) ->
            val clock = TestTimeSource()
            val sequence = ArrayList<Int>()
            val workers = List(3) { arm ->
                val handle = ScriptedSearch(
                    offers = { arm == 0 && it % 2 == 0 },
                    onSlice = {
                        sequence += arm
                        val step = when (arm) {
                            0 -> arm0Ms
                            1 -> arm1Ms
                            else -> 3L
                        }
                        clock += step.milliseconds
                    },
                )
                trackingWorker("worker$arm", arm, handle).also {
                    if (arm == 0) {
                        it.family = ArmFamily.LocalSearch
                        it.restartingSearch = true
                    }
                }
            }
            val result = Portfolio.thompson(
                workers,
                baseSliceWork = 2,
                maxSliceWork = 8,
                minShares = doubleArrayOf(0.15, 0.0, 0.0),
                reseedStaleThreshold = 0,
            ).apply {
                reproducible = true
                runTimeSource = clock
            }.use { portfolio ->
                portfolio.minimize(ExecutionControl { sequence.size >= 30 })
            }
            sequence to assertIs<MinimizeResult.WithSample>(result).objectiveValue
        }

        assertEquals(runs[0].first, runs[1].first)
        assertEquals(runs[0].second, runs[1].second)
    }

    @Test
    fun `reproducible portfolio should check every improving incumbent without wall pacing`() {
        val counts = listOf(1L, 250L).map { checkMs ->
            val clock = TestTimeSource()
            var slices = 0
            val workers = listOf(
                trackingWorker("fast", 0, ScriptedSearch({ true }, perSlice = 12) { slices++ }),
                trackingWorker("idle", 1, ScriptedSearch({ false }) {}),
            )
            var checks = 0
            val check = WitnessCheck { _, _ ->
                checks++
                clock += checkMs.milliseconds
                null
            }
            val result = Portfolio.thompson(workers, baseSliceWork = 2, maxSliceWork = 2, witnessCheck = check).apply {
                reproducible = true
                runTimeSource = clock
            }.use { it.minimize(ExecutionControl { slices >= 3 }) }
            checks to assertIs<MinimizeResult.WithSample>(result).objectiveValue
        }

        assertEquals(counts[0], counts[1])
        assertEquals(36, counts[0].first)
        assertEquals(964.0, counts[0].second)
    }

    @Test
    fun `reproducible portfolio should exit auxiliary trials by charged work regardless of clock rate`() {
        val visits = listOf(1L, 5_000L).map { stepMs ->
            val clock = TestTimeSource()
            val sequence = ArrayList<Int>()
            val probe = object : ResumableSearch {
                private var spent = 0L
                override val isDone: Boolean get() = false
                override val stats: SolveStats get() = SolveStats.EMPTY
                override val work: Long get() = spent
                override fun runSlice(
                    global: ExecutionControl,
                    sliceMillis: Long,
                    sliceNodes: Long,
                    onIncumbent: (MinimizeResult.WithSample) -> Unit,
                ): MinimizeResult? {
                    assertNull(global.deadline())
                    assertEquals(Long.MAX_VALUE, sliceMillis)
                    sequence += 1
                    clock += stepMs.milliseconds
                    spent += sliceNodes
                    return null
                }
            }
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { sequence += 0 }),
                trackingWorker("probe", 1, probe),
            )
            Portfolio.thompson(workers, baseSliceWork = 100L, maxSliceWork = 500L, reseedStaleThreshold = 0).apply {
                reproducible = true
                incumbentProbeArms = setOf(1)
                runTimeSource = clock
            }.use { it.minimize(ExecutionControl { sequence.size >= 25 }) }
            sequence
        }

        assertEquals(visits[0], visits[1])
        assertTrue(visits[0].count { it == 1 } > 1)
    }

    @Test
    fun `reproducible scenario should reject parallel lanes`() {
        assertFailsWith<IllegalArgumentException> {
            PortfolioScenario(cores = 2, arms = 2, kind = Kind.CSP, engine = EngineMix.MIXED, reproducible = true)
        }
    }
}
