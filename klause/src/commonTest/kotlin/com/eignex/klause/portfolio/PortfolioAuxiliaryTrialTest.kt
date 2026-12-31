package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.UnivariateBandit
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioAuxiliaryTrialTest {
    private fun runTimedTrial(slices: Int, preparationPending: Boolean): List<Int> {
        val clock = TestTimeSource()
        val reached = ArrayList<Int>()
        val probe = TrackingResumableSearch(
            null, onRun = {
                reached += 1
                clock += 3_000.milliseconds
            }, preparationPending = preparationPending,
        )
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
            trackingWorker("probe", 1, probe),
        )
        Portfolio.thompson(workers, reseedStaleThreshold = 0).also {
            it.incumbentProbeArms = setOf(1)
            it.runTimeSource = clock
        }.use { it.minimize(ExecutionControl { reached.size >= slices }) }
        return reached
    }

    @Test
    fun `auxiliary trial should finish preparation after siblings`() {
        val reached = ArrayList<Int>()
        var prepSlices = 0
        val prepSearch = object : ChargedSearch({
            reached += 1
            prepSlices++
            5_000L
        }) {
            override val preparationPending: Boolean get() = prepSlices < 3
        }
        Portfolio.thompson(
            listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
                trackingWorker("probe", 1, prepSearch),
                trackingWorker("sibling", 2, ScriptedSearch({ false }) { reached += 2 }),
            ),
            maxSliceWork = 5_000L, reseedStaleThreshold = 0,
        ).use {
            it.incumbentProbeArms = setOf(1)
            it.minimize(ExecutionControl { reached.size >= 20 })
        }
        assertEquals(listOf(0, 0, 1, 1, 2), reached.take(5))
        assertEquals(2 + AUXILIARY_SEARCH_WORK_ALLOWANCES, reached.count { it == 1 })
    }

    @Test
    fun `auxiliary trial should retain search through reseeding`() {
        var calls = 0
        var reseedSlices = 0
        var closed = false
        val reseedSearch = object : ChargedSearch({ n ->
            check(!closed)
            calls++
            reseedSlices++
            n
        }) {
            override fun close() {
                closed = true
            }
        }
        Portfolio.thompson(
            listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { calls++ }),
                trackingWorker("probe", 1, reseedSearch).also { it.family = ArmFamily.LocalSearch },
            ),
            maxSliceWork = 5_000L, reseedStaleThreshold = 1,
        ).use {
            it.incumbentProbeArms = setOf(1)
            it.minimize(ExecutionControl { calls >= 15 })
        }
        assertEquals(AUXILIARY_SEARCH_WORK_ALLOWANCES * 5_000L, reseedSearch.work)
        assertTrue(reseedSlices > 1)
    }

    @Test
    fun `auxiliary search trial should retire after its charged work allowance`() {
        for ((maximum, charge, expectedSlices) in listOf(
            Triple(7L, 2L, 42),
            Triple(21L, 7L, 36),
            Triple(Long.MAX_VALUE, Long.MAX_VALUE, 1),
        )) {
            val reached = ArrayList<Int>()
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
                trackingWorker("probe", 1, ChargedSearch {
                    reached += 1
                    charge
                }),
            )
            Portfolio.thompson(workers, baseSliceWork = 7, maxSliceWork = maximum, reseedStaleThreshold = 0).use {
                it.incumbentProbeArms = setOf(1)
                it.minimize(ExecutionControl { reached.size >= expectedSlices + 4 })
            }
            assertEquals(expectedSlices, reached.count { it == 1 })
            assertEquals(listOf(0, 0), reached.takeLast(2))
        }
    }

    @Test
    fun `auxiliary search without charged work should have a bounded time trial`() {
        assertEquals(listOf(0, 0, 1, 1, 1, 0, 0), runTimedTrial(slices = 7, preparationPending = false))
    }

    @Test
    fun `auxiliary preparation without charged work should have a bounded time trial`() {
        val prep = runTimedTrial(slices = 12, preparationPending = true)
        assertEquals(8, prep.count { it == 1 })
        assertEquals(listOf(0, 0), prep.takeLast(2))
    }

    @Test
    fun `debt repayment should not retire pending preparation or search`() {
        for (preparing in listOf(false, true)) {
            val reached = ArrayList<Int>()
            var slices = 0
            val search = object : ChargedSearch({ n ->
                reached += 1
                if (slices++ >= 15) n else 0L
            }) {
                override val preparationPending: Boolean get() = preparing && slices < 15
            }
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
                trackingWorker("probe", 1, search),
            )
            Portfolio.thompson(workers, maxSliceWork = 5_000L, reseedStaleThreshold = 0).use {
                it.incumbentProbeArms = setOf(1)
                it.minimize(ExecutionControl { reached.size >= 31 })
            }
            assertEquals(AUXILIARY_SEARCH_WORK_ALLOWANCES * 5_000L, search.work)
            assertEquals(listOf(0, 0), reached.takeLast(2))
        }
    }

    @Test
    fun `unproductive auxiliary work should not update retained arm bandit evidence`() {
        val reached = ArrayList<Int>()
        val updates = ArrayList<Int>()
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
            trackingWorker("idle", 1, ScriptedSearch({ false }) { reached += 1 }).also {
                it.family =
                    ArmFamily.LocalSearch
            },
            trackingWorker("probe", 2, ScriptedSearch({ false }) { reached += 2 }),
        )
        val base = fixedBandit(3, 0)
        val bandit = object : UnivariateBandit by base {
            override fun update(armIndex: Int, value: Double, weight: Double) {
                updates += armIndex
            }
        }
        Portfolio(workers, bandit, maxSliceWork = 5_000L, reseedStaleThreshold = 0).use {
            it.incumbentProbeArms = setOf(2)
            it.minimize(ExecutionControl { reached.count { arm -> arm < 2 } >= 30 })
        }
        assertEquals(reached.filter { it < 2 }, updates)
    }

    @Test
    fun `auxiliary trial should preserve subsequent retained policy choices`() {
        fun choices(continueTrial: Boolean, admittedBeforeIncumbent: Boolean, withProof: Boolean): List<Int> {
            val reached = ArrayList<Int>()
            var finderVisited = false
            val trial = ObservedSearch(ScriptedSearch({ false }) {}) {
                if (continueTrial || !finderVisited) null else MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
            }
            val finder = trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) {
                reached += 0
                finderVisited = true
            })
                .also { it.family = ArmFamily.LocalSearch }
            val retained = trackingWorker("retained", 1, ScriptedSearch({ false }) { reached += 1 })
            val auxiliary = trackingWorker("probe", 2, trial)
            val workers = if (admittedBeforeIncumbent) mutableListOf(auxiliary, finder, retained)
            else mutableListOf(finder, retained, auxiliary)
            if (withProof) {
                var proofVisits = 0
                val proof = ObservedSearch(ScriptedSearch({ false }) { proofVisits++ }) {
                    if (proofVisits == 3) MinimizeResult.Unknown(TerminationReason.BudgetExhausted) else null
                }
                workers.add(proofWorker("proof", 3, proof))
            }
            Portfolio.thompson(workers, seed = 0, maxSliceWork = 5_000L, reseedStaleThreshold = 0)
                .also { it.runTimeSource = TestTimeSource() }
                .use {
                    it.incumbentProbeArms = setOf(if (admittedBeforeIncumbent) 0 else 2)
                    it.minimize(ExecutionControl { reached.size >= 16 })
                }
            return reached
        }
        for (before in listOf(false, true)) {
            for (withProof in listOf(false, true)) {
                assertEquals(choices(false, before, withProof), choices(true, before, withProof))
            }
        }
    }

    @Test
    fun `auxiliary trial should preserve ordinary family work allowances`() {
        for (charged in listOf(false, true)) {
            val clock = TestTimeSource()
            val allowances = ArrayList<Long>()
            val probe = ScriptedSearch({ false }) { clock += 1_000.milliseconds }
            val observedProbe = object : ResumableSearch by probe {
                override val work: Long get() = if (charged) probe.work else 0L
            }
            val workers = listOf(
                trackingWorker(
                    "finder",
                    0,
                    ObservedSearch(ScriptedSearch({ it == 0 }) {}, { _, n -> allowances += n }),
                ),
                trackingWorker("probe", 1, observedProbe),
            )
            Portfolio.thompson(workers, baseSliceWork = 7, maxSliceWork = 21, reseedStaleThreshold = 0).also {
                it.incumbentProbeArms = setOf(1)
                it.runTimeSource = clock
            }.use { it.minimize(ExecutionControl { allowances.size >= 2 }) }
            assertEquals(listOf(7L, 7L), allowances)
        }
    }
}
