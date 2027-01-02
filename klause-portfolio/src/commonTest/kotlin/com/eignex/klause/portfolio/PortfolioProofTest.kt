package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.stats.CoreGuidedStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class PortfolioProofTest {
    private fun fundedCoreStats(grants: Long = 1L) =
        SolveStats(coreGuided = CoreGuidedStats(continuationGrants = grants))

    @Test
    fun `funded core coverage should run promptly alongside improvement variants`() {
        var completeVisits = 0
        var variantVisits = 0
        var coreVisits = 0
        val completeBase = ScriptedSearch({ it == 0 }) { completeVisits++ }
        val complete = object : ResumableSearch by completeBase {
            override val work: Long get() = completeBase.work + if (completeVisits > 0) 100_000L else 0L
        }
        val core = statsSearch(onSlice = { coreVisits++ }) { fundedCoreStats() }
        Portfolio.thompson(
            listOf(
                trackingWorker("complete", 0, complete),
                trackingWorker("variant", 1, ScriptedSearch({ false }) { variantVisits++ })
                    .also { it.improvementOnly = true },
                proofWorker("core", 2, core, retainCoverage = true),
            ),
            seed = 0, maxSliceWork = 20_000L, reseedStaleThreshold = 0,
        ).also { it.runTimeSource = TestTimeSource() }
            .use { it.minimize(ExecutionControl { coreVisits >= 3 || variantVisits >= 8 || completeVisits >= 8 }) }
        assertEquals(3, coreVisits)
        assertEquals(1, variantVisits)
    }

    @Test
    fun `retiring funded core worker should restore peer slice growth`() {
        val offers = ArrayList<Long>()
        var retireVisits = 0
        val retiringCore = object : ObservedSearch(
            ScriptedSearch({ false }) { retireVisits++ },
            verdict = { if (retireVisits == 2) MinimizeResult.Unknown(TerminationReason.BudgetExhausted) else null },
        ) {
            override val stats: SolveStats get() = fundedCoreStats()
        }
        val peer = ObservedSearch(ScriptedSearch({ it == 0 }) {}, onOffer = { _, n ->
            if (retireVisits >= 2) offers += n
        })
        Portfolio.thompson(
            listOf(trackingWorker("complete", 0, peer), proofWorker("core", 1, retiringCore, retainCoverage = true)),
            baseSliceWork = 7L, maxSliceWork = 21L, reseedStaleThreshold = 0,
        ).also { it.runTimeSource = TestTimeSource() }
            .use { it.minimize(ExecutionControl { offers.size >= 3 }) }
        assertTrue(offers.last() > 7L)
    }

    @Test
    fun `funded core coverage should wait for active sibling work despite an idle peer`() {
        val clock = TestTimeSource()
        var visits = 0
        var idleCoreVisits = 0
        var lastCoverage = 0L
        val idleBase = ScriptedSearch({ it == 0 }) {
            visits++
            clock += 1.milliseconds
        }
        val idle = object : ResumableSearch by idleBase {
            override val work: Long get() = minOf(5_000L, idleBase.work)
        }
        val full = ScriptedSearch({ false }) {
            visits++
            clock += 1.milliseconds
        }
        val idleCore = statsSearch(onSlice = {
            if (idleCoreVisits > 0) assertTrue(full.work - lastCoverage >= 10_000L)
            lastCoverage = full.work
            idleCoreVisits++
        }) { fundedCoreStats() }
        Portfolio.thompson(
            listOf(
                trackingWorker("idle", 0, idle),
                trackingWorker("c", 1, full),
                proofWorker("core", 2, idleCore, true),
            ),
            seed = 0, maxSliceWork = 20_000L, reseedStaleThreshold = 0,
        ).also { it.runTimeSource = clock }
            .use { it.minimize(ExecutionControl { idleCoreVisits >= 3 || visits >= 32 }) }
        assertEquals(3, idleCoreVisits)
    }

    @Test
    fun `funded core turns should keep fresh sibling coverage and bounded work offers`() {
        for (maximum in listOf(7L, 21L, 35L)) {
            var completeVisits = 0
            var lastCompleteVisit = 0
            val offers = ArrayList<Pair<Long, Long>>()
            val coverage = ArrayList<Long>()
            val complete = ObservedSearch(
                ScriptedSearch({ it == 0 }) { completeVisits++ },
                onOffer = { _, n -> if (offers.isNotEmpty()) coverage += n },
            )
            val core = object : ObservedSearch(
                ScriptedSearch({ false }) {
                    assertTrue(completeVisits > lastCompleteVisit)
                    lastCompleteVisit =
                        completeVisits
                },
                onOffer = { ms, n -> offers += ms to n },
            ) {
                override val stats: SolveStats get() = fundedCoreStats(if (offers.isEmpty()) 0L else 1L)
            }
            Portfolio.thompson(
                listOf(trackingWorker("complete", 0, complete), proofWorker("core", 1, core, true)),
                seed = 0, baseSliceWork = 7L, maxSliceWork = maximum, reseedStaleThreshold = 0,
            ).also { it.runTimeSource = TestTimeSource() }
                .use { it.minimize(ExecutionControl { offers.size >= 3 || completeVisits >= 16 }) }

            assertEquals(3, offers.size)
            assertEquals(7L, offers.first().second)
            assertTrue(offers.drop(1).all { it.first <= 60_000L } && offers.drop(1).any { it.first > 2_000L })
            assertTrue(offers.drop(1).all { it.second in minOf(28L, maximum)..maximum })
            assertTrue(coverage.isNotEmpty() && coverage.all { it == 7L })
        }
    }

    @Test
    fun `proof continuation should follow charged family work`() {
        var ordinaryVisits = 0
        var proofVisits = 0
        val quietBase = ScriptedSearch({ false }) { ordinaryVisits++ }
        val quiet = object : ResumableSearch by quietBase {
            override val work: Long get() = minOf(5_000L, quietBase.work)
        }
        val proof = ObservedSearch(ScriptedSearch({ false }) { proofVisits++ }) {
            if (proofVisits == 3) MinimizeResult.Unknown(TerminationReason.BudgetExhausted) else null
        }
        Portfolio.thompson(
            listOf(
                trackingWorker("progressing", 0, ScriptedSearch({ it == 0 || it >= 2 }) { ordinaryVisits++ }),
                trackingWorker("quiet", 1, quiet),
                proofWorker("proof", 2, proof),
            ),
            seed = 0, reseedStaleThreshold = 0,
        ).also { it.runTimeSource = TestTimeSource() }
            .use { it.minimize(ExecutionControl { proofVisits >= 3 || ordinaryVisits >= 32 }) }
        assertEquals(3, proofVisits)
        assertEquals(5_000L, quiet.work)
    }

    @Test
    fun `proof continuation should receive an expanded family deadline`() {
        var familyVisits = 0
        val offers = ArrayList<Pair<Long, Long>>()
        val deadlineProof = ObservedSearch(
            ScriptedSearch({ false }) {},
            onOffer = { ms, n -> offers += ms to n },
            verdict = { if (offers.size == 2) MinimizeResult.Unknown(TerminationReason.BudgetExhausted) else null },
        )
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ false }) { familyVisits++ }),
            trackingWorker("finder", 1, ScriptedSearch({ it == 0 }) { familyVisits++ }).also {
                it.family = ArmFamily.LocalSearch
            },
            trackingWorker("q0", 2, ScriptedSearch({ false }) { familyVisits++ }).also {
                it.family = ArmFamily.LocalSearch
            },
            trackingWorker("q1", 3, ScriptedSearch({ false }) { familyVisits++ }).also {
                it.family = ArmFamily.LocalSearch
            },
            proofWorker("proof", 4, deadlineProof),
        )
        val clock = TestTimeSource()
        Portfolio.thompson(workers, seed = 0, reseedStaleThreshold = 0).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 1.seconds) or ExecutionControl {
                offers.size >= 2 || familyVisits >= 16
            })
        }
        assertEquals(listOf(5_000L, 5_000L), offers.map { it.second })
        assertTrue(offers[1].first > offers[0].first * 1.5)
    }

    @Test
    fun `supplemental proof should wait for fresh sibling work between turns`() {
        for (improvesAfter in listOf(false, true)) {
            var completeVisits = 0
            var lastComplete = 0
            var proofVisits = 0
            val proof = ObservedSearch(ScriptedSearch({ false }) {
                assertTrue(completeVisits > lastComplete)
                lastComplete = completeVisits
                proofVisits++
            }) { if (proofVisits == 3) MinimizeResult.Unknown(TerminationReason.BudgetExhausted) else null }
            Portfolio.thompson(
                listOf(
                    trackingWorker("c", 0, ScriptedSearch({ it == 0 || (improvesAfter && it >= 2) }) {
                        completeVisits++
                    }),
                    proofWorker("p", 1, proof, retainCoverage = true),
                ),
                seed = 0, reseedStaleThreshold = 0,
            ).also { it.runTimeSource = TestTimeSource() }
                .use { it.minimize(ExecutionControl { proofVisits >= 3 || completeVisits >= 8 }) }
            assertEquals(3, proofVisits)
        }
    }

    @Test
    fun `supplemental proof should wait until an improving complete sibling finishes its burst`() {
        var cVisits = 0
        var pVisits = 0
        val waitProof = ObservedSearch(ScriptedSearch({ false }) {
            assertEquals(4, cVisits)
            pVisits++
        }) {
            MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
        }
        Portfolio.thompson(
            listOf(trackingWorker("c", 0, ScriptedSearch({ it < 3 }) { cVisits++ }), proofWorker("p", 1, waitProof)),
            seed = 0, reseedStaleThreshold = 0,
        ).also { it.runTimeSource = TestTimeSource() }
            .use { it.minimize(ExecutionControl { pVisits > 0 }) }
        assertEquals(1, pVisits)
    }

    @Test
    fun `supplemental proof should retain initial complete coverage across peer work levels`() {
        for (initialWork in listOf(0L, 2_500L, 5_000L)) {
            val visits = IntArray(2)
            var trialVisits = 0
            val complete = List(2) { arm ->
                val base = ScriptedSearch({ true }) { visits[arm]++ }
                object : ResumableSearch by base {
                    override val work: Long get() = if (visits[arm] == 1) initialWork else base.work
                }
            }
            val trial = ScriptedSearch({ false }) {
                assertTrue(complete.all { it.work >= 5_000L })
                trialVisits++
            }
            Portfolio.thompson(
                complete.mapIndexed { arm, s -> trackingWorker("c$arm", arm, s) } + proofWorker("core", 2, trial, true),
                seed = 0, reseedStaleThreshold = 0,
            ).also { it.runTimeSource = TestTimeSource() }
                .use { it.minimize(ExecutionControl { trialVisits > 0 || visits.sum() >= 8 }) }
            assertEquals(1, trialVisits)
        }
    }

    @Test
    fun `bounded proof preparation should preserve ordinary policy choices and work offers`() {
        fun trace(auxiliary: Boolean, auxiliaryFirst: Boolean): List<Pair<Int, Long>> {
            val reached = ArrayList<Pair<Int, Long>>()
            var visits = 0
            val proof = object : ObservedSearch(
                ScriptedSearch({ false }) { visits++ },
                verdict = { if (visits < 3) null else MinimizeResult.Unknown(TerminationReason.BudgetExhausted) },
            ) {
                override val preparationPending: Boolean get() = visits < 2
                override val stats: SolveStats get() = SolveStats(search = SearchStats(glueClauses = SumResult(
                    visits * 1_000.0)))
            }
            val workers = mutableListOf(
                trackingWorker(
                    "finder",
                    0,
                    ObservedSearch(ScriptedSearch({ it == 0 }) {}, { _, n -> reached += 0 to n }),
                )
                    .also { it.family = ArmFamily.LocalSearch },
                trackingWorker(
                    "retained",
                    1,
                    ObservedSearch(ScriptedSearch({ false }) {}, { _, n -> reached += 1 to n }),
                ),
            )
            if (auxiliary) {
                workers.add(
                    if (auxiliaryFirst) 0 else workers.size,
                    trackingWorker("proof", 2, proof).also { it.auxiliaryProof = true },
                )
            }
            Portfolio.thompson(workers, seed = 0, reseedStaleThreshold = 0).also { it.runTimeSource = TestTimeSource() }
                .use { it.minimize(ExecutionControl { reached.size >= 16 }) }
            assertEquals(auxiliary, visits > 0)
            return reached
        }
        for (auxiliaryFirst in listOf(false, true)) {
            assertEquals(trace(false, auxiliaryFirst), trace(true, auxiliaryFirst))
        }
    }

    @Test
    fun `retained proof arm should improve objective despite bandit favoring restarting finder`() {
        var slices = 0
        val improving = Portfolio(
            listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { slices++ }).also {
                    it.restartingSearch = true
                },
                trackingWorker("retained", 1, ScriptedSearch({ true }, 999.0) { slices++ }),
            ),
            fixedBandit(2, 0), reseedStaleThreshold = 0,
        ).apply {
            reproducible = true
            runTimeSource = TestTimeSource()
        }
            .use { it.minimize(ExecutionControl { slices >= 4 }) }
        assertEquals(997.0, assertIs<MinimizeResult.BestFound>(improving).objectiveValue)
    }

    @Test
    fun `retained proof coverage should schedule silent siblings fairly`() {
        for (workDriven in listOf(false, true)) {
            val clock = TestTimeSource()
            val elapsed = LongArray(3)
            val workers = List(3) { arm ->
                trackingWorker("w$arm", arm, ScriptedSearch({ arm == 0 && it == 0 }) {
                    elapsed[arm] += 100L
                    clock += 100.milliseconds
                }).also { it.restartingSearch = arm == 0 }
            }
            Portfolio(
                workers, fixedBandit(3, 0), reseedStaleThreshold = 0, baseSliceWork = 1, maxSliceWork = 1,
                diagnostics = if (workDriven) PortfolioDiagnostics(64) else null,
            ).also { it.runTimeSource = clock }.use { it.minimize(ExecutionControl { elapsed.sum() >= 6_400L }) }
            val owed = (elapsed.sum() - 100L) / 6
            for (arm in 1..2) assertTrue(elapsed[arm] >= owed - 100L, "work=$workDriven arm=$arm")
            assertTrue(abs(elapsed[1] - elapsed[2]) <= 100L)
        }
    }

    @Test
    fun `retained proof arm should prove optimality before rewarded restarting segments starve it`() {
        val clock = TestTimeSource()
        val visits = IntArray(2)
        var total = 0L
        val finder = statsSearch({ it == 0 }, onSlice = {
            val cost = if (visits[0] == 0) 500L else 1_500L
            visits[0]++
            total += cost
            clock += cost.milliseconds
        }) { SolveStats(search = SearchStats(glueClauses = SumResult(visits[0].toDouble()))) }
        val proof = ObservedSearch(ScriptedSearch({ false }) {
            visits[1]++
            total += 100L
            clock += 100.milliseconds
        }) {
            if (visits[1] == 6) MinimizeResult.Optimal(Sample(BooleanArray(0), LongArray(0)), 999.0) else null
        }
        val proved = Portfolio(
            listOf(trackingWorker("f", 0, finder).also { it.restartingSearch = true }, trackingWorker("r", 1, proof)),
            fixedBandit(2, 0), reseedStaleThreshold = 0,
        ).also { it.runTimeSource = clock }.use { it.minimize(ExecutionControl { total >= 4_500L }) }
        assertIs<MinimizeResult.Optimal>(proved)
    }

    @Test
    fun `proof coverage should reset on improvements and exclude ineligible roles`() {
        for (role in listOf("improving-reset", "restarting", "improvement", "witness")) {
            val clock = TestTimeSource()
            val visits = IntArray(2)
            var elapsed = 0L
            val model = ModelIdentity.of(Any())
            val workers = List(2) { arm ->
                val offers: (Int) -> Boolean = { arm == 0 && (role == "improving-reset" || it == 0) }
                trackingWorker("w$arm", arm, ScriptedSearch(offers) {
                    visits[arm]++
                    elapsed += 500L
                    clock += 500.milliseconds
                }).let { w ->
                    if (role == "improving-reset") {
                        w
                    } else {
                        w.bindEvidence(model, provesResults = arm == 0 || role != "witness")
                    }
                }.also {
                    it.restartingSearch = arm == 0 || role == "restarting"
                    if (arm == 1 && role == "improvement") it.improvementOnly = true
                }
            }
            Portfolio(workers, fixedBandit(2, 0), reseedStaleThreshold = 0).also { it.runTimeSource = clock }
                .use { it.minimize(ExecutionControl { elapsed >= 8_000L }) }
            assertEquals(1, visits[1], role)
        }
    }

    @Test
    fun `proof coverage should transfer to surviving proof arm on retirement`() {
        val clockRet = TestTimeSource()
        val elapsedRet = LongArray(3)
        val finished = TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.BudgetExhausted), onRun = {
            elapsedRet[1] += 100L
            clockRet += 100.milliseconds
        })
        Portfolio(
            listOf(
                trackingWorker("f", 0, ScriptedSearch({ it == 0 }) {
                    elapsedRet[0] += 500L
                    clockRet += 500.milliseconds
                })
                    .also { it.restartingSearch = true },
                trackingWorker("done", 1, finished),
                trackingWorker("live", 2, ScriptedSearch({ false }) {
                    elapsedRet[2] += 100L
                    clockRet += 100.milliseconds
                }),
            ),
            fixedBandit(3, 0), reseedStaleThreshold = 0,
        ).also { it.runTimeSource = clockRet }.use { it.minimize(ExecutionControl { elapsedRet.sum() >= 8_000L }) }
        assertEquals(1, finished.closes)
        assertTrue(elapsedRet[2] >= (elapsedRet[0] - 500L + elapsedRet[2]) / 4 - 500L)
    }

    @Test
    fun `proof coverage share should scale with the number of restarting peers`() {
        val clockShare = TestTimeSource()
        val elapsedShare = LongArray(4)
        val workersShare = List(4) { arm ->
            trackingWorker("w$arm", arm, ScriptedSearch({ arm == 0 && it == 0 }) {
                elapsedShare[arm] += 100L
                clockShare += 100.milliseconds
            }).also { it.restartingSearch = arm != 3 }
        }
        Portfolio(workersShare, fixedBandit(4, 0), reseedStaleThreshold = 0).also { it.runTimeSource = clockShare }
            .use { it.minimize(ExecutionControl { elapsedShare.sum() >= 8_000L }) }
        val expected = (elapsedShare.sum() - 100L) / 8
        assertTrue(elapsedShare[3] in (expected - 100L)..(expected + 400L))
    }
}
