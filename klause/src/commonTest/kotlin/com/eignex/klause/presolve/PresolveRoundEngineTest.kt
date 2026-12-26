package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class PresolveRoundEngineTest {
    @Test
    fun `a skipped clause pass should run in the next round once eligible`() {
        val problem = Problem(3, 0, emptyArray(), listOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 2, 4))))
        val outcomes = ArrayList<PassOutcome>()
        val host = object : PresolveRoundEngine.RoundHost {
            var eligible = false
            var liveFactors = 2
            var changed = 0L

            override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome {
                if (pass == PresolvePass.REMOVE_REDUNDANT) {
                    if (eligible) return PassOutcome.UNCHANGED
                    eligible = true
                    changed += 1
                    return PassOutcome.CHANGED
                }
                val outcome = if (eligible && pass.namespaceEligible(problem)) {
                    val matrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
                    val state = MatrixPassState(isFinite = false, passes = listOf(pass))
                    val res = pass.applyMatrix(matrix, state, PresolveContext.EMPTY, ExecutionControl.Never)
                    if (res.changed) {
                        val dropped = liveFactors - matrix.liveSlotCount
                        changed += dropped
                        liveFactors = matrix.liveSlotCount
                        PassOutcome.CHANGED
                    } else {
                        PassOutcome.UNCHANGED
                    }
                } else PassOutcome.SKIPPED
                outcomes.add(outcome)
                return outcome
            }

            override fun complexity(): Long = liveFactors.toLong()
            override fun modelSize(): Long = liveFactors.toLong() + 3
            override fun changedUnits(): Long = changed
        }

        PresolveRoundEngine.run(listOf(PresolvePass.SUBSUME_CLAUSES, PresolvePass.REMOVE_REDUNDANT),
            2, ExecutionControl.Never, null, host)

        assertEquals(listOf(PassOutcome.SKIPPED, PassOutcome.CHANGED), outcomes)
        assertEquals(1, host.liveFactors)
    }

    private class ScriptedHost(
        private val size: Long,
        private val changes: Map<PresolvePass, List<Long>>,
        private val decreasingComplexity: Boolean = false,
        val budget: PresolveBudget? = null,
        private val work: Map<PresolvePass, Long> = emptyMap(),
        private val interrupted: Set<PresolvePass> = emptySet(),
        private val narrowed: Boolean = false,
        private val fixed: Boolean = false,
    ) : PresolveRoundEngine.RoundHost {
        val runs = ArrayList<PresolvePass>()
        private var units = 0L

        override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome = budget.observe(
            pass, PresolveLane.SOURCE, { PresolveSizeStats(size.toInt(), 0, 0, size) },
        ) { invocation ->
            val change = changes[pass]?.getOrNull(runs.count { it == pass }) ?: 0L
            runs.add(pass)
            budget?.charge(work[pass] ?: 0L)
            invocation?.let {
                when {
                    fixed -> {
                        it.fixedColumns = change.toInt()
                        it.outputOccurrences = size + change
                    }
                    narrowed -> it.narrowedColumns = change.toInt()
                    else -> it.outputOccurrences = size - change
                }
                it.interrupted = pass in interrupted
            }
            units += change
            val outcome = when {
                change > 0L -> PassOutcome.CHANGED
                pass in interrupted -> PassOutcome.INTERRUPTED
                else -> PassOutcome.UNCHANGED
            }
            invocation.record(outcome)
            outcome
        }

        override fun complexity(): Long = if (decreasingComplexity) size - units else size

        override fun modelSize(): Long = size

        override fun changedUnits(): Long = units
    }

    private fun runs(passes: List<PresolvePass>, host: ScriptedHost): List<PresolvePass> {
        PresolveRoundEngine.run(
            passes,
            PresolveTuning.DEFAULT.maxPresolveRounds,
            ExecutionControl.Never,
            host.budget,
            host,
        )
        return host.runs
    }

    @Test
    fun `a lower abort fraction should retain productive rounds`() {
        val pass = PresolvePass.STRENGTHEN_COEFFICIENTS
        val stopped = ScriptedHost(10_000, mapOf(pass to listOf(5L, 5L)), decreasingComplexity = true)
        val continued = ScriptedHost(10_000, mapOf(pass to listOf(5L, 5L)), decreasingComplexity = true)

        PresolveRoundEngine.run(listOf(pass), 16, ExecutionControl.Never, null, stopped, 0.001)
        PresolveRoundEngine.run(listOf(pass), 16, ExecutionControl.Never, null, continued, 0.0001)

        assertEquals(1, stopped.runs.size)
        assertEquals(3, continued.runs.size)
    }

    @Test
    fun `a round cap should stop a productive schedule`() {
        val pass = PresolvePass.STRENGTHEN_COEFFICIENTS
        val host = ScriptedHost(10_000, mapOf(pass to listOf(100L, 100L, 100L)), decreasingComplexity = true)

        PresolveRoundEngine.run(listOf(pass), 2, ExecutionControl.Never, null, host, 0.0)

        assertEquals(2, host.runs.size)
    }

    @Test
    fun `a cheap pass should rerun after its own change`() {
        val host = ScriptedHost(1_000, mapOf(PresolvePass.STRENGTHEN_COEFFICIENTS to listOf(2L)))

        val runs = runs(listOf(PresolvePass.STRENGTHEN_COEFFICIENTS), host)

        assertEquals(2, runs.size)
    }

    @Test
    fun `an expensive pass should rerun once others change a large enough share of the model`() {
        val host = ScriptedHost(1_000, mapOf(PresolvePass.STRENGTHEN_COEFFICIENTS to listOf(10L)))

        val runs = runs(listOf(PresolvePass.AGGREGATE_SUB_SUMS, PresolvePass.STRENGTHEN_COEFFICIENTS), host)

        assertEquals(2, runs.count { it == PresolvePass.AGGREGATE_SUB_SUMS })
    }

    @Test
    fun `retained row reductions and narrowed columns should both credit an expensive rerun`() {
        val expensive = PresolvePass.AGGREGATE_SUB_SUMS
        val cheap = PresolvePass.STRENGTHEN_COEFFICIENTS
        for (narrowed in listOf(false, true)) {
            for ((yield, expected) in listOf(1L to 1, 50L to 2)) {
                val host = ScriptedHost(
                    1_000, mapOf(expensive to listOf(yield), cheap to listOf(10L)),
                    budget = PresolveBudget(Long.MAX_VALUE), work = mapOf(expensive to 100L), narrowed = narrowed,
                )

                val runs = runs(listOf(expensive, cheap), host)

                assertEquals(expected, runs.count { it == expensive })
            }
        }
    }

    @Test
    fun `a completed parked analysis without a premise revision should ignore later changes`() {
        val parked = PresolvePass.BREAK_SYMMETRIES
        val cheap = PresolvePass.STRENGTHEN_COEFFICIENTS
        val host = ScriptedHost(1_000, mapOf(cheap to listOf(100L)))

        val runs = runs(listOf(parked, cheap), host)

        assertEquals(1, runs.count { it == parked })
    }

    @Test
    fun `an interrupted parity analysis should retry rather than park after another pass changes the model`() {
        val parity = PresolvePass.DERIVE_XOR_UNITS
        val cheap = PresolvePass.STRENGTHEN_COEFFICIENTS
        val host = ScriptedHost(
            1_000, mapOf(cheap to listOf(10L)), budget = PresolveBudget(Long.MAX_VALUE),
            interrupted = setOf(parity),
        )

        val runs = runs(listOf(parity, cheap), host)

        assertEquals(2, runs.count { it == parity })
    }

    @Test
    fun `an expensive interrupted analysis should retry after sufficient accumulated change`() {
        val expensive = PresolvePass.BREAK_SYMMETRIES
        val cheap = PresolvePass.STRENGTHEN_COEFFICIENTS
        val host = ScriptedHost(
            1_000, mapOf(cheap to listOf(50L, 50L)), decreasingComplexity = true,
            budget = PresolveBudget(Long.MAX_VALUE),
            work = mapOf(expensive to 100L), interrupted = setOf(expensive),
        )

        val runs = runs(listOf(expensive, cheap), host)

        assertEquals(listOf(expensive, cheap, cheap, expensive, cheap), runs)
    }

    @Test
    fun `a heavy early pass in a multi-pass round should leave later passes and rounds funded`() {
        val budget = PresolveBudget(16_000L)
        val passes = listOf(
            PresolvePass.STRENGTHEN_COEFFICIENTS,
            PresolvePass.BREAK_SYMMETRIES,
            PresolvePass.DUAL_FIX,
            PresolvePass.SUBSUME_CLAUSES,
        )
        val ran = ArrayList<PresolvePass>()
        var remainingFactors = 100L
        var changedUnits = 0L
        val host = object : PresolveRoundEngine.RoundHost {
            override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome {
                ran.add(pass)
                if (pass == PresolvePass.BREAK_SYMMETRIES) {
                    val share = slice?.admission?.quotaRemaining ?: 0L
                    budget.charge(share)
                    return PassOutcome.INTERRUPTED
                }
                if (pass == PresolvePass.SUBSUME_CLAUSES && remainingFactors == 100L) {
                    if (slice?.invoke() == true) return PassOutcome.INTERRUPTED
                    budget.charge(10L)
                    remainingFactors -= 10L
                    changedUnits += 10L
                    return PassOutcome.CHANGED
                }
                if (pass == PresolvePass.STRENGTHEN_COEFFICIENTS && remainingFactors == 90L) {
                    if (slice?.invoke() == true) return PassOutcome.INTERRUPTED
                    budget.charge(10L)
                    remainingFactors -= 10L
                    changedUnits += 10L
                    return PassOutcome.CHANGED
                }
                return PassOutcome.UNCHANGED
            }
            override fun complexity(): Long = remainingFactors
            override fun modelSize(): Long = remainingFactors
            override fun changedUnits(): Long = changedUnits
            override fun inputRevision(pass: PresolvePass): Long = changedUnits
        }

        val result = PresolveRoundEngine.run(passes, 4, budget.orSpent(ExecutionControl.Never), budget, host)

        assertEquals(80L, remainingFactors)
        assertEquals(listOf(PresolvePass.SUBSUME_CLAUSES, PresolvePass.STRENGTHEN_COEFFICIENTS), result.fired)
        assertTrue(ran.count { it == PresolvePass.STRENGTHEN_COEFFICIENTS } >= 2)
        assertTrue(budget.remaining() > 0L)
    }

    @Test
    fun `an interrupted fast pass should enter cooldown instead of repeating on minor changes`() {
        val fastHeavy = PresolvePass.REMOVE_REDUNDANT
        val cheap = PresolvePass.STRENGTHEN_COEFFICIENTS
        val host = ScriptedHost(
            1_000,
            mapOf(cheap to listOf(10L, 10L, 10L)),
            decreasingComplexity = true,
            budget = PresolveBudget(Long.MAX_VALUE),
            work = mapOf(fastHeavy to 200L),
            interrupted = setOf(fastHeavy),
        )

        val runs = runs(listOf(fastHeavy, cheap), host)

        assertEquals(1, runs.count { it == fastHeavy })
    }

    @Test
    fun `consecutive non-shrinking rounds should abort under a positive abort fraction`() {
        val pass = PresolvePass.STRENGTHEN_COEFFICIENTS
        val host = ScriptedHost(
            1_000,
            mapOf(pass to listOf(1L, 1L, 1L, 1L, 1L)),
            decreasingComplexity = false,
        )

        PresolveRoundEngine.run(listOf(pass), 16, ExecutionControl.Never, null, host, abortFraction = 0.001)

        assertEquals(2, host.runs.size)
    }
}
