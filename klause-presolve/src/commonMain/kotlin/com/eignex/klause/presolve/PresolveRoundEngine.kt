package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl

internal enum class PassOutcome {
    UNCHANGED,

    // A sound cheap applicability check excluded the pass.
    SKIPPED,

    // Analysis stopped without a completed reduction.
    INTERRUPTED,

    CHANGED,

    INFEASIBLE,
}

// Fast-first tiered fixpoint scheduler shared by the source and finite presolve lanes.
internal object PresolveRoundEngine {

    // A host owns its lane's model and change types, so the source lane runs over declarations and the
    // finite lane over root domains under one schedule.
    interface RoundHost {
        // `slice` caps this pass invocation's work; null leaves the host's cancellation in place.
        fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome

        // Invoked whether or not the pass fired.
        fun afterPass(pass: PresolvePass) {}

        // Read at round boundaries for the abort check.
        fun complexity(): Long

        // Factors plus columns, the scale `changedUnits` is weighed against.
        fun modelSize(): Long

        // Factors dropped or added plus columns narrowed, cumulative.
        fun changedUnits(): Long

        // Null parks the pass permanently.
        fun inputRevision(pass: PresolvePass): Long? = null
    }

    class Result(val fired: List<PresolvePass>, val infeasible: Boolean)

    // Escalates by cost tier: FAST passes loop to fixpoint first, then MEDIUM runs once, dropping back
    // to FAST immediately when productive; EXHAUSTIVE runs only once both FAST and MEDIUM stall.
    // Passes above FAST rerun only after other passes changed at least `rerunChangeFraction` of the model.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun run(
        passes: List<PresolvePass>,
        maxRounds: Int,
        cancellation: ExecutionControl,
        budget: PresolveBudget?,
        host: RoundHost,
        abortFraction: Double = 0.001,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): Result {
        val rerunChangeFraction = tuning.rerunChangeFraction
        val maxNonShrinkingRounds = tuning.maxNonShrinkingRounds
        val fastPasses = passes.filter { it.timing == PresolveTiming.FAST }
        val mediumPasses = passes.filter { it.timing == PresolveTiming.MEDIUM }
        val exhaustivePasses = passes.filter { it.timing == PresolveTiming.EXHAUSTIVE }
        val hasHigherTiers = mediumPasses.isNotEmpty() || exhaustivePasses.isNotEmpty()

        var version = 0
        val ranAtVersion = HashMap<PresolvePass, Int>()
        // The host's change counter just after a non-FAST or interrupted pass last ran, so its own change
        // never counts toward re-running it, and the minimum change required before it runs again.
        val unitsAfterRun = HashMap<PresolvePass, Long>()
        val minChangeForRerun = HashMap<PresolvePass, Double>()
        val fired = LinkedHashSet<PresolvePass>()
        val exhausted = HashMap<PresolvePass, Long?>()
        var infeasible = false

        fun due(pass: PresolvePass): Boolean {
            if (ranAtVersion[pass] == version) return false
            if (pass in exhausted) {
                val revision = host.inputRevision(pass)
                if (revision == null || revision == exhausted[pass]) return false
                exhausted.remove(pass)
            }
            val after = unitsAfterRun[pass] ?: return true
            val changedSince = host.changedUnits() - after
            return changedSince > 0 && changedSince >= minChangeForRerun.getValue(pass)
        }

        // Returns bitmask: bit 0 = ran any pass, bit 1 = changed model.
        fun runTier(tier: List<PresolvePass>): Int {
            var ranAny = false
            var changedAny = false
            for (pass in tier) {
                if (cancellation.presolveStopped()) break
                if (!due(pass)) continue
                ranAtVersion[pass] = version
                ranAny = true
                val slice = budget?.passSlice(
                    tuning.passWorkLimit(pass.timing),
                    PresolveTuning.DEFAULT.passWorkLimit(pass.timing),
                    cancellation,
                )
                val size = host.modelSize()
                budget?.recordPass(pass)
                val outcome = host.runPass(pass, slice)
                when (outcome) {
                    PassOutcome.INFEASIBLE -> {
                        fired.add(pass)
                        infeasible = true
                    }

                    PassOutcome.CHANGED -> {
                        fired.add(pass)
                        version++
                        changedAny = true
                    }

                    PassOutcome.UNCHANGED -> if (pass.skipAfterEmpty) exhausted[pass] = host.inputRevision(pass)
                    PassOutcome.SKIPPED, PassOutcome.INTERRUPTED -> Unit
                }
                if (infeasible) break
                if (outcome == PassOutcome.INTERRUPTED ||
                    (pass.timing != PresolveTiming.FAST && outcome != PassOutcome.SKIPPED)
                ) {
                    val fraction = if (outcome == PassOutcome.INTERRUPTED) {
                        tuning.interruptedRerunChangeFraction
                    } else {
                        rerunChangeFraction
                    }
                    unitsAfterRun[pass] = host.changedUnits()
                    minChangeForRerun[pass] = fraction * size
                } else if (pass.timing == PresolveTiming.FAST) {
                    unitsAfterRun.remove(pass)
                    minChangeForRerun.remove(pass)
                }
                host.afterPass(pass)
            }
            return (if (ranAny) 1 else 0) or (if (changedAny) 2 else 0)
        }

        fun substantialReduction(before: Long, after: Long): Boolean {
            val reduced = before - after
            if (reduced <= 0L) return false
            return abortFraction <= 0.0 || reduced.toDouble() >= abortFraction * before
        }

        var round = 0
        var roundStartComplexity = host.complexity()
        var nonShrinkingRounds = 0

        while (round < maxRounds && !cancellation.presolveStopped()) {
            budget?.recordRound()
            var ranAny = false

            if (fastPasses.isNotEmpty()) {
                val fastLimit = if (hasHigherTiers && maxRounds > 1) tuning.maxFastRoundsPerCycle else 1
                var fastRound = 0
                var fastStart = host.complexity()
                var fastNonShrinking = 0
                while (fastRound < fastLimit && !infeasible && !cancellation.presolveStopped()) {
                    val flags = runTier(fastPasses)
                    if ((flags and 1) == 0) break
                    ranAny = true
                    fastRound++
                    if (infeasible || (flags and 2) == 0 || fastLimit == 1) break
                    val fastEnd = host.complexity()
                    val fastReduced = fastStart - fastEnd
                    if (fastReduced > 0L) {
                        fastNonShrinking = 0
                        if (abortFraction > 0.0 && fastReduced.toDouble() < abortFraction * fastStart) break
                    } else if (abortFraction > 0.0 && fastStart > 0L) {
                        fastNonShrinking++
                        if (fastNonShrinking >= maxNonShrinkingRounds) break
                    }
                    fastStart = fastEnd
                }
            }
            if (infeasible || cancellation.presolveStopped()) break

            var droppedBackToFast = false
            if (mediumPasses.isNotEmpty()) {
                val beforeMedium = host.complexity()
                val flags = runTier(mediumPasses)
                if ((flags and 1) != 0) ranAny = true
                if (infeasible || cancellation.presolveStopped()) break
                val mediumChanged = (flags and 2) != 0
                if (mediumChanged && fastPasses.isNotEmpty() && exhaustivePasses.isNotEmpty()) {
                    if (substantialReduction(beforeMedium, host.complexity()) && round + 1 < maxRounds) {
                        droppedBackToFast = true
                    } else {
                        val cleanup = runTier(fastPasses)
                        if ((cleanup and 1) != 0) ranAny = true
                        if (infeasible || cancellation.presolveStopped()) break
                    }
                }
            }

            if (!droppedBackToFast && exhaustivePasses.isNotEmpty()) {
                val flags = runTier(exhaustivePasses)
                if ((flags and 1) != 0) ranAny = true
                if (infeasible) break
            }

            if (infeasible || !ranAny) break
            round++
            val roundEndComplexity = host.complexity()
            val reduced = roundStartComplexity - roundEndComplexity
            if (reduced > 0L) {
                nonShrinkingRounds = 0
                if (abortFraction > 0.0 && reduced.toDouble() < abortFraction * roundStartComplexity) break
            } else if (abortFraction > 0.0 && roundStartComplexity > 0L) {
                nonShrinkingRounds++
                if (nonShrinkingRounds >= maxNonShrinkingRounds) break
            }
            roundStartComplexity = roundEndComplexity
        }
        return Result(fired.toList(), infeasible)
    }
}
