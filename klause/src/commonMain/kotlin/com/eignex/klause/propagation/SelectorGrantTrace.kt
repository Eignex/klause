package com.eignex.klause.propagation

import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.compareTo

internal class SelectorGrantTrace(private val emit: (String) -> Unit) {
    private val events = ArrayList<String>()
    private var grants = 0
    private var omitted = 0
    private var lastPoolVersion = 0L
    private var lastCutoff: Double? = null
    private var seed = -1
    private var firstPublication = true
    private val seenMargins = HashSet<IntegerConflictRow>()
    private val combinations = linkedMapOf<String, CombinationCounts>()
    private val combinationSnapshots = ArrayList<String>()

    fun open(work: Long, offered: Long, state: PropagationState) {
        grants++
        if (grants != 1) return
        state.selectorGrantTrace = this
        record("open $work $offered ${state.currentLevel} ${state.work}")
    }

    fun pooled(version: Long, value: Double) {
        if (grants != 1 || lastPoolVersion == version) return
        lastPoolVersion = version
        record("pool $version $value")
    }

    fun cutoff(value: Double) {
        if (grants != 1 || lastCutoff == value) return
        lastCutoff = value
        record("cutoff $value")
    }

    fun admitted(row: IntegerConflictRow, state: PropagationState) {
        record("admit ${state.work} ${state.currentLevel} ${row.directionHash} ${row.bound} ${row.guard}")
    }

    fun used(row: IntegerConflictRow, state: PropagationState, deductions: Long, consistent: Boolean) {
        record("use ${state.work} ${state.currentLevel} ${row.directionHash} ${row.bound} ${row.guard} " +
            "$deductions $consistent")
    }

    fun publication(value: Double, work: Long, state: PropagationState) {
        if (grants != 1) return
        if (firstPublication) {
            firstPublication = false
            captureCombinations("pre-first")
        }
        snapshot("publish $value $work", state)
    }

    fun beginCombinations(seedFactor: Int) {
        seed = seedFactor
        seenMargins.clear()
    }

    fun combination(stage: String, outcome: String, row: IntegerConflictRow, premise: IntegerConflictRow, work: Long) {
        val counts = combinations.getOrPut("$seed $stage $outcome", ::CombinationCounts)
        counts.attempts++
        counts.work += work
        counts.inputTerms += row.variables.size.toLong() + premise.variables.size
        if (seenMargins.add(row)) counts.marginTerms += row.variables.size
        if (seenMargins.add(premise)) counts.marginTerms += premise.variables.size
        var left = 0
        var right = 0
        while (left < row.variables.size && right < premise.variables.size) {
            val leftVariable = row.variables[left]
            val rightVariable = premise.variables[right]
            when {
                leftVariable < rightVariable -> left++
                rightVariable < leftVariable -> right++
                else -> {
                    counts.sharedTerms++
                    if ((row.coefficients[left] > BIG_ZERO) != (premise.coefficients[right] > BIG_ZERO)) {
                        counts.oppositeTerms++
                    }
                    left++
                    right++
                }
            }
        }
    }

    private fun captureCombinations(window: String) {
        for ((key, counts) in combinations) {
            combinationSnapshots.add("combinations $window $key ${counts.attempts} ${counts.work} " +
                "${counts.inputTerms} ${counts.marginTerms} ${counts.sharedTerms} ${counts.oppositeTerms}")
        }
    }

    private class CombinationCounts {
        var attempts = 0L
        var work = 0L
        var inputTerms = 0L
        var marginTerms = 0L
        var sharedTerms = 0L
        var oppositeTerms = 0L
    }

    fun settle(work: Long, state: PropagationState) {
        if (grants != 1) return
        state.selectorGrantTrace = null
        captureCombinations("first-grant")
        snapshot("settle $work", state)
    }

    private fun snapshot(event: String, state: PropagationState) {
        record("$event ${state.work} ${state.integerRowsDerived} ${state.integerRowAnalysisWork} " +
            "${state.integerRowAttachmentWork} ${state.integerRowPropagationWork} " +
            "${state.integerRowPostInitialUsefulFires} ${state.integerRowRetainedSeedUses} " +
            "${state.integerRowRetainedEndpointUses}")
    }

    private fun record(event: String) {
        if (events.size < 1024) events.add(event) else omitted++
    }

    fun flush() {
        emit("end $grants $omitted")
        events.forEach(emit)
        combinationSnapshots.forEach(emit)
        events.clear()
        combinationSnapshots.clear()
        combinations.clear()
        seenMargins.clear()
    }
}
