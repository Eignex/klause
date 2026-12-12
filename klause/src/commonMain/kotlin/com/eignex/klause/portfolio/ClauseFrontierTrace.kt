package com.eignex.klause.portfolio

import com.eignex.klause.propagation.SharedClause

// Keep immutable portable bodies until rendering the bounded diagnostic after retirement.
internal class ClauseFrontierTrace {
    private val drains = ArrayList<Drain>(MAX_DRAINS)
    private val inputs = ArrayList<Input>(MAX_INPUTS)
    private var activeDrain = -1
    private var slice = 0
    private var inputWords = 0
    private var droppedDrains = 0L
    private var droppedInputs = 0L

    fun begin(localSlice: Int) {
        slice = localSlice
        activeDrain = -1
    }

    fun drain(before: Long, after: Long, inspected: Int, work: Long, branches: Long, branchHash: Long) {
        if (slice !in 1..MAX_SLICES) return
        if (drains.size == MAX_DRAINS) {
            activeDrain = -1
            droppedDrains++
            return
        }
        activeDrain = drains.size
        drains.add(Drain(slice, before, after, inspected, work, branches, branchHash))
    }

    fun imported(clause: SharedClause, origin: Int, index: Int) {
        if (slice !in 1..MAX_SLICES) return
        val words = clause.boolLits.size + clause.atomQuads.size
        if (activeDrain < 0 || inputs.size == MAX_INPUTS || words > MAX_WORDS - inputWords) {
            droppedInputs++
            return
        }
        inputWords += words
        inputs.add(Input(activeDrain, clause, origin, index))
    }

    fun stats(): Map<String, Long> = buildMap {
        put("clauseFrontierMaxSlices", MAX_SLICES.toLong())
        put("clauseFrontierDrains", drains.size.toLong())
        put("clauseFrontierPayloads", inputs.size.toLong())
        put("clauseFrontierDroppedDrains", droppedDrains)
        put("clauseFrontierDroppedInputs", droppedInputs)
        for ((index, drain) in drains.withIndex()) {
            val key = "clauseFrontierDrain" + index
            put(key + "Slice", drain.slice.toLong())
            put(key + "Before", drain.before)
            put(key + "After", drain.after)
            put(key + "Inspected", drain.inspected.toLong())
            put(key + "SessionWork", drain.work)
            put(key + "Branches", drain.branches)
            put(key + "BranchHash", drain.branchHash)
        }
        for ((index, input) in inputs.withIndex()) {
            val key = "clauseFrontierPayload" + index
            val clause = input.clause
            put(key + "Drain", input.drain.toLong())
            put(key + "Index", input.index.toLong())
            put(key + "Origin", input.origin.toLong())
            put(key + "Key", clause.key)
            put(key + "Lbd", clause.lbd.toLong())
            put(key + "Bools", clause.boolLits.size.toLong())
            put(key + "Atoms", clause.atomQuads.size.toLong())
            for ((word, value) in clause.boolLits.withIndex()) put(key + "Bool" + word, value.toLong())
            for ((word, value) in clause.atomQuads.withIndex()) put(key + "Atom" + word, value)
        }
    }

    private class Drain(
        val slice: Int,
        val before: Long,
        val after: Long,
        val inspected: Int,
        val work: Long,
        val branches: Long,
        val branchHash: Long,
    )

    private class Input(val drain: Int, val clause: SharedClause, val origin: Int, val index: Int)

    private companion object {
        const val MAX_SLICES = 6
        const val MAX_DRAINS = 512
        const val MAX_INPUTS = 768
        const val MAX_WORDS = 12_288
    }
}
