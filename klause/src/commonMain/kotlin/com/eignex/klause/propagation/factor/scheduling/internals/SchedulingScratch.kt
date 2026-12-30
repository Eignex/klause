package com.eignex.klause.propagation.factor.scheduling.internals

import com.eignex.klause.factor.scheduling.internals.CumulativeThetaTree
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.arrays.emptyLongArray

private const val RETAINED_TASKS = 4096

// Sorting and overflow checks consume the full array. Each sweep overwrites every entry before reading it.
internal class SchedulingScratch {
    private var starts = emptyLongArray()
    private var completions = emptyLongArray()
    private var energies = emptyLongArray()
    private var durations = emptyLongArray()
    private var demands = emptyLongArray()
    private var theta: CumulativeThetaTree? = null
    private var omega: OmegaScratch? = null
    private var mandatory: MandatoryProfile? = null
    private var diffnScratch: DiffnScratch? = null

    fun diffn(n: Int): DiffnScratch {
        if (n > RETAINED_TASKS) return DiffnScratch().also { it.ensureBoxes(n) }
        val scratch = diffnScratch ?: DiffnScratch().also { diffnScratch = it }
        scratch.ensureBoxes(n)
        return scratch
    }

    fun profile(n: Int): MandatoryProfile {
        if (n > RETAINED_TASKS) return MandatoryProfile()
        val profile = mandatory ?: MandatoryProfile().also { mandatory = it }
        profile.clear()
        return profile
    }

    fun starts(n: Int) = borrow(n, starts) { starts = it }
    fun completions(n: Int) = borrow(n, completions) { completions = it }
    fun energies(n: Int) = borrow(n, energies) { energies = it }

    // Effective values stay live across both directions and the subsequent time-table pass.
    fun durations(n: Int) = borrow(n, durations) { durations = it }
    fun demands(n: Int) = borrow(n, demands) { demands = it }

    private inline fun borrow(n: Int, current: LongArray, retain: (LongArray) -> Unit): LongArray {
        if (current.size == n) return current
        val values = LongArray(n)
        if (n <= RETAINED_TASKS) retain(values)
        return values
    }

    fun tree(n: Int, capacity: Long): CumulativeThetaTree {
        val current = theta
        if (current != null && current.matches(n, capacity)) {
            current.clear()
            return current
        }
        val tree = CumulativeThetaTree(n, capacity)
        if (n <= RETAINED_TASKS) theta = tree
        return tree
    }

    fun omegas(n: Int): OmegaScratch {
        val current = omega
        if (current != null && current.est.size == n) return current
        val arrays = OmegaScratch(n)
        if (n <= RETAINED_TASKS) omega = arrays
        return arrays
    }
}

internal fun PropagationState.schedulingBuffers(): SchedulingScratch =
    schedulingScratch ?: SchedulingScratch().also { schedulingScratch = it }
