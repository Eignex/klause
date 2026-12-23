package com.eignex.klause.propagation

import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ContiguousColumnPromotion
import com.eignex.klause.util.SharingMemoryObservation

internal class BooleanReasons private constructor(
    private val assignments: BooleanAssignments,
    private val levels: IntArray? = null,
    private val factors: IntArray? = null,
    private val premises: Array<IntArray?>? = null,
    private val positions: IntArray? = null,
    private val nativeLevels: PagedPropagationInts? = null,
    private val nativeFactors: PagedPropagationInts? = null,
    private val nativePremises: NativeBoolAntecedents? = null,
    private val nativePositions: PagedPropagationInts? = null,
    private val rootFactors: RootBoolReasons? = null,
) {
    val storesAntecedents: Boolean get() = nativePremises != null || premises != null

    fun materializeLevels(): IntArray = nativeLevels?.materialize() ?: checkNotNull(levels)

    fun materializeFactors(): IntArray = nativeFactors?.materialize() ?: checkNotNull(factors)

    fun materializeAntecedents(): Array<IntArray?> = nativePremises?.materialize() ?: checkNotNull(premises)

    fun levelAt(variable: Int): Int =
        nativeLevels?.get(variable) ?: levels?.get(variable) ?: if (assignments.assignedAt(variable)) 0 else -1

    // A lazy reason may cite only pins logged before its deduction.
    fun positionAt(variable: Int): Int =
        nativePositions?.get(variable) ?: positions?.get(variable) ?: 0

    fun recordPosition(variable: Int, position: Int) {
        nativePositions?.set(variable, position) ?: checkNotNull(positions).set(variable, position)
    }

    fun factorAt(variable: Int): Int =
        nativeFactors?.get(variable) ?: factors?.get(variable) ?: rootFactors?.get(variable) ?: -1

    val scanWork: Long
        get() = nativeFactors?.scanWork ?: checkNotNull(factors).size.toLong()

    fun forEachFactorPage(visit: () -> Unit, action: (IntArray) -> Unit) {
        nativeFactors?.forEachStoredPage(visit) { _, page -> action(page) } ?: action(checkNotNull(factors))
    }

    inline fun remapNativeFactors(remap: IntArray, baseFactorCount: Int, crossinline visit: () -> Unit) {
        val reasons = checkNotNull(nativeFactors)
        reasons.forEachStoredPage({ visit() }) { start, page ->
            for (offset in page.indices) {
                visit()
                val factor = page[offset]
                if (factor >= baseFactorCount) {
                    val index = remap.getOrElse(factor - baseFactorCount) { -1 }
                    reasons[start + offset] = if (index >= 0) baseFactorCount + index else -1
                }
            }
        }
    }

    inline fun remapNativePbFactors(remap: IntArray, crossinline visit: () -> Unit) {
        val reasons = nativeFactors ?: return
        reasons.forEachStoredPage({ visit() }) { start, page ->
            for (offset in page.indices) {
                visit()
                val factor = page[offset]
                if (NativePbRows.isNativePbFactor(factor)) {
                    val nextId = remap.getOrElse(NativePbRows.rowIdOfFactor(factor)) { -1 }
                    reasons[start + offset] = if (nextId >= 0) NativePbRows.NATIVE_PB_FACTOR_BASE - nextId else -1
                }
            }
        }
    }

    fun indexMemory(sample: SharingMemoryObservation): Long {
        nativeLevels?.observeContiguous(sample)
        nativeFactors?.sharingMemory(sample)
        nativePositions?.sharingMemory(sample)
        for (array in listOfNotNull(factors, positions)) {
            sample.ownedArray(array, true)
        }
        return (nativeFactors?.primitiveBytes ?: (factors?.size?.toLong() ?: 0L) * Int.SIZE_BYTES) +
            (nativePositions?.primitiveBytes ?: (positions?.size?.toLong() ?: 0L) * Int.SIZE_BYTES)
    }

    fun antecedentsAt(variable: Int): IntArray? =
        nativePremises?.get(variable) ?: premises?.get(variable)

    fun forEachAntecedent(visit: () -> Unit, action: (IntArray?) -> Unit) {
        nativePremises?.forEach(visit, action) ?: premises?.forEach(action)
    }

    fun antecedentMemory(sample: SharingMemoryObservation) {
        nativePremises?.sharingMemory(sample)
        premises?.let { sample.ownedReferences(it, it.size.toLong(), true) }
    }

    fun record(variable: Int, level: Int, factor: Int, antecedents: IntArray?) {
        nativeLevels?.set(variable, level) ?: levels?.set(variable, level)
        nativeFactors?.set(variable, factor) ?: factors?.set(variable, factor)
        rootFactors?.set(variable, factor)
        nativePremises?.set(variable, antecedents) ?: premises?.set(variable, antecedents)
    }

    fun clear(variable: Int) {
        nativeLevels?.set(variable, -1) ?: checkNotNull(levels).set(variable, -1)
        nativeFactors?.set(variable, -1) ?: checkNotNull(factors).set(variable, -1)
        // Dense positions are read only for live pins. Reset paged entries to release empty pages.
        nativePositions?.set(variable, 0)
        nativePremises?.set(variable, null) ?: checkNotNull(premises).set(variable, null)
    }

    companion object {
        fun create(
            assignments: BooleanAssignments,
            size: Int,
            compactRoot: Boolean,
            assumptions: Assumptions,
            native: Boolean,
            promotion: ContiguousColumnPromotion?,
        ): BooleanReasons {
            val keepLevels = !compactRoot || !assumptions.isEmpty || !assumptions.deductions.isEmpty
            val levels = if (keepLevels && !native) IntArray(size) { -1 } else null
            val nativeLevels = if (keepLevels && native) PagedPropagationInts(size, -1, promotion) else null
            return when {
                compactRoot -> BooleanReasons(
                    assignments, levels = levels, nativeLevels = nativeLevels, rootFactors = RootBoolReasons(size),
                )
                native -> BooleanReasons(
                    assignments,
                    nativeLevels = nativeLevels,
                    nativeFactors = PagedPropagationInts(size, -1, promotion),
                    nativePremises = NativeBoolAntecedents(size, promotion),
                    nativePositions = PagedPropagationInts(size, promotion = promotion),
                )
                else -> BooleanReasons(
                    assignments, levels, IntArray(size) { -1 }, arrayOfNulls(size), IntArray(size),
                )
            }
        }

        fun preparation(assignments: BooleanAssignments, size: Int): Sequence<BooleanReasons?> = sequence {
            val levels = prepareAbsentColumn(size)
            val factors = prepareAbsentColumn(size)
            val premises = arrayOfNulls<IntArray>(size)
            yield(null)
            val positions = IntArray(size)
            yield(BooleanReasons(assignments, levels, factors, premises, positions))
        }
    }
}
