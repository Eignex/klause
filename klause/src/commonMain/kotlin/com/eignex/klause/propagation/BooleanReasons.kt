package com.eignex.klause.propagation

import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ContiguousColumnPromotion

internal class BooleanReasons private constructor(
    private val assignments: BooleanAssignments,
    private var size: Int,
    private var levels: IntArray? = null,
    private var factors: IntArray? = null,
    private var premises: Array<IntArray?>? = null,
    private var positions: IntArray? = null,
    private val nativeLevels: PagedPropagationInts? = null,
    private val nativeFactors: PagedPropagationInts? = null,
    private val nativePremises: NativeBoolAntecedents? = null,
    private var nativePositions: PagedPropagationInts? = null,
    private val rootFactors: RootBoolReasons? = null,
    private val positionPromotion: ContiguousColumnPromotion? = null,
    private var binaryAntecedents: IntArray? = null,
) {
    internal val denseLevels: IntArray? get() = levels
    internal val denseFactors: IntArray? get() = factors
    internal val denseBinaryAntecedents: IntArray? get() = binaryAntecedents
    internal var tracksPositions: Boolean = positions != null || nativePositions != null
        private set
    internal var hasPremises: Boolean = false
        private set

    val storesAntecedents: Boolean get() = nativePremises != null || premises != null

    fun grow(newSize: Int) {
        if (newSize <= size) return
        val nextCap = maxOf(newSize, size * 2)
        levels?.let { arr ->
            if (newSize > arr.size) levels = arr.copyOf(nextCap).apply { fill(-1, arr.size, nextCap) }
        }
        factors?.let { arr ->
            if (newSize > arr.size) factors = arr.copyOf(nextCap).apply { fill(-1, arr.size, nextCap) }
        }
        binaryAntecedents?.let { arr ->
            if (newSize > arr.size) binaryAntecedents = arr.copyOf(nextCap).apply { fill(-1, arr.size, nextCap) }
        }
        positions?.let { arr ->
            if (newSize > arr.size) positions = arr.copyOf(nextCap)
        }
        premises?.let { arr ->
            if (newSize > arr.size) premises = arr.copyOf(nextCap)
        }
        nativeLevels?.grow(newSize)
        nativeFactors?.grow(newSize)
        nativePremises?.grow(newSize)
        nativePositions?.grow(newSize)
        size = newSize
    }

    fun enablePositions() {
        if (tracksPositions) return
        if (factors != null || positionPromotion?.supports(size, Int.SIZE_BYTES) == true) {
            positions = IntArray(maxOf(size, factors?.size ?: size))
        } else {
            nativePositions = PagedPropagationInts(size, promotion = positionPromotion)
        }
        tracksPositions = true
    }

    fun materializeFactors(): IntArray = factors ?: checkNotNull(nativeFactors).materialize()

    fun levelAt(variable: Int): Int =
        levels?.get(variable) ?: nativeLevels?.get(variable) ?: if (assignments.assignedAt(variable)) 0 else -1

    // A lazy reason may cite only pins logged before its deduction.
    fun positionAt(variable: Int): Int =
        positions?.get(variable) ?: nativePositions?.get(variable) ?: 0

    fun recordPosition(variable: Int, position: Int) {
        if (!tracksPositions) return
        positions?.set(variable, position) ?: nativePositions?.set(variable, position)
    }

    fun clearPositionAt(variable: Int) {
        positions?.set(variable, 0) ?: nativePositions?.set(variable, 0)
    }

    fun clearPremiseAt(variable: Int) {
        premises?.set(variable, null) ?: nativePremises?.set(variable, null)
    }

    fun factorAt(variable: Int): Int =
        factors?.get(variable) ?: nativeFactors?.get(variable) ?: rootFactors?.get(variable) ?: -1

    val scanWork: Long
        get() = nativeFactors?.scanWork ?: checkNotNull(factors).size.toLong()

    fun forEachFactorPage(visit: () -> Unit, action: (IntArray) -> Unit) {
        nativeFactors?.forEachStoredPage(visit) { _, page -> action(page) } ?: action(checkNotNull(factors))
    }

    inline fun remapNativeFactors(remap: IntArray, baseFactorCount: Int, crossinline visit: () -> Unit) {
        val dense = denseFactors
        if (dense != null) {
            for (i in dense.indices) {
                visit()
                val factor = dense[i]
                if (factor >= baseFactorCount) {
                    val index = remap.getOrElse(factor - baseFactorCount) { -1 }
                    dense[i] = if (index >= 0) baseFactorCount + index else -1
                }
            }
            return
        }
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
        val dense = denseFactors
        if (dense != null) {
            for (i in dense.indices) {
                visit()
                val factor = dense[i]
                if (NativePbRows.isNativePbFactor(factor)) {
                    val nextId = remap.getOrElse(NativePbRows.rowIdOfFactor(factor)) { -1 }
                    dense[i] = if (nextId >= 0) NativePbRows.NATIVE_PB_FACTOR_BASE - nextId else -1
                }
            }
            return
        }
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

    // Eager antecedent literals or a lazy-reason marker. Null denotes a decision, an assumption or a deduction with no
    // recorded reason, a leaf in conflict analysis.
    fun antecedentsAt(variable: Int): IntArray? {
        if (!hasPremises) return null
        return premises?.get(variable) ?: nativePremises?.get(variable)
    }

    fun recordBinaryAntecedent(variable: Int, literal: Int) {
        binaryAntecedents?.set(variable, literal)
    }

    fun record(variable: Int, level: Int, factor: Int, antecedents: IntArray?) {
        levels?.set(variable, level) ?: nativeLevels?.set(variable, level)
        factors?.set(variable, factor) ?: nativeFactors?.set(variable, factor)
        binaryAntecedents?.set(variable, -1)
        rootFactors?.set(variable, factor)
        if (antecedents != null) {
            hasPremises = true
            premises?.set(variable, antecedents) ?: nativePremises?.set(variable, antecedents)
        } else if (hasPremises) {
            premises?.set(variable, null) ?: nativePremises?.set(variable, null)
        }
    }

    fun clear(variable: Int) {
        levels?.set(variable, -1) ?: nativeLevels?.set(variable, -1)
        factors?.set(variable, -1) ?: nativeFactors?.set(variable, -1)
        binaryAntecedents?.set(variable, -1)
        // Dense positions are read only for live pins. Reset paged entries to release empty pages.
        if (tracksPositions) {
            positions?.set(variable, 0) ?: nativePositions?.set(variable, 0)
        }
        if (hasPremises) {
            premises?.set(variable, null) ?: nativePremises?.set(variable, null)
        }
    }

    companion object {
        fun create(
            assignments: BooleanAssignments,
            size: Int,
            compactRoot: Boolean,
            assumptions: Assumptions,
            native: Boolean,
            promotion: ContiguousColumnPromotion?,
            trackPositions: Boolean = true,
        ): BooleanReasons {
            val keepLevels = !compactRoot || !assumptions.isEmpty || !assumptions.deductions.isEmpty
            val denseNative = native && !compactRoot && promotion != null && promotion.supports(size, Int.SIZE_BYTES)
            val levels = if (keepLevels && (!native || denseNative)) IntArray(size) { -1 } else null
            val nativeLevels = if (keepLevels && native && !denseNative) {
                PagedPropagationInts(size, -1, promotion)
            } else null
            return when {
                compactRoot -> BooleanReasons(
                    assignments,
                    size,
                    levels = levels,
                    nativeLevels = nativeLevels,
                    rootFactors = RootBoolReasons(size),
                )
                denseNative -> BooleanReasons(
                    assignments,
                    size,
                    levels = levels,
                    factors = IntArray(size) { -1 },
                    positions = if (trackPositions) IntArray(size) else null,
                    nativePremises = NativeBoolAntecedents(size, promotion),
                    positionPromotion = promotion,
                    binaryAntecedents = IntArray(size) { -1 },
                )
                native -> BooleanReasons(
                    assignments,
                    size,
                    nativeLevels = nativeLevels,
                    nativeFactors = PagedPropagationInts(size, -1, promotion),
                    nativePremises = NativeBoolAntecedents(size, promotion),
                    nativePositions = if (trackPositions) PagedPropagationInts(size, promotion = promotion) else null,
                    positionPromotion = promotion,
                )
                else -> BooleanReasons(
                    assignments, size, levels, IntArray(size) { -1 }, arrayOfNulls(size), IntArray(size),
                )
            }
        }

        fun preparation(assignments: BooleanAssignments, size: Int): Sequence<BooleanReasons?> = sequence {
            val levels = prepareAbsentColumn(size)
            val factors = prepareAbsentColumn(size)
            val premises = arrayOfNulls<IntArray>(size)
            yield(null)
            val positions = IntArray(size)
            yield(BooleanReasons(assignments, size, levels, factors, premises, positions))
        }
    }
}
