package com.eignex.klause.factor.bool

import com.eignex.util.collections.MutableIntIntMap

internal class AffineXorSeed private constructor(
    val variables: IntArray,
    val localCoordinates: IntArray,
    val rhs: IntArray,
    val dependencies: Array<LongArray>,
    val freeColumns: Int,
    private val denseLocalIndex: IntArray?,
    private val sparseLocalIndex: MutableIntIntMap?,
) {
    constructor(
        coordinates: IntArray,
        rhs: IntArray,
        dependencies: Array<LongArray>,
        freeColumns: Int,
        variables: IntArray = IntArray(coordinates.size) { it },
    ) : this(
        variables = variables,
        localCoordinates = IntArray(variables.size) { coordinates[variables[it]] },
        rhs = rhs,
        dependencies = dependencies,
        freeColumns = freeColumns,
        denseLocalIndex = buildDenseIndex(variables),
        sparseLocalIndex = buildSparseIndex(variables),
    )

    val localCount: Int get() = variables.size
    val words: Int = ((freeColumns.toLong() + 63L) / 64L).toInt()
    val reasonWords: Int = ((freeColumns.toLong() + 64L) / 64L).toInt()
    val initializationWork: Long = initializationWork(variables.size, freeColumns)

    fun localIndex(variable: Int): Int {
        val dense = denseLocalIndex
        if (dense != null) return if (variable in dense.indices) dense[variable] else -1
        return sparseLocalIndex?.getOrDefault(variable, -1) ?: -1
    }

    fun modeledBytes(): Long {
        val indexBytes = denseLocalIndex?.size?.toLong()?.times(Int.SIZE_BYTES)
            ?: (sparseLocalIndex?.size?.toLong()?.times(16L) ?: 0L)
        return modeledBytes(localCount, rhs.size, freeColumns) + indexBytes
    }

    companion object {
        fun compact(
            variables: IntArray,
            localCoordinates: IntArray,
            rhs: IntArray,
            dependencies: Array<LongArray>,
            freeColumns: Int,
        ): AffineXorSeed = AffineXorSeed(
            variables = variables,
            localCoordinates = localCoordinates,
            rhs = rhs,
            dependencies = dependencies,
            freeColumns = freeColumns,
            denseLocalIndex = buildDenseIndex(variables),
            sparseLocalIndex = buildSparseIndex(variables),
        )

        private fun buildDenseIndex(variables: IntArray): IntArray? {
            if (variables.isEmpty()) return IntArray(0)
            var maxVar = 0
            for (v in variables) if (v > maxVar) maxVar = v
            if (maxVar.toLong() > variables.size.toLong() * 4L + 64L) return null
            return IntArray(maxVar + 1) { -1 }.also { map ->
                for (i in variables.indices) map[variables[i]] = i
            }
        }

        private fun buildSparseIndex(variables: IntArray): MutableIntIntMap? {
            if (variables.isEmpty()) return null
            var maxVar = 0
            for (v in variables) if (v > maxVar) maxVar = v
            if (maxVar.toLong() <= variables.size.toLong() * 4L + 64L) return null
            return MutableIntIntMap(variables.size * 2).also { map ->
                for (i in variables.indices) map.put(variables[i], i)
            }
        }

        fun initializationWork(columns: Int, free: Int): Long {
            val words = (free.toLong() + 63L) / 64L
            val reasons = (free.toLong() + 64L) / 64L
            return (columns.toLong() * (words + reasons) + words + reasons + columns * 3L + free + 1L) * 2L + 32L
        }

        fun modeledBytes(columns: Int, rank: Int, free: Int): Long {
            val words = (free.toLong() + 63L) / 64L
            val reasons = (free.toLong() + 64L) / 64L
            val longSlots = columns.toLong() * (words + reasons) + words + reasons
            val intSlots = columns * 3L + free + 1L
            val snapshot = columns * 9L + rank * (words * 8L + 12L)
            return snapshot + longSlots * 8L + intSlots * 4L + columns * 1152L + rank * 8L + 256L
        }
    }
}
