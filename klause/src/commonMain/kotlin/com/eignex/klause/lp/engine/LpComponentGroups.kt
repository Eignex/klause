package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList

internal class LpComponentGroups(
    val columns: Array<IntArrayList>,
    val rows: Array<IntArrayList>,
    val blocks: Int,
) {
    fun coarsen(
        model: LpModel,
        rowIndex: LpRowIndex,
        mergeWork: Long,
        token: ExecutionControl,
        projection: LpProjectionMeter?,
    ): LpComponentGroups? {
        require(mergeWork >= 0L)
        if (mergeWork == 0L || blocks < 2) return this
        projection?.reserve(12L * blocks + 1L, 4L * blocks, matrix = true)
        val groupOf = IntArray(blocks)
        var groups = 0
        var pending = -1
        var pendingRows = 0L
        var pendingColumns = 0L
        for (block in 0 until blocks) {
            if (token()) return null
            val rowCount = rows[block].size.toLong()
            val columnCount = columns[block].size.toLong()
            if (3L * rowCount + columnCount >= mergeWork) {
                groupOf[block] = groups++
                continue
            }
            val extraCells = pendingRows * columnCount + rowCount * pendingColumns +
                2L * pendingRows * rowCount
            if (pending < 0 || extraCells >= mergeWork) {
                pending = groups++
                pendingRows = 0L
                pendingColumns = 0L
            }
            groupOf[block] = pending
            pendingRows += rowCount
            pendingColumns += columnCount
        }
        if (groups == blocks) return this
        return rebuild(model, rowIndex, groupOf, groups, token, projection)
    }

    // Pack small disconnected blocks into block-diagonal groups when thousands of tiny components would otherwise
    // multiply per-solver object graphs without reducing fill. Large blocks stay separate.
    fun packExcessBlocks(
        model: LpModel,
        rowIndex: LpRowIndex,
        maxBlocks: Int,
        token: ExecutionControl,
        projection: LpProjectionMeter?,
    ): LpComponentGroups? {
        require(maxBlocks >= 2)
        if (blocks <= maxBlocks) return this
        projection?.reserve(12L * blocks + 1L, 4L * blocks, matrix = true)
        val targetRows = maxOf(64L, (model.m.toLong() + maxBlocks - 1L) / maxBlocks)
        val targetCols = maxOf(64L, (model.n.toLong() + maxBlocks - 1L) / maxBlocks)
        val groupOf = IntArray(blocks)
        var groups = 0
        var pending = -1
        var pendingRows = 0L
        var pendingCols = 0L
        for (block in 0 until blocks) {
            if (token()) return null
            val rowCount = rows[block].size.toLong()
            val colCount = columns[block].size.toLong()
            if (rowCount >= targetRows || colCount >= targetCols) {
                groupOf[block] = groups++
                continue
            }
            if (pending < 0 || pendingRows + rowCount > targetRows || pendingCols + colCount > targetCols) {
                pending = groups++
                pendingRows = 0L
                pendingCols = 0L
            }
            groupOf[block] = pending
            pendingRows += rowCount
            pendingCols += colCount
        }
        if (groups == blocks) return this
        return rebuild(model, rowIndex, groupOf, groups, token, projection)
    }

    private fun rebuild(
        model: LpModel,
        rowIndex: LpRowIndex,
        groupOf: IntArray,
        groups: Int,
        token: ExecutionControl,
        projection: LpProjectionMeter?,
    ): LpComponentGroups? {
        val children = groups + if (columns.size > blocks) 1 else 0
        projection?.reserve(3L * model.n + 2L * model.m + blocks,
            4L * model.n + 128L * children + 8L * (model.n.toLong() + model.m), matrix = true)
        val owner = IntArray(model.n) { -1 }
        for (block in 0 until blocks) {
            if (token()) return null
            columns[block].forEach { owner[it] = groupOf[block] }
        }
        val nextColumns = Array(children) { IntArrayList() }
        val nextRows = Array(children) { IntArrayList() }
        // Global index order preserves the sorted coordinate maps required by exact restriction.
        for (column in owner.indices) {
            if (token()) return null
            if (owner[column] >= 0) nextColumns[owner[column]].add(column)
        }
        for (row in 0 until model.m) {
            if (token()) return null
            val from = rowIndex.rowPtr[row]
            val group = if (from == rowIndex.rowPtr[row + 1]) groups else owner[rowIndex.colIdx[from]]
            nextRows[group].add(row)
        }
        projection?.reserve(1L, 64L, matrix = true)
        return LpComponentGroups(nextColumns, nextRows, groups)
    }
}
