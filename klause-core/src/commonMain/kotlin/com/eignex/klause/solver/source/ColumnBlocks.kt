package com.eignex.klause.solver.source

import com.eignex.klause.InternalKlauseApi

// The block that holds each column below [width], a negative one for none, and the place of the column in it.
@InternalKlauseApi
class ColumnBlocks(width: Int, blocks: List<IntArray>) {
    val owners = IntArray(width) { NO_BLOCK }
    val places = IntArray(width)

    init {
        for ((block, columns) in blocks.withIndex()) {
            for ((place, column) in columns.withIndex()) {
                if (column >= width) continue
                owners[column] = block
                places[column] = place
            }
        }
    }

    @InternalKlauseApi
    companion object {
        const val NO_BLOCK = -1
    }
}
