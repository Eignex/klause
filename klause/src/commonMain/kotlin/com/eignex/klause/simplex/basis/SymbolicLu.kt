package com.eignex.klause.simplex.basis

// Pivot coordinates satisfy B(rowOrder(i), columnOrder(j)) = (L U)(i, j).
// Columns name slots in the ordered basis, not columns of the fixed source matrix.
internal class SymbolicLu(val rowOrder: IntArray, val columnOrder: IntArray) {
    val rowPosition = inverse(rowOrder)
    val columnPosition = inverse(columnOrder)

    init {
        require(rowOrder.size == columnOrder.size)
    }

    private fun inverse(order: IntArray): IntArray {
        val position = IntArray(order.size) { -1 }
        for (i in order.indices) {
            require(order[i] in order.indices && position[order[i]] == -1)
            position[order[i]] = i
        }
        return position
    }
}
