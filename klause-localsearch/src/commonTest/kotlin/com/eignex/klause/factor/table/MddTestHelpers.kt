package com.eignex.klause.factor.table

internal fun pairMdd() = Mdd(
    seq = intArrayOf(0, 1),
    numStatesPerLayer = intArrayOf(1, 2, 1),
    layerStarts = intArrayOf(0, 6, 12),
    transitions = longArrayOf(
        0, 1, 0, 0, 2, 1,
        0, 2, 0, 1, 1, 0,
    ),
    initial = 0,
    accepting = intArrayOf(0),
    recordStride = 3,
)
