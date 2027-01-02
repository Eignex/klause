package com.eignex.klause.propagation

internal class PropagationSessionBuffers(
    val boolPinned: IntArray,
    val intPinnedSet: BooleanArray,
    val intPinnedVal: LongArray,
    val impliedIntUndo: IntArray,
)
