package com.eignex.klause.ir

internal sealed interface LinearSourceExtension {
    class OrderedSet(val columns: List<Int>, val adjacentPair: Boolean) : LinearSourceExtension

    class SemiRange(
        val column: Int,
        val lower: SemanticRational?,
        val upper: SemanticRational?,
    ) : LinearSourceExtension
}
