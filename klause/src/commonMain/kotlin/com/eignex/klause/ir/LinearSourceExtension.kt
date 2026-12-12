package com.eignex.klause.ir

internal sealed interface LinearSourceExtension {
    class OrderedSet(val columns: List<Int>, val adjacentPair: Boolean) : LinearSourceExtension

    class SemiRange(
        val column: Int,
        val lower: SemanticRational?,
        val upper: SemanticRational?,
    ) : LinearSourceExtension

    class Extremum(
        val result: Int,
        val operands: List<Operand>,
        val constant: SemanticRational?,
        val maximum: Boolean,
    ) : LinearSourceExtension {
        data class Operand(val column: Int, val negated: Boolean = false)
    }

    class BooleanFold(val result: Int, val operands: List<Int>, val conjunction: Boolean) : LinearSourceExtension
}
