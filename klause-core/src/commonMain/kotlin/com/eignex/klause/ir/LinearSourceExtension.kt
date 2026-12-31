package com.eignex.klause.ir
import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
sealed interface LinearSourceExtension {
    @InternalKlauseApi
    class OrderedSet(val columns: List<Int>, val adjacentPair: Boolean) : LinearSourceExtension

    @InternalKlauseApi
    class SemiRange(
        val column: Int,
        val lower: SemanticRational?,
        val upper: SemanticRational?,
    ) : LinearSourceExtension

    @InternalKlauseApi
    class Complementarity(
        val column: Int,
        val body: Int,
        val lower: SemanticRational?,
        val upper: SemanticRational?,
    ) : LinearSourceExtension

    @InternalKlauseApi
    class Logical(nodes: List<LinearSourcePredicate>, val root: Int) : LinearSourceExtension {
        val nodes = nodes.toList()

        fun hasRealComparison(isRealColumn: (Int) -> Boolean): Boolean = nodes.any { node ->
            node is LinearSourcePredicate.Comparison && node.difference.terms.any { isRealColumn(it.column) }
        }
    }

    @InternalKlauseApi
    class Extremum(
        val result: Int,
        val operands: List<Operand>,
        val constant: SemanticRational?,
        val maximum: Boolean,
    ) : LinearSourceExtension {
        @InternalKlauseApi
        data class Operand(val column: Int, val negated: Boolean = false)
    }

    @InternalKlauseApi
    class BooleanFold(val result: Int, val operands: List<Int>, val conjunction: Boolean) : LinearSourceExtension

    @InternalKlauseApi
    class AbsoluteSum(val result: Int, val operands: List<Int>) : LinearSourceExtension

    @InternalKlauseApi
    class NonzeroCount(val result: Int, val operands: List<Int>) : LinearSourceExtension

    @InternalKlauseApi
    class Piecewise(val input: Int, val result: Int, val segments: List<Segment>) : LinearSourceExtension {
        @InternalKlauseApi
        data class Segment(
            val lower: BigFraction?,
            val upper: BigFraction?,
            val slope: BigFraction,
            val offset: BigFraction,
        ) {
            fun value(point: BigFraction): BigFraction = slope * point + offset
        }
    }
}
