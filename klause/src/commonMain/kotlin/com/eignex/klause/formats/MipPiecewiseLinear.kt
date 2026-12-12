package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceExtension.Piecewise.Segment
import com.eignex.util.numbers.BigFraction

internal class MipPiecewiseLinear(
    private val input: String,
    private val result: String,
    points: List<Pair<BigFraction, BigFraction>>,
    error: (String) -> Nothing,
) : MipGeneralRelation {
    private val segments: List<Segment>

    init {
        if (points.size < 2) error("a piecewise-linear function requires at least two points")
        if (points.zipWithNext().any { (left, right) -> left.first > right.first }) {
            error("piecewise-linear points must be in ascending input order")
        }
        if (points[0].first == points[1].first || points[points.lastIndex - 1].first == points.last().first) {
            error("piecewise-linear extrapolation requires distinct first and last pairs of input values")
        }
        segments = buildList {
            for (index in 0 until points.lastIndex) {
                val (first, y1) = points[index]
                val (last, y2) = points[index + 1]
                if (first < last) {
                    val slope = (y2 - y1) * (last - first).reciprocal()
                    add(Segment(first.takeIf { index != 0 }, last.takeIf { index + 1 != points.lastIndex },
                        slope, y1 - slope * first))
                } else if (index > 0 && points[index - 1].first == first) {
                    // A point between two jumps is an isolated graph value at that input.
                    add(Segment(first, first, BigFraction.ZERO, y1))
                }
            }
        }
    }

    override fun capture(column: (String) -> Int): LinearSourceExtension =
        LinearSourceExtension.Piecewise(column(input), column(result), segments)
}
