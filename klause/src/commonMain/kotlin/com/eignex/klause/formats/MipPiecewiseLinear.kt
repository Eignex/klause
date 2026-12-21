package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceExtension.Piecewise.Segment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class MipPiecewiseLinear(
    val input: String,
    val result: String,
    val points: List<Pair<BigFraction, BigFraction>>,
    val outerSlopes: Pair<BigFraction, BigFraction>? = null,
) : MipGeneralRelation {
    override fun capture(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension? {
        if (cancellation()) return null
        if (points.isEmpty()) error("a piecewise-linear function requires a breakpoint")
        if (outerSlopes == null && points.size < 2) error("implicit extrapolation requires two breakpoints")
        if (outerSlopes == null &&
            (points[0].first == points[1].first || points[points.lastIndex - 1].first == points.last().first)
        ) error("piecewise-linear extrapolation requires distinct first and last pairs of input values")
        val segments = ArrayList<Segment>(points.size + if (outerSlopes != null) 1 else 0)
        if (outerSlopes != null) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val (x, y) = points.first()
            segments.add(Segment(null, x, outerSlopes.first, y - outerSlopes.first * x))
        }
        for (index in 0 until points.lastIndex) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val (first, y1) = points[index]
            val (last, y2) = points[index + 1]
            if (first > last) error("piecewise-linear points must be in ascending input order")
            if (first < last) {
                val slope = (y2 - y1) * (last - first).reciprocal()
                segments.add(
                    Segment(
                        first.takeIf { outerSlopes != null || index != 0 },
                        last.takeIf { outerSlopes != null || index + 1 != points.lastIndex },
                        slope,
                        y1 - slope * first,
                    ),
                )
            } else if (index > 0 && points[index - 1].first == first) {
                if (outerSlopes != null) error("a piecewise-linear step permits two values per input")
                // A point between two jumps is an isolated graph value at that input.
                segments.add(Segment(first, first, BigFraction.ZERO, y1))
            }
        }
        if (outerSlopes != null) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val (x, y) = points.last()
            segments.add(Segment(x, null, outerSlopes.second, y - outerSlopes.second * x))
        }
        if (cancellation()) return null
        return LinearSourceExtension.Piecewise(column(input), column(result), segments)
    }
}
