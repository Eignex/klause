package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceExtension.Piecewise.Segment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

internal data class MipPiecewiseLinear(
    val input: String,
    val result: String,
    val points: List<Pair<SourceNumber, SourceNumber>>,
    val outerSlopes: Pair<SourceNumber, SourceNumber>? = null,
) : MipGeneralRelation {
    override fun capture(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension? = try {
        captureUnchecked(column, cancellation, error)
    } catch (_: SourceNumberInterrupted) {
        null
    }

    private fun captureUnchecked(
        column: (String) -> Int,
        cancellation: ExecutionControl,
        error: (String) -> Nothing,
    ): LinearSourceExtension? {
        if (cancellation()) return null
        if (points.isEmpty()) error("a piecewise-linear function requires a breakpoint")
        if (outerSlopes == null && points.size < 2) error("implicit extrapolation requires two breakpoints")
        val checkpoint = cancellation.sourceNumberCheckpoint()
        val exactPoints = points.map { (x, y) ->
            if (cancellation.stoppedAfter()) return null
            x.toFraction(checkpoint) to y.toFraction(checkpoint)
        }
        val exactSlopes = outerSlopes?.let { (left, right) ->
            left.toFraction(checkpoint) to right.toFraction(checkpoint)
        }
        if (exactSlopes == null &&
            (exactPoints[0].first == exactPoints[1].first ||
                exactPoints[exactPoints.lastIndex - 1].first == exactPoints.last().first)
        ) error("piecewise-linear extrapolation requires distinct first and last pairs of input values")
        val segments = ArrayList<Segment>(exactPoints.size + if (exactSlopes != null) 1 else 0)
        if (exactSlopes != null) {
            if (cancellation.stoppedAfter()) return null
            val (x, y) = exactPoints.first()
            segments.add(Segment(null, x, exactSlopes.first, y - exactSlopes.first * x))
        }
        for (index in 0 until exactPoints.lastIndex) {
            if (cancellation.stoppedAfter()) return null
            val (first, y1) = exactPoints[index]
            val (last, y2) = exactPoints[index + 1]
            if (first > last) error("piecewise-linear points must be in ascending input order")
            if (first < last) {
                val slope = (y2 - y1) * (last - first).reciprocal()
                segments.add(
                    Segment(
                        first.takeIf { exactSlopes != null || index != 0 },
                        last.takeIf { exactSlopes != null || index + 1 != exactPoints.lastIndex },
                        slope,
                        y1 - slope * first,
                    ),
                )
            } else if (index > 0 && exactPoints[index - 1].first == first) {
                if (exactSlopes != null) error("a piecewise-linear step permits two values per input")
                // A point between two jumps is an isolated graph value at that input.
                segments.add(Segment(first, first, BigFraction.ZERO, y1))
            }
        }
        if (exactSlopes != null) {
            if (cancellation.stoppedAfter()) return null
            val (x, y) = exactPoints.last()
            segments.add(Segment(x, null, exactSlopes.second, y - exactSlopes.second * x))
        }
        if (cancellation()) return null
        return LinearSourceExtension.Piecewise(column(input), column(result), segments)
    }
}
