package com.eignex.klause.simplex.exact

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.numbers.BigFraction

// Multipliers orient the equality so its RHS is below the minimum selected by the cited bounds.
// Strict rows contribute -multiplier to the infinitesimal RHS; a negative delta breaks an exact tie.
@InternalKlauseApi
class BigRationalConflict(
    val rows: IntArray,
    val multipliers: List<BigFraction>,
    val bounds: List<ExactSimplexBound>,
)

@InternalKlauseApi
data class ExactSimplexBound(val column: Int, val upper: Boolean)

@InternalKlauseApi
class ExactDoubleBoundedRow(val index: Int, val inequality: ExactRationalInequality, val lower: BigFraction)

// Double-Bounded Reduction split before its mixed-echelon/Hermite column transformation. M. Bromberger,
// "A reduction from unbounded linear mixed arithmetic problems into bounded problems", IJCAR 2018,
// https://doi.org/10.1007/978-3-319-94205-6_22.
@InternalKlauseApi
sealed interface ExactDoubleBoundedSplit {
    @InternalKlauseApi
    data object Infeasible : ExactDoubleBoundedSplit

    @InternalKlauseApi
    data object Unknown : ExactDoubleBoundedSplit

    @InternalKlauseApi
    class Split(val bounded: List<ExactDoubleBoundedRow>, val unbounded: List<Int>) : ExactDoubleBoundedSplit
}
