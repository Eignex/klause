package com.eignex.klause.bnb

import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.simplexToleranceFor
import kotlin.math.abs
import kotlin.math.ulp

internal data class SpatialBnbConfig(
    val numericalMode: Boolean = true,
    val feasibilityTolerance: Double = 1e-6,
    val operatorResidualAbsTol: Double = 0.0,
    val operatorResidualRelTol: Double = 0.0,
    val optimalityTolerance: OptimalityTolerance? = null,
    val integralityTolerance: Double = lpIntegralityTolerance(
        if (numericalMode) simplexToleranceFor(feasibilityTolerance) else SIMPLEX_FEASIBILITY_TOLERANCE,
    ),
    val satisfactionOnly: Boolean = false,
    // The source has no real variables, so fixing every discrete column leaves one point to check.
    val discreteSource: Boolean = false,
    // Per-node spatial caps: exceeding maxTangentRoundsPerNode stops tangent separation and continues to primal
    // checking and branching; exceeding maxObbtColumnsPerNode stops OBBT probing on open nonlinear columns and
    // falls back to open-box splits; exceeding obbtIterationLimit leaves that OBBT direction open; exactTerms
    // sets the Taylor truncation order for exact transcendental enclosures (producing wider sound enclosures).
    val maxTangentRoundsPerNode: Int = 3,
    val maxObbtColumnsPerNode: Int = 8,
    val obbtIterationLimit: Int = 250,
    val exactTerms: Int = 8,
    val pointOnlyTranscendentalFbbt: Boolean = false,
    val lazyTranscendentalEstimators: Boolean = false,
    val tuning: BnbTuning = BnbTuning.DEFAULT,
    val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    val cutTuning: CutTuning = CutTuning.DEFAULT,
) {
    fun minBoxWidth(lo: Double, hi: Double): Double {
        if (!numericalMode) return 0.0
        val scale = maxOf(1.0, abs(lo), abs(hi))
        val tolFloor = spatialMinBoxWidthTolerance(feasibilityTolerance) * scale
        val ulpFloor = 4.0 * scale.ulp
        return maxOf(tolFloor, ulpFloor)
    }
}
