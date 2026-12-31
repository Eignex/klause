package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.propagation.PropagationSession
import com.eignex.util.numbers.BigFraction

internal fun real(name: String, lower: Double, upper: Double) =
    SpatialColumnSpec(name, BnbColumnKind.REAL, lower, upper)

internal val rejecting = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected }

// Accepts a point at the objective `value` gives it and rejects one without.
internal fun accepting(exact: Boolean = true, value: (DoubleArray) -> Double?) =
    SpatialWitnessChecker { point, _, _ ->
        when (val objective = value(point)) {
            null -> SpatialWitnessOutcome.Rejected
            else -> SpatialWitnessOutcome.Accepted(
                objective, if (exact) BigFraction.ofDouble(objective) else null, point.copyOf(),
            )
        }
    }

internal fun openAdapter(
    graph: SpatialExpressionGraph,
    config: SpatialBnbConfig,
    checker: SpatialWitnessChecker,
    session: PropagationSession? = null,
) = requireNotNull(
    NumericalSpatialBnbAdapter.open(graph, config, checker, session = session),
)

internal fun openExactAdapter(
    graph: SpatialExpressionGraph,
    config: ExactSpatialBnbConfig,
    checker: SpatialWitnessChecker,
    exactArithmetic: ExactRationalArithmetic,
) = requireNotNull(
    ExactSpatialBnbAdapter.open(graph, config, checker, exactArithmetic = exactArithmetic),
)

internal val tightPruning = BnbConfig().withLpTolerances()
