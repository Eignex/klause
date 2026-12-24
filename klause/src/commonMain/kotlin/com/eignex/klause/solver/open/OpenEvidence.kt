package com.eignex.klause.solver.open

import com.eignex.klause.solver.validation.CheckedLogisticSourceRay
import com.eignex.util.numbers.BigFraction

// What an open optimization established beside its optimum. Bounds are minimized working values.
internal data class OpenEvidence(
    // The latest accepted source point and its value in source direction.
    val publication: SourceIncumbentPublication? = null,
    // The optimum's own rational value is minimized even though it carries no linear result.
    val terminalValueMinimized: Boolean = false,
    // The sum of the bounds of every independent block.
    val componentBound: BigFraction? = null,
    val logisticRay: CheckedLogisticSourceRay? = null,
    val recessionDirection: List<BigFraction>? = null,
    // The bound that closed the gap of an incumbent whose value has no rational representation.
    val nonrationalGapBound: BigFraction? = null,
)
