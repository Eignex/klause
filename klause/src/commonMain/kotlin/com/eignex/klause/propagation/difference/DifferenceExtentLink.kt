package com.eignex.klause.propagation.difference

// An exact dimension = finish - origin + offset link from unconditional source rows.
internal data class DifferenceExtentLink(
    val origin: Int,
    val finish: Int,
    val dimension: Int,
    val offset: Long,
    val definingFactor: Int,
    val offsetFactor: Int,
)
