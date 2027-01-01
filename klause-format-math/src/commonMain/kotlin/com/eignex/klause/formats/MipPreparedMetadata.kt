package com.eignex.klause.formats

/** Format-specific preparation metadata produced when preparing an LP or MPS deferred source. */
class MipPreparedMetadata internal constructor(
    /** Source row names in capture order for feasibility row-scale reporting. */
    val rowNames: List<String>,
    /** Source column names mapped to tagged [com.eignex.klause.ir.Term] coordinates for exact factor lowering. */
    val exactColumns: Map<String, Int>? = null,
    /** Original column names in file order for exact real-function lowering. */
    val functionColumnNames: List<String>? = null,
    /** Number of source constraint coefficients dropped by the small-coefficient threshold. */
    val droppedCoefficients: Long = 0L,
    /** Whether the prepared route is an exact analytic function graph. */
    val analytic: Boolean = false,
)
