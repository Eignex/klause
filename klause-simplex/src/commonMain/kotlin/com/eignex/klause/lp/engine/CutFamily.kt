package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
enum class CutFamily {
    UNSPECIFIED,
    ALL_DIFFERENT,
    ASSIGNMENT_OBJECTIVE,
    CIRCUIT,
    CLIQUE,
    FLOW_COVER,
    GCC,
    IMPLIED_BOUND,
    KNAPSACK_COVER,
    AGGREGATION_MIR,
    GOMORY,
    MIR,
    SOURCE_ROUNDING,
    SOURCE_MIXED_ROUNDING,
    SCHEDULING_COMPLETION,
    SOURCE_ZERO_HALF,
    BQP,
    RLT,
}
