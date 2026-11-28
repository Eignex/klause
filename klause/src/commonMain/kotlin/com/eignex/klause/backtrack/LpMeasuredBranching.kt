package com.eignex.klause.backtrack

/** Controls current-node measured LP variable comparisons when passive directional gains are disabled. */
enum class LpMeasuredBranching {
    /** Use ordinary variable scoring. */
    OFF,

    /** Pay for the probe and keep the ordinary variable. */
    WITHHELD,

    /** Use the measured preference when the probe supports it. */
    APPLIED,
}
