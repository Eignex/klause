package com.eignex.klause.util.numeric

import com.eignex.klause.InternalKlauseApi

// The equilibration passes the LP engine runs by default before stopping the scaling loop.
@InternalKlauseApi
const val DEFAULT_EQUILIBRATION_PASSES: Int = 4

// Every nonzero magnitude inside [0.2, 5] leaves a matrix unscaled.
@InternalKlauseApi
const val NO_SCALING_MIN_MAGNITUDE: Double = 0.2

@InternalKlauseApi
const val NO_SCALING_MAX_MAGNITUDE: Double = 5.0
