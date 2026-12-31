package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

// Construction also checks programmatic copies that bypass the tuning override parser.
@InternalKlauseApi
object TuningBounds {
    fun positive(value: Int, name: String) = require(value > 0) { "$name must be positive" }
    fun positive(value: Long, name: String) = require(value > 0L) { "$name must be positive" }
    fun positive(value: Double, name: String) =
        require(value.isFinite() && value > 0.0) { "$name must be positive" }

    fun nonNegative(value: Int, name: String) = require(value >= 0) { "$name must be non-negative" }
    fun nonNegative(value: Long, name: String) = require(value >= 0L) { "$name must be non-negative" }
    fun nonNegative(value: Double, name: String) =
        require(value.isFinite() && value >= 0.0) { "$name must be non-negative" }

    fun fraction(value: Double, name: String) =
        require(value in 0.0..1.0) { "$name must be in [0, 1]" }

    fun positiveFraction(value: Double, name: String) =
        require(value > 0.0 && value <= 1.0) { "$name must be in (0, 1]" }

    fun growthFactor(value: Double, name: String) =
        require(value.isFinite() && value > 1.0) { "$name must be greater than 1" }
}
