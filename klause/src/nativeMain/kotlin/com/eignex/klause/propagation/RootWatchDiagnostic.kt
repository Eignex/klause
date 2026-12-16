package com.eignex.klause.propagation

internal actual fun startRootWatchDiagnostic(shared: Boolean, factors: Int, literals: Int): Boolean = false

internal actual fun rootWatchDiagnostic(stage: String, histogram: Boolean) = Unit
