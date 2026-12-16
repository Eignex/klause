package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.VarRemap

internal actual fun noteHintRemapLifetime(factors: Int, retained: VarRemap, planned: VarRemap, composed: VarRemap) = Unit

internal actual fun collectHintRemapLifetime() = Unit
