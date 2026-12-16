package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.VarRemap

internal expect fun noteHintRemapLifetime(factors: Int, retained: VarRemap, planned: VarRemap, composed: VarRemap)

internal expect fun collectHintRemapLifetime()
