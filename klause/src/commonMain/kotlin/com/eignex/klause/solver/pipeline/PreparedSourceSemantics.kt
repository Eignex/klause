package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SourceSemanticsOwner

internal val PreparedSourcePlan.sourceSemantics: EffectiveSourceSemantics?
    get() = (originalSource as? SourceSemanticsOwner)?.semantics
