package com.eignex.klause.solver.plan

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SourceSemanticsOwner

internal val PreparedSourcePlan.sourceSemantics: EffectiveSourceSemantics?
    get() = (originalSource as? SourceSemanticsOwner)?.semantics
