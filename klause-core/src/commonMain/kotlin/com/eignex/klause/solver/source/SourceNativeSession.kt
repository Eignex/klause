package com.eignex.klause.solver.source

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.TheoryParams

// A standalone native session that decides an unlowered source directly when eager lowering would
// outgrow its clause budget.
@InternalKlauseApi
interface SourceNativeSession : SourceSemanticsOwner {
    val embeddedObjectiveSense: ObjectiveSense? get() = null

    fun solve(params: TheoryParams, optimize: Boolean, maximize: Boolean): OpenTheoryExecution
}
