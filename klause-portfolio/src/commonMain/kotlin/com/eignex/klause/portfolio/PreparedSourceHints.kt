package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.solver.objective.IncrementalObjective

@InternalKlauseApi
class PreparedSourceHints(val sweep: DefinitionalSweep?, val objective: IncrementalObjective?)
