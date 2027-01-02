package com.eignex.klause.bnb

import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext

internal fun numericalDriver(model: ExactLpModel) =
    BnbNodeLpDriver(LpScopedSolver(LpExactState(model), context = LpSolveContext.finite(true)))

internal val firstFractional =
    BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false).withLpTolerances()
