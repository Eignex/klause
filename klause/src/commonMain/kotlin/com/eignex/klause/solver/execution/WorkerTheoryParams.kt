package com.eignex.klause.solver.execution

import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.util.includingStop

// The share of the solve's limits one portfolio slot may spend.
internal fun TheoryParams.within(slot: PortfolioWorkerSlot): TheoryParams = copy(
    openWorkLimit = slot.nativeAllowance(openWorkLimit),
    maxLeaves = slot.nativeAllowance(maxLeaves),
    maxDecisions = slot.nativeAllowance(maxDecisions),
    maxFlips = slot.heuristicAllowance(maxFlips),
    maxInstructions = maxInstructions?.let(slot::heuristicAllowance),
    nodeBudget = slot.nodeBudget,
)

// The parameters of a complete worker in [slot].
internal fun TheoryParams.forWorker(slot: PortfolioWorkerSlot): TheoryParams = within(slot).copy(
    randomSeed = slot.seed,
    sourceLpWorkLimit = slot.nativeAllowance(sourceLpWorkLimit),
    sourceLpAllocationLimit = slot.nativeAllowance(sourceLpAllocationLimit),
    cancellation = cancellation.includingStop(slot.cancellation),
)
