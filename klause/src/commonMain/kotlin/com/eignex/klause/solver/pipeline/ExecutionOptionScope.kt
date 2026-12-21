package com.eignex.klause.solver.pipeline

// Scopes can overlap. Their order determines public key lists and diagnostics independently of CLI discovery.
internal enum class ExecutionOptionScope(select: ExecutionOption.Companion.() -> Set<ExecutionOption<*>>) {
    SHARED({ setOf(seed, reproducible, nodeLimit) }),
    PRESOLVE({
        setOf(
            affinePivotOrder, presolveAbortFraction, presolveMaxRounds, presolveProbePerVar, presolveProbeTotal,
        )
    }),
    SOURCE_BOUNDARY({ setOf(dryRunPresolve, nodeLimit, openLinearIncremental) }),
    SOURCE_LP({ setOf(sourceLpWorkLimit, sourceLpAllocationLimit, sourceLpOperations) }),
    SOURCE_CUTS({ setOf(sourceCuts) }),

    // maxDecisions also reaches finite backtracking, so only these limits stop at the companion boundary.
    COMPANION_STRATEGY({ setOf(maxFlips, maxInstructions) }),
    OPEN_STRATEGY({ setOf(maxDecisions, maxFlips, maxInstructions, alnsIterations, portfolioProgress) }),
    OPEN_LINEAR({ setOf(openWorkLimit, sharedRestart, maxLearned, lbdGlue, openBranching, openLinearIncremental) }),

    // Polynomial, nonlinear integer and function routes share these limits with family-specific defaults.
    POLYNOMIAL({ setOf(nraWorkLimit, nraDenseCoefficients, nraMatrixCells) }),
    NONLINEAR_INTEGER({ setOf(niaCandidates, niaMoves) }),
    BACKTRACK({
        setOf(
            maxDecisions, luby, adaptiveRestart, emaRestart, phaseSaving, targetPhasing, solutionPhasing,
            rephaseInterval, maxLearned, lbdGlue, tieredDb, learnedMemoryBytes, learnedMemoryWork,
            learnedMemoryScratchBytes, midLbd, vivification, vivifyBatch, subsumption, subsumeBatch,
            inprocessingCadence, rootSimplification, rootSimplifyBatch, rootProbeBatch, rootProbeWork,
            rootProbeImplications, rootProbeBinaryGate, rootProbeGeneralGate, privateRebuildWork,
            privateRebuildBytes, inprocessingWork, inprocessingRootWork, inprocessingProbeWork,
            inprocessingSubsumeWork, inprocessingVivifyWork, inprocessingInterval, inprocessingGrowth,
            inprocessingCooldown, inprocessingWarmupWork, inprocessingProbeInterval, lpAutoOffReprobe,
            lpComponentSplit, lpComponentReuse, lpAdaptiveWork, lpBranching, lpDirectionalAdvice, lpRootCuts,
            pbLearning, integerRowLearning, integerRowAdmission, integerRowReuse, arithmeticLearningWork,
            arithmeticLearningAllocationBytes, costAwarePropagation, objectiveGuidedValues, variableSelector,
            valueSelector,
        )
    }),
    BACKTRACK_SELECTORS({ setOf(variableSelector, valueSelector) }),
    REBUILD_BUDGET({ setOf(privateRebuildWork, privateRebuildBytes, learnedMemoryScratchBytes) }),
    BACKTRACK_POOL({ setOf(backtrackArmsByLabel) }),
    LOCAL_SEARCH({
        setOf(
            dryRunSolver, noise, cb, initialTemp, coolingRate, minTemp, smoothProb, smoothFactor, tabuTenure,
            sources, scoring, acceptance, restart, strategy, localSearchArm, objectiveGuidance,
        )
    }),
    PORTFOLIO({
        setOf(
            arms, localSearchArms, backtrackArms, seed, lambda, clauseShareLbd, clauseShareLen, sliceWork,
            sliceMaxWork, sliceGrowth, portfolioWork, reproducible, rootMaintenance, sharingMemoryBytes,
            portfolioProgress, coreEarly, companionActiveMillis, coreRefinement, phaseRetention,
            reseedStaleThreshold, lsResiduals, lsPhaseTimes,
        )
    }),
    ARM_COUNTS({ setOf(arms, localSearchArms, backtrackArms) }),
    PORTFOLIO_PROOF({ setOf(portfolioProofShare, booleanProofTasks) }),
    ;

    private val options = ExecutionOption.select()
    val keys: Set<String> = options.mapTo(linkedSetOf()) { it.id }

    operator fun contains(option: ExecutionOption<*>): Boolean = option in options
}
