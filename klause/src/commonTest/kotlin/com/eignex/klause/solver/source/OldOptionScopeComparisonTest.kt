package com.eignex.klause.solver.source

import kotlin.test.Test
import kotlin.test.assertEquals

class OldOptionScopeComparisonTest {
    @Test
    fun `declared scopes should equal the former key sets`() {
        val current = ExecutionOptionScope.entries.associate { it.name to it.keys }
        val former = OldOptionScope.entries.associate { it.name to it.keys }

        for ((name, keys) in former) println("scope $name: ${keys.size} keys, equal=${current[name] == keys}")

        assertEquals(17, former.size)
        assertEquals(former - "SHARED", current.mapValues { it.value.toSet() })
        assertEquals(131, former.values.sumOf { it.size })
    }

    @Test
    fun `entries should keep the ids and order of the former list`() {
        val former = with(ExecutionOption) {
            listOf(
                dryRunPresolve, affinePivotOrder,
                presolveAbortFraction, presolveMaxRounds,
                presolveProbePerVar, presolveProbeTotal,
                nodeLimit, openWorkLimit, sourceLpWorkLimit, sourceLpAllocationLimit, sourceLpOperations, sourceCuts,
                nraWorkLimit, nraDenseCoefficients, nraMatrixCells, niaCandidates, niaMoves,
                maxFlips, maxInstructions, alnsIterations, sharedRestart, openBranching,
                openLinearIncremental,
                maxDecisions, luby, adaptiveRestart, emaRestart,
                phaseSaving, targetPhasing, solutionPhasing, rephaseInterval, maxLearned,
                learnedMemoryWork, learnedMemoryScratchBytes,
                lbdGlue, tieredDb, midLbd, vivification, vivifyBatch,
                subsumption, subsumeBatch, inprocessingCadence, rootSimplification, rootSimplifyBatch,
                rootProbeBatch, rootProbeImplications, rootProbeBinaryGate, rootProbeGeneralGate, rootProbeWork,
                inprocessingWork, inprocessingRootWork, inprocessingProbeWork, inprocessingProbeInterval,
                inprocessingSubsumeWork, inprocessingVivifyWork, inprocessingInterval, inprocessingGrowth,
                inprocessingCooldown, inprocessingWarmupWork, lpAutoOffReprobe,
                lpComponentSplit, lpComponentReuse,
                lpAdaptiveWork,
                lpBranching, lpDirectionalAdvice,
                lpRootCuts, pbLearning, integerRowLearning, integerRowAdmission,
                integerRowReuse, arithmeticLearningWork, arithmeticLearningAllocationBytes,
                costAwarePropagation,
                objectiveGuidedValues, variableSelector, valueSelector, seed, dryRunSolver,
                noise, cb, initialTemp, coolingRate,
                minTemp, smoothProb, smoothFactor, tabuTenure, sources,
                scoring, acceptance, restart, strategy, localSearchArm, objectiveGuidance,
                lambda, arms, localSearchArms, backtrackArms, clauseShareLbd,
                clauseShareLen, sliceWork, sliceMaxWork, sliceGrowth, portfolioWork, reproducible, coreEarly,
                rootMaintenance,
                coreRefinement, companionActiveMillis,
                portfolioProgress,
                phaseRetention, portfolioProofShare,
                booleanProofTasks,
                reseedStaleThreshold,
                lsResiduals, lsPhaseTimes, backtrackArmsByLabel,
            )
        }.map { it.id }

        println("entries: ${former.size} options")
        assertEquals(116, former.size)
        assertEquals(former, ExecutionOption.entries.map { it.id })
    }
}

private enum class OldOptionScope(select: ExecutionOption.Companion.() -> Set<ExecutionOption<*>>) {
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
            rephaseInterval, maxLearned, lbdGlue, tieredDb, learnedMemoryWork,
            learnedMemoryScratchBytes, midLbd, vivification, vivifyBatch, subsumption, subsumeBatch,
            inprocessingCadence, rootSimplification, rootSimplifyBatch, rootProbeBatch, rootProbeWork,
            rootProbeImplications, rootProbeBinaryGate, rootProbeGeneralGate, inprocessingWork,
            inprocessingRootWork, inprocessingProbeWork,
            inprocessingSubsumeWork, inprocessingVivifyWork, inprocessingInterval, inprocessingGrowth,
            inprocessingCooldown, inprocessingWarmupWork, inprocessingProbeInterval, lpAutoOffReprobe,
            lpComponentSplit, lpComponentReuse, lpAdaptiveWork, lpBranching, lpDirectionalAdvice, lpRootCuts,
            pbLearning, integerRowLearning, integerRowAdmission, integerRowReuse, arithmeticLearningWork,
            arithmeticLearningAllocationBytes, costAwarePropagation, objectiveGuidedValues, variableSelector,
            valueSelector,
        )
    }),
    BACKTRACK_SELECTORS({ setOf(variableSelector, valueSelector) }),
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
            sliceMaxWork, sliceGrowth, portfolioWork, reproducible, rootMaintenance,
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
