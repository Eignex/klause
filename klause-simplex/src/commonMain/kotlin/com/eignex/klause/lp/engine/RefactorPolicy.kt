package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.BasisSolveQuality
import com.eignex.util.numbers.saturatedAdd

@InternalKlauseApi
enum class EngineRefactorTrigger {
    BACKEND_SINGULAR,
    BACKEND_REQUESTED,
    HARD_UPDATE_CAP,
    RESIDUAL,
    FILL_GROWTH,
    SOLVE_WORK_GROWTH,
    SYNTHETIC_WORK,
}

internal data class RefactorPolicyConfig(
    val hardUpdateCap: Int = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit,
    val residualSampleInterval: Int = REFACTOR_RESIDUAL_SAMPLE_INTERVAL,
    val relativeResidualTolerance: Double = LpEngineTuning.DEFAULT.refactorRelativeResidualTolerance,
    val maxRelativeResidualTolerance: Double = LpEngineTuning.DEFAULT.refactorMaxRelativeResidualTolerance,
    val maxResidualBackoffLevel: Int = REFACTOR_MAX_RESIDUAL_BACKOFF_LEVEL,
    val residualBackoffFactor: Double = REFACTOR_RESIDUAL_BACKOFF_FACTOR,
    val fillGrowthFactor: Double = 5.0,
    val solveWorkGrowthFactor: Double = 2.0,
    val minimumUpdatesForAdaptiveTrigger: Int = 8,
    val syntheticWorkEnabled: Boolean = false,
) {
    init {
        require(hardUpdateCap > 0 && residualSampleInterval > 0 && minimumUpdatesForAdaptiveTrigger >= 0)
        require(relativeResidualTolerance.isFinite() && relativeResidualTolerance >= 0.0)
        require(maxRelativeResidualTolerance.isFinite() && maxRelativeResidualTolerance >= 0.0)
        require(maxResidualBackoffLevel >= 0)
        require(residualBackoffFactor.isFinite() && residualBackoffFactor >= 1.0)
        require(fillGrowthFactor.isFinite() && fillGrowthFactor >= 1.0)
        require(solveWorkGrowthFactor.isFinite() && solveWorkGrowthFactor >= 1.0)
    }
}

@InternalKlauseApi
data class ResidualBackoffState(
    val level: Int,
    val freshResidualFloor: Double,
    val lastFactorizationFromResidual: Boolean = false,
) {
    init {
        require(level >= 0)
        require(freshResidualFloor.isFinite() && freshResidualFloor >= 0.0)
    }
}

@InternalKlauseApi
data class RefactorPolicyMetrics(
    val successfulBasisSolves: Long = 0,
    val acceptedUpdates: Long = 0,
    val qualitySamples: Long = 0,
    val residualTriggers: Long = 0,
    val boundUpdateFtranWork: Long = 0,
    val knownWork: Long = 0,
    val unknownWorkEvents: Long = 0,
    val saturatedWorkEvents: Long = 0,
    val cooldownDeclines: Long = 0,
    val accumulatedSolveWork: Long = 0,
    val freshBuildWork: Long? = null,
    val freshFactorNnz: Int? = null,
    val pivotSpread: Double? = null,
    val triggers: Map<EngineRefactorTrigger, Long> = emptyMap(),
)

internal class RefactorPolicy(private val config: RefactorPolicyConfig = RefactorPolicyConfig()) {
    private var successfulBasisSolves = 0L
    private var basisSolvesSinceFactorization = 0L
    private var acceptedUpdates = 0L
    private var updatesSinceFactorization = 0
    private var carriedUpdates = 0
    private var wideSolve = false
    private var tallSolveRows = 0
    private var solveStartUpdates = 0L
    private var qualitySamples = 0L
    private var residualTriggers = 0L
    private var boundUpdateFtranWork = 0L
    private var knownWork = 0L
    private var unknownWorkEvents = 0L
    private var saturatedWorkEvents = 0L
    private var cooldownDeclines = 0L
    private var accumulatedSolveWork = 0L
    private var latestSolveWork = 0L
    private var freshBuildWork: Long? = null
    private var freshFactorNnz: Int? = null
    private var pivotSpread: Double? = null
    private var adaptiveWorkUsable = true
    private var generation = 0L
    private var consumedGeneration = -1L
    private var residualBackoffLevel = 0
    private var freshResidualFloor = 0.0
    private var pendingTrigger: EngineRefactorTrigger? = null
    private var lastFactorizationFromResidual = false
    private var freshFtranProbeArmed = false
    private var freshBtranProbeArmed = false
    private var samplesSinceFactorization = 0
    private var maxSampledResidualSinceFactorization = 0.0
    private val triggers = mutableMapOf<EngineRefactorTrigger, Long>()

    val effectiveResidualSampleInterval: Int
        get() {
            val shift = minOf(residualBackoffLevel, MAX_SHIFT_BITS)
            return minOf(config.residualSampleInterval.toLong() shl shift, Int.MAX_VALUE.toLong()).toInt()
        }

    val effectiveResidualTolerance: Double
        get() = minOf(
            residualToleranceCeiling(),
            maxOf(levelResidualTolerance(residualBackoffLevel), freshResidualFloor),
        )

    fun exportResidualBackoff(): ResidualBackoffState? =
        if (residualBackoffLevel > 0 || freshResidualFloor > 0.0 || lastFactorizationFromResidual) {
            ResidualBackoffState(residualBackoffLevel, freshResidualFloor, lastFactorizationFromResidual)
        } else {
            null
        }

    fun importResidualBackoff(state: ResidualBackoffState?) {
        if (state == null || config.maxResidualBackoffLevel == 0) return
        val importedLevel = minOf(state.level, config.maxResidualBackoffLevel)
        if (importedLevel > residualBackoffLevel) residualBackoffLevel = importedLevel
        val importedFloor = minOf(residualToleranceCeiling(), state.freshResidualFloor)
        if (importedFloor > freshResidualFloor) freshResidualFloor = importedFloor
        if (state.lastFactorizationFromResidual) lastFactorizationFromResidual = true
    }

    val metrics: RefactorPolicyMetrics
        get() = RefactorPolicyMetrics(
            successfulBasisSolves,
            acceptedUpdates,
            qualitySamples,
            residualTriggers,
            boundUpdateFtranWork,
            knownWork,
            unknownWorkEvents,
            saturatedWorkEvents,
            cooldownDeclines,
            accumulatedSolveWork,
            freshBuildWork,
            freshFactorNnz,
            pivotSpread,
            triggers.toMap(),
        )

    fun recordFactorization(factorNnz: Int, buildWork: Long?, pivotSpread: Double, basisChanged: Boolean = false) {
        require(factorNnz >= 0 && (buildWork == null || buildWork >= 0L))
        val previousTrigger = pendingTrigger
        pendingTrigger = null
        when (previousTrigger) {
            EngineRefactorTrigger.RESIDUAL -> {
                if (basisChanged) {
                    resetResidualBackoff()
                    lastFactorizationFromResidual = false
                    clearFreshProbes()
                } else {
                    lastFactorizationFromResidual = true
                    armFreshProbes()
                }
            }

            EngineRefactorTrigger.BACKEND_SINGULAR -> {
                resetResidualBackoff()
                lastFactorizationFromResidual = false
                clearFreshProbes()
            }

            EngineRefactorTrigger.HARD_UPDATE_CAP,
            EngineRefactorTrigger.FILL_GROWTH,
            EngineRefactorTrigger.SOLVE_WORK_GROWTH,
            EngineRefactorTrigger.SYNTHETIC_WORK,
            -> {
                if (basisChanged) resetResidualBackoff() else decayResidualBackoff()
                lastFactorizationFromResidual = false
                clearFreshProbes()
            }

            else -> {
                if (basisChanged) {
                    resetResidualBackoff()
                    lastFactorizationFromResidual = false
                    clearFreshProbes()
                } else if (residualBackoffLevel > 0 || freshResidualFloor > 0.0 || lastFactorizationFromResidual) {
                    armFreshProbes()
                } else {
                    clearFreshProbes()
                }
            }
        }
        freshFactorNnz = factorNnz
        freshBuildWork = buildWork?.takeUnless { it == Long.MAX_VALUE }
        adaptiveWorkUsable = buildWork != Long.MAX_VALUE
        this.pivotSpread = pivotSpread.takeIf { it.isFinite() && it >= 0.0 }
        updatesSinceFactorization = 0
        carriedUpdates = 0
        basisSolvesSinceFactorization = 0L
        samplesSinceFactorization = 0
        maxSampledResidualSinceFactorization = 0.0
        accumulatedSolveWork = 0L
        latestSolveWork = 0L
        if (basisChanged) {
            generation = saturatedAdd(generation, 1L)
            consumedGeneration = -1L
        }
    }

    fun startSolve(rows: Int, columns: Int) {
        wideSolve = rows > 0 && columns - rows >= MIN_NONBASIC_COLUMNS_FOR_SHORT_REFACTOR
        tallSolveRows = if (columns > 0 && rows / TALL_REFACTOR_ROWS_PER_COLUMN >= columns) rows else 0
        solveStartUpdates = acceptedUpdates
        carriedUpdates = updatesSinceFactorization
    }

    fun recordBasisSolve(work: Long?, boundUpdateFtran: Boolean = false) {
        successfulBasisSolves = saturatedAdd(successfulBasisSolves, 1L)
        basisSolvesSinceFactorization = saturatedAdd(basisSolvesSinceFactorization, 1L)
        latestSolveWork = recordWork(work)
        accumulatedSolveWork = saturatedAdd(accumulatedSolveWork, latestSolveWork)
        if (boundUpdateFtran) boundUpdateFtranWork = saturatedAdd(boundUpdateFtranWork, latestSolveWork)
    }

    fun recordAcceptedUpdate(work: Long?) {
        acceptedUpdates = saturatedAdd(acceptedUpdates, 1L)
        if (updatesSinceFactorization < Int.MAX_VALUE) updatesSinceFactorization++
        if (updatesSinceFactorization > earlyResidualTriggerWindow()) {
            lastFactorizationFromResidual = false
        }
        accumulatedSolveWork = saturatedAdd(accumulatedSolveWork, recordWork(work))
        generation = saturatedAdd(generation, 1L)
        consumedGeneration = -1L
        clearFreshProbes()
        pendingTrigger = null
    }

    fun shouldSample(
        cancelled: Boolean,
        updateCount: Int = updatesSinceFactorization,
        transpose: Boolean = false,
    ): Boolean = when {
        cancelled || basisSolvesSinceFactorization <= 0L -> false
        updateCount == 0 -> if (transpose) freshBtranProbeArmed else freshFtranProbeArmed
        else -> basisSolvesSinceFactorization % effectiveResidualSampleInterval == 0L
    }

    fun isResidualAcceptable(quality: BasisSolveQuality): Boolean =
        quality.relativeResidual.isFinite() && quality.relativeResidual <= effectiveResidualTolerance

    fun recordFreshResidual(quality: BasisSolveQuality, transpose: Boolean = false) {
        if (transpose) freshBtranProbeArmed = false else freshFtranProbeArmed = false
        recordQualitySample(quality)
        val rel = quality.relativeResidual
        val ceiling = residualToleranceCeiling()
        if (rel.isFinite() && rel <= ceiling && rel > effectiveResidualTolerance) {
            advanceResidualBackoff(rel)
        }
    }

    fun checkPivotalRowResidual(quality: BasisSolveQuality, updateCount: Int = updatesSinceFactorization): Boolean {
        recordQualitySample(quality)
        if (isResidualAcceptable(quality)) return true
        maybeBackoffConsecutiveResidual(quality.relativeResidual, updateCount)
        pendingTrigger = EngineRefactorTrigger.RESIDUAL
        return false
    }

    fun chooseAtSafePoint(
        updateCount: Int,
        factorNnz: Int,
        backendRequested: Boolean = false,
        backendSingular: Boolean = false,
        quality: BasisSolveQuality? = null,
    ): EngineRefactorTrigger? {
        require(updateCount >= 0 && factorNnz >= 0)
        if (quality != null) recordQualitySample(quality)
        val residualBad = quality != null && !isResidualAcceptable(quality)
        val trigger = when {
            backendSingular -> EngineRefactorTrigger.BACKEND_SINGULAR

            updateCount >= config.hardUpdateCap ||
                (wideSolve && updatesSinceFactorization - carriedUpdates >= SINGLE_SOLVE_REFACTOR_UPDATES) ->
                EngineRefactorTrigger.HARD_UPDATE_CAP

            backendRequested -> EngineRefactorTrigger.BACKEND_REQUESTED

            updateCount > 0 && residualBad -> EngineRefactorTrigger.RESIDUAL

            updatesSinceFactorization >= config.minimumUpdatesForAdaptiveTrigger && fillExceeded(factorNnz) ->
                EngineRefactorTrigger.FILL_GROWTH

            updatesSinceFactorization >= config.minimumUpdatesForAdaptiveTrigger && solveWorkExceeded() ->
                EngineRefactorTrigger.SOLVE_WORK_GROWTH

            updatesSinceFactorization >= config.minimumUpdatesForAdaptiveTrigger && syntheticWorkExceeded() ->
                EngineRefactorTrigger.SYNTHETIC_WORK

            else -> return null
        }
        val cooldownApplies = trigger !in setOf(
            EngineRefactorTrigger.BACKEND_SINGULAR,
            EngineRefactorTrigger.BACKEND_REQUESTED,
            EngineRefactorTrigger.HARD_UPDATE_CAP,
        )
        if (cooldownApplies && consumedGeneration == generation) {
            cooldownDeclines = saturatedAdd(cooldownDeclines, 1L)
            return null
        }
        if (cooldownApplies) consumedGeneration = generation
        triggers[trigger] = saturatedAdd(triggers[trigger] ?: 0L, 1L)
        if (trigger == EngineRefactorTrigger.RESIDUAL) {
            residualTriggers = saturatedAdd(residualTriggers, 1L)
            if (quality != null) maybeBackoffConsecutiveResidual(quality.relativeResidual, updateCount)
        }
        pendingTrigger = trigger
        return trigger
    }

    private fun recordQualitySample(quality: BasisSolveQuality) {
        qualitySamples = saturatedAdd(qualitySamples, 1L)
        val rel = quality.relativeResidual
        if (rel.isFinite()) {
            if (samplesSinceFactorization < Int.MAX_VALUE) samplesSinceFactorization++
            if (rel > maxSampledResidualSinceFactorization) maxSampledResidualSinceFactorization = rel
        }
    }

    private fun earlyResidualTriggerWindow(): Int =
        maxOf(config.minimumUpdatesForAdaptiveTrigger, effectiveResidualSampleInterval / 2)

    private fun maybeBackoffConsecutiveResidual(rel: Double, updateCount: Int) {
        val ceiling = residualToleranceCeiling()
        if (lastFactorizationFromResidual && updateCount <= earlyResidualTriggerWindow() &&
            rel.isFinite() && rel <= ceiling
        ) {
            advanceResidualBackoff(rel)
        }
    }

    private fun resetResidualBackoff() {
        residualBackoffLevel = 0
        freshResidualFloor = 0.0
    }

    private fun armFreshProbes() {
        freshFtranProbeArmed = true
        freshBtranProbeArmed = true
    }

    private fun clearFreshProbes() {
        freshFtranProbeArmed = false
        freshBtranProbeArmed = false
    }

    private fun advanceResidualBackoff(observedRelativeResidual: Double) {
        if (config.maxResidualBackoffLevel == 0) return
        if (residualBackoffLevel < config.maxResidualBackoffLevel) residualBackoffLevel++
        val ceiling = residualToleranceCeiling()
        val proposedFloor = observedRelativeResidual * config.residualBackoffFactor
        if (proposedFloor.isFinite()) {
            freshResidualFloor = minOf(ceiling, maxOf(freshResidualFloor, proposedFloor))
        }
    }

    private fun decayResidualBackoff() {
        val canDecay = (residualBackoffLevel > 0 || freshResidualFloor > 0.0) &&
            samplesSinceFactorization > 0 && maxSampledResidualSinceFactorization.isFinite()
        if (!canDecay) return
        val nextLevel = maxOf(0, residualBackoffLevel - 1)
        val nextBaseTolerance = levelResidualTolerance(nextLevel)
        if (maxSampledResidualSinceFactorization <= nextBaseTolerance) {
            residualBackoffLevel = nextLevel
            freshResidualFloor = if (nextLevel == 0) 0.0 else minOf(freshResidualFloor, nextBaseTolerance)
        }
    }

    private fun residualToleranceCeiling(): Double =
        maxOf(config.relativeResidualTolerance, config.maxRelativeResidualTolerance)

    private fun levelResidualTolerance(level: Int): Double {
        var tol = config.relativeResidualTolerance
        repeat(level) { tol *= config.residualBackoffFactor }
        val ceiling = residualToleranceCeiling()
        return if (tol.isFinite()) minOf(ceiling, tol) else ceiling
    }

    private fun fillExceeded(factorNnz: Int): Boolean {
        val fresh = freshFactorNnz ?: return false
        if (fresh == 0) return factorNnz > 0
        return factorNnz.toDouble() > fresh.toDouble() * config.fillGrowthFactor
    }

    private fun solveWorkExceeded(): Boolean {
        if (!adaptiveWorkUsable) return false
        val fresh = freshBuildWork ?: return false
        return latestSolveWork.toDouble() > fresh.toDouble() * config.solveWorkGrowthFactor
    }

    private fun syntheticWorkExceeded(): Boolean {
        if (!adaptiveWorkUsable) return false
        val sustained = tallSolveRows > 0 && acceptedUpdates - solveStartUpdates >= tallSolveRows &&
            updatesSinceFactorization - carriedUpdates >= TALL_SOLVE_REFACTOR_UPDATES
        if (!config.syntheticWorkEnabled && !sustained) return false
        val fresh = freshBuildWork ?: return false
        return accumulatedSolveWork >= fresh
    }

    private fun recordWork(work: Long?): Long {
        if (work == null) {
            unknownWorkEvents = saturatedAdd(unknownWorkEvents, 1L)
            adaptiveWorkUsable = false
            return 0L
        }
        if (work == Long.MAX_VALUE) {
            saturatedWorkEvents = saturatedAdd(saturatedWorkEvents, 1L)
            adaptiveWorkUsable = false
            knownWork = Long.MAX_VALUE
            return 0L
        }
        if (knownWork > Long.MAX_VALUE - work) {
            saturatedWorkEvents = saturatedAdd(saturatedWorkEvents, 1L)
            adaptiveWorkUsable = false
            knownWork = Long.MAX_VALUE
            return 0L
        }
        knownWork += work
        return work
    }

    private companion object {
        const val MAX_SHIFT_BITS = 30
    }
}
