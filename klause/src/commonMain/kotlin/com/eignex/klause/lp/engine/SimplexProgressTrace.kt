package com.eignex.klause.lp.engine

internal enum class SimplexProfilePhase(val fineClock: Boolean = false) {
    SOLVE,
    PRICING,
    FTRAN,
    BTRAN,
    UPDATE,
    REFACTOR,
    FEASIBILITY_REPAIR,
    FEASIBILITY_SCAN,
    OUTPUT,
    START_REPAIR_SEATS(true),
    START_DUAL_FEASIBILITY(true),
    START_BOUND_FLAGS(true),
    START_RESTORE(true),
    ITERATION_GUARD(true),
    BASIC_VALUES(true),
    SAFE_POINT(true),
    OBJECTIVE_DUALS(true),
    ZERO_OBJECTIVE_CHECK(true),
    ZERO_DUAL_CLEAR(true),
    OBJECTIVE_RHS_FILL(true),
    EMPTY_BASIC_RHS_PREP(true),
    TRANSPOSE_RHS_VALIDATE(true),
    TRANSPOSE_RHS_SCATTER(true),
    TRANSPOSE_QUALITY(true),
    TRANSPOSE_VALUES_GATHER(true),
    PIVOTAL_ROW(true),
    ENTERING_SPIKE(true),
    DEVEX(true),
    PIVOT_SEATS(true),
    FOLD_PIVOT(true),
    BASIS_ACCOUNTING(true),
}

internal enum class SimplexPhase { DUAL, BOXED_DUAL, PRIMAL_FEASIBILITY, PRIMAL_OBJECTIVE }

internal enum class SimplexBasisOperation { DENSE_FTRAN, DENSE_BTRAN, ENTERING_FTRAN, PIVOTAL_BTRAN }

internal data class SimplexDualStart(
    val column: Int,
    val status: VarStatus,
    val scaledReducedCost: Double,
    val hasLower: Boolean,
    val hasUpper: Boolean,
    val entries: Int,
    val singletonCoefficient: Double?,
    val singletonFixedLogical: Boolean?,
)

internal data class SimplexProgressSample(
    val phase: SimplexPhase,
    val pivots: Int,
    val work: Long,
    val scaledObjective: Double,
    val scaledInfeasibility: Double,
    val scaledMaxViolation: Double,
    val violatedBasics: Int,
)

internal class SimplexProgressTrace(val profile: Boolean = false) {
    val phaseNanos = mutableMapOf<SimplexProfilePhase, Long>()
    val phaseCalls = mutableMapOf<SimplexProfilePhase, Long>()
    var checkpointNanos = 0L
    var sourcePrimalResidual: Double? = null
    var sourceBoundViolation: Double? = null
    var sourceBasicDualResidual: Double? = null

    fun recordPhase(phase: SimplexProfilePhase, nanos: Long) {
        phaseNanos[phase] = phaseNanos.getOrElse(phase) { 0L } + nanos
        phaseCalls[phase] = phaseCalls.getOrElse(phase) { 0L } + 1L
    }

    val samples = mutableListOf<SimplexProgressSample>()
    val iterations = mutableMapOf<SimplexPhase, Int>()
    val degenerateSteps = mutableMapOf<SimplexPhase, Int>()
    val boundFlips = mutableMapOf<SimplexPhase, Int>()
    val basisSolves = mutableMapOf<SimplexBasisOperation, Int>()
    val basisWork = mutableMapOf<SimplexBasisOperation, Long>()
    var pricedColumns = 0L
    var lastEnteringGain = 0.0
    var lastStep = 0.0
    var passedPhaseOneBreakpoints = 0L
    var primalValueUpdates = 0
    var dualStart: SimplexDualStart? = null

    fun basisSolve(operation: SimplexBasisOperation, work: Long) {
        basisSolves[operation] = basisSolves.getOrElse(operation) { 0 } + 1
        basisWork[operation] = basisWork.getOrElse(operation) { 0L } + work
    }

    fun iteration(phase: SimplexPhase): Boolean {
        val count = iterations.getOrElse(phase) { 0 }
        iterations[phase] = count + 1
        return count % 16 == 0 && samples.size < 256
    }

    fun step(phase: SimplexPhase, length: Double, tolerance: Double, flip: Boolean = false) {
        lastStep = length
        if (length <= tolerance) degenerateSteps[phase] = degenerateSteps.getOrElse(phase) { 0 } + 1
        if (flip) boundFlips[phase] = boundFlips.getOrElse(phase) { 0 } + 1
    }
}
