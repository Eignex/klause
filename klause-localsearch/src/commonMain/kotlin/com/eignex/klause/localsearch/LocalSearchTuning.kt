package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.TuningBounds

// Fixed non-heuristic local-search constants: yield/cancellation batching cadences, work calibration,
// initial buffer capacities, and diagnostic residual truncation caps.

// Elements one step of a resumable operation covers before it yields or polls for cancellation.
internal const val INITIALIZATION_BATCH: Int = 256
internal const val INITIAL_FACTOR_BATCH: Int = 256
internal const val LOCAL_SEARCH_OPERATION_BATCH: Int = 256
internal const val LOCAL_SEARCH_PROJECTION_BATCH: Int = 256
internal const val PARTITION_SEQUENCE_BATCH: Int = 256
internal const val BOOLEAN_REPAIR_CANCEL_BATCH: Int = 256

// Cancellation polls of the walks: polls cancellation at least every LS_CANCEL_CHECK_INTERVAL steps and resumes
// if not cancelled.
internal const val LS_CANCEL_CHECK_INTERVAL: Int = 1024

// The optimize loop shrinks its poll window toward this, so the deadline holds within about this margin.
internal const val LS_CANCEL_CHECK_TARGET_MS: Long = 50

// A power of two: it masks the countdown.
internal const val LS_CANCEL_CLOCK_STRIDE: Int = 16

// Loose enough that a normally tuned window never trips it.
internal const val LS_CANCEL_OVERRUN_FACTOR: Long = 4

// Graph visits of the Boolean repair closure that cost one unit of work.
internal const val BOOLEAN_REPAIR_VISITS_PER_WORK: Long = 128_000L

// Initial sizes of growing buffers.
internal const val MOVE_SINK_INITIAL_CAPACITY: Int = 16
internal const val MOVE_DELTAS_INITIAL_ENTRIES: Int = 16
internal const val CHANNELING_SINK_INITIAL_PARTS: Int = 4
internal const val REAL_MOVE_INITIAL_PARTNERS: Int = 4
internal const val REAL_POLISH_INITIAL_ENTRIES: Int = 64

// Sparse Jacobian entries per work-charge step inside continuous polish CG iterations.
internal const val REAL_POLISH_ENTRIES_PER_CHARGE: Int = 64

// Intensified polish cadence for the basin-hopping continuous-polish catalog arm (half of the default
// `continuousPolishCadence = 16`); skipped picks rely on the walk's ordinary move sources.
@InternalKlauseApi
const val CONTINUOUS_POLISH_BASIN_CADENCE: Int = 8

// Size of a recorded residual: entries beyond these caps are omitted from diagnostics and counted as omitted.
internal const val RESIDUAL_MAX_FACTORS: Int = 8
internal const val RESIDUAL_MAX_COORDINATES: Int = 16
internal const val RESIDUAL_MAX_SCALAR_BITS: Int = 256

// Fixed per-mechanism repair micro-caps whose budgets govern distinct operations (array positions, recursive visits,
// coordinate enumeration, compound move width, implied-row alignment, and element-preserving move probes); exceeding
// any cap stops generating further compound repair moves for that proposal while keeping direct moves.
internal const val ELEMENT_REPAIR_MAX_POSITIONS: Int = 32
internal const val LITERAL_CHANNEL_MAX_VISITS: Int = 64
internal const val AFFINE_INDEX_MAX_COORDINATE_VALUES: Long = 64L
internal const val BOOLEAN_DEFINITION_MAX_FOLD_PARTS: Int = 64
internal const val BOOLEAN_DEFINITION_MAX_VISITS: Int = 128
internal const val BOOLEAN_DEFINITION_MAX_IMPLIED_SCAN: Int = 64
internal const val BOOLEAN_DEFINITION_MAX_IMPLIED_ROWS: Int = 4
internal const val MAX_ELEMENT_PRESERVING_PROBES: Int = 4
internal const val MAX_PRESERVED_ELEMENT_SELECTIONS: Int = 32

// Maximum improving proposals emitted per ObjectiveSeed pick on wide linear or functional objectives. Validated at
// 64 in fixed-node multi-seed Lab A/B runs on maxsat LS and mip ALNS (matching the candidate-scoring scale of a
// single pick without losing descent quality). When exceeded, emission stops for the pick and a rotating cursor
// covers the remaining variables on subsequent picks.
internal const val OBJECTIVE_SEED_MAX_PROPOSALS: Int = 64

// Every heuristic tuning constant of local search, carried on LocalSearchEngine / LocalSearchState so lab sweeps
// can override individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
@InternalKlauseApi
data class LocalSearchTuning(
    // Hundreds of implied rows then weigh about as much as a handful of structural ones, so early descent follows
    // the real feasible region.
    val impliedFactorInitialWeight: Double = 0.1,
    // Short windows favour early schedules and can keep the resource profile dense; wider scheduling domains are
    // truncated to `[min, min + scheduleWindow - 1]` for local search.
    val scheduleWindow: Long = 1L shl 20,
    // Values drawn from a domain too wide to walk; sampling stops after this many draws.
    val wideDomainDraws: Int = 16,
    // Bits of the widest anchored draw: values within about a million of the anchor.
    val anchoredDrawBits: Int = 20,
    // Captured candidates hold one assignment copy each, so a batch stays small whatever the objective would accept;
    // remaining candidates are scored in subsequent batches.
    val scoredObjectiveMaxBatch: Int = 64,
    // Repairs of a defined variable through its definition: recursion depth along definition chains, repair
    // alternatives emitted per repair/predicate, and integer domain cardinality enumerated for repair choices;
    // exceeding any cap stops generating further compound repair moves for that proposal while keeping direct moves.
    val repairMaxDepth: Int = 16,
    val repairMaxAlternatives: Int = 4,
    val repairMaxChoiceValues: Long = 32L,
    // Real-set moves between scheduled re-summations of the rows over continuous columns.
    val realRefreshInterval: Int = 4096,
    // Newton steps on the reals that equations compute; stops after these rounds and returns with the remaining
    // residual.
    val realEquationNewtonRounds: Int = 12,
    // Ordinary steps an open side reaches in one move.
    val realMoveOpenReach: Double = 8.0,
    // Ratio between the successive step lengths tried along a line.
    val realMoveStepRatio: Double = 4.0,
    // Candidate values of an argmin jump on a wide domain; stops scanning/drawing once reached.
    val argminMaxSatisfiedBreakpoints: Int = 8,
    val argminFallbackRandomTries: Int = 6,
    // Candidate values sampled per wide integer variable during greedy initialization; wider domains draw randomly.
    val greedyInitMaxTries: Int = 16,
    // Largest geometric step seeded per leaf var during functional-objective descent; stops doubling past this step.
    val objectiveSeedMaxStep: Int = 4096,
    // Rejection-sampling attempts allowed per requested swap; stops searching for more swaps once reached.
    val stallSwapAttemptsPerSwap: Int = 4,
    // Partition relocations offered per call, and the attempts allowed for them; stops proposing once reached.
    val partitionRelocationProposals: Int = 4,
    val partitionRelocationAttempts: Int = 24,
    // Continuous polish cadence and Newton/CG/objective-descent budgets:
    // - `continuousPolishCadence` (16) amortizes sparse CG projection across
    //   single-variable repair steps while still firing immediately on entering feasibility; skipped picks rely
    //   on the walk's ordinary move sources.
    // - `continuousPolishMaxRounds` (12, matching `realEquationNewtonRounds` and spatial leaf polish) gives
    //   quadratic Newton convergence enough rounds to reach `POLISH_SETTLED` from O(1) residuals; exceeding
    //   returns the best improved point reached so far.
    // - `continuousPolishMaxIterations` (64, matching `OBJECTIVE_SEED_MAX_PROPOSALS`) bounds per-round CG work
    //   for repeated local-search triggers well below B&B's single-leaf cap; exceeding uses the accumulated step.
    // - `continuousPolishRequiredDecrease` (0.5, matching spatial leaf polish) halves the normalized residual on
    //   an accepted full Newton step; higher residuals fall back to bound-constrained and damped steps.
    // - `continuousPolishLineSearchBacktracks` (6) and `continuousPolishObjectiveBacktracks` (6) halve trial
    //   steps down to 1/64 length on curved nonconvex manifolds before abandoning the advance.
    // - `continuousPolishObjectiveSteps` (6, matching spatial leaf polish) caps tangent-nullspace descent steps
    //   per feasible trigger, each allowing up to `continuousPolishObjectiveReprojRounds` (4) Newton
    //   re-projection rounds to return onto nonlinear equalities; exceeding keeps the best feasible point found.
    val continuousPolishCadence: Int = 16,
    val continuousPolishMaxRounds: Int = 12,
    val continuousPolishMaxIterations: Int = 64,
    val continuousPolishRequiredDecrease: Double = 0.5,
    val continuousPolishLineSearchBacktracks: Int = 6,
    val continuousPolishObjectiveSteps: Int = 6,
    val continuousPolishObjectiveBacktracks: Int = 6,
    val continuousPolishObjectiveReprojRounds: Int = 4,
    // Real columns explored per continuous-manifold descent pick (8, to keep per-pick candidate scoring
    // balanced with the other sources); exceeding rotates the cursor.
    val continuousManifoldVarsPerPick: Int = 8,
    // Refuted infeasible-state completion probe backoff:
    // - `infeasibleCompletionViolatedStep` (16, matching `continuousPolishCadence`) keeps
    //   near-feasible starts (< 16 violated factors) at 1x while scaling larger residual states by one repair-move
    //   multiple per 16 violated factors (measured on MIPLIB mixed-integer starts where unscaled probes thrashed
    //   between restarts).
    // - `infeasibleCompletionMaxMultiplier` (8, matching `continuousManifoldVarsPerPick`,
    //   i.e. three doublings) caps the initial violation multiple before consecutive plateau refutations double
    //   exponentially until violation halves or feasibility is reached; exceeding caps only the base multiple.
    val infeasibleCompletionViolatedStep: Int = 16,
    val infeasibleCompletionMaxMultiplier: Long = 8L,
    // Per-pick candidate-evaluation work budget (16_384, four `PROPAGATION_WORK_PER_NODE` equivalents rounded to a
    // power of two, covering factor refreshes, occurrence scans, and saved/restored probe coordinates). Normal picks
    // stay well below this cap; on large CP models (such as cable-tree wiring) where a single probe touches thousands
    // of factors or definitions, exceeding it stops scoring additional candidates for that pick (after at least one
    // candidate is scored) and skips tabu aspiration probes, selecting from the candidates already evaluated so move
    // throughput stays responsive without affecting soundness.
    val maxPickProbeWork: Long = 16_384L,
) {
    init {
        TuningBounds.positive(impliedFactorInitialWeight, "impliedFactorInitialWeight")
        TuningBounds.positive(scheduleWindow, "scheduleWindow")
        TuningBounds.positive(wideDomainDraws, "wideDomainDraws")
        require(anchoredDrawBits in 0..61) { "anchoredDrawBits must be in [0, 61]" }
        TuningBounds.positive(scoredObjectiveMaxBatch, "scoredObjectiveMaxBatch")
        TuningBounds.nonNegative(repairMaxDepth, "repairMaxDepth")
        TuningBounds.positive(repairMaxAlternatives, "repairMaxAlternatives")
        TuningBounds.positive(repairMaxChoiceValues, "repairMaxChoiceValues")
        TuningBounds.positive(realRefreshInterval, "realRefreshInterval")
        TuningBounds.nonNegative(realEquationNewtonRounds, "realEquationNewtonRounds")
        TuningBounds.positive(realMoveOpenReach, "realMoveOpenReach")
        TuningBounds.growthFactor(realMoveStepRatio, "realMoveStepRatio")
        TuningBounds.nonNegative(argminMaxSatisfiedBreakpoints, "argminMaxSatisfiedBreakpoints")
        TuningBounds.nonNegative(argminFallbackRandomTries, "argminFallbackRandomTries")
        TuningBounds.positive(greedyInitMaxTries, "greedyInitMaxTries")
        TuningBounds.positive(objectiveSeedMaxStep, "objectiveSeedMaxStep")
        TuningBounds.positive(stallSwapAttemptsPerSwap, "stallSwapAttemptsPerSwap")
        TuningBounds.nonNegative(partitionRelocationProposals, "partitionRelocationProposals")
        TuningBounds.nonNegative(partitionRelocationAttempts, "partitionRelocationAttempts")
        TuningBounds.positive(continuousPolishCadence, "continuousPolishCadence")
        TuningBounds.positive(continuousPolishMaxRounds, "continuousPolishMaxRounds")
        TuningBounds.positive(continuousPolishMaxIterations, "continuousPolishMaxIterations")
        TuningBounds.fraction(continuousPolishRequiredDecrease, "continuousPolishRequiredDecrease")
        TuningBounds.nonNegative(continuousPolishLineSearchBacktracks, "continuousPolishLineSearchBacktracks")
        TuningBounds.nonNegative(continuousPolishObjectiveSteps, "continuousPolishObjectiveSteps")
        TuningBounds.nonNegative(continuousPolishObjectiveBacktracks, "continuousPolishObjectiveBacktracks")
        TuningBounds.nonNegative(continuousPolishObjectiveReprojRounds, "continuousPolishObjectiveReprojRounds")
        TuningBounds.positive(continuousManifoldVarsPerPick, "continuousManifoldVarsPerPick")
        TuningBounds.positive(infeasibleCompletionViolatedStep, "infeasibleCompletionViolatedStep")
        TuningBounds.positive(infeasibleCompletionMaxMultiplier, "infeasibleCompletionMaxMultiplier")
        TuningBounds.positive(maxPickProbeWork, "maxPickProbeWork")
    }

    @InternalKlauseApi
    companion object {
        val DEFAULT = LocalSearchTuning()
    }
}
