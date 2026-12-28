package com.eignex.klause.bnb

// Fixed non-heuristic branch-and-bound constants: scale-invariant initial pseudocost, growing polish buffer
// capacities, and polish work-unit accounting.

// Scale-invariant initial pseudocost per unit of fractionality before any branching has been observed; affects
// only initial candidate ordering.
internal const val DEFAULT_PSEUDOCOST: Double = 1.0

// Initial buffer capacities for spatial point polish; both double on growth.
internal const val POLISH_INITIAL_ENTRIES: Int = 32
internal const val POLISH_INITIAL_ROWS: Int = 16

// Jacobian entries charged as one unit of work per conjugate-gradient iteration in spatial point polish.
internal const val POLISH_ENTRIES_PER_CHARGE: Int = 16

// Every heuristic tuning constant of the branch-and-bound engine, its spatial search, and its linear authority
// traversal, gathered in one immutable struct carried on `BnbConfig` and `SpatialBnbConfig`. Binary64 facts and
// tolerance-coupled or A/B-tied margins remain in `BnbMargins.kt` and `BnbLinearMargins.kt`.
internal data class BnbTuning(
    // Root cut rounds: under aggressive emphasis, separation stops after aggressiveRootCutRounds and search
    // continues with the cuts already added; exceeding rootCutSliceFraction of the remaining slice ends root
    // cut separation early and starts branching.
    val aggressiveRootCutRounds: Int = 10,
    val rootCutSliceFraction: Double = 0.4,
    // Tree-node local cut separation: runs a single bounded cut round at depths 1..nodeCutMaxDepth (every node
    // up to nodeCutFullDepth, then every nodeCutCadence-th eligible node), adding at most nodeCutMaxCuts scoped
    // rows per node. Zero nodeCutMaxDepth or nodeCutMaxCuts disables tree-node cuts and proceeds directly to
    // primal checking and branching.
    val nodeCutMaxDepth: Int = 8,
    val nodeCutFullDepth: Int = 2,
    val nodeCutCadence: Long = 4L,
    val nodeCutMaxCuts: Int = 6,
    // LP work units counted as one slice node in finite B&B (`FiniteBnbSearch`): matches `PROPAGATION_WORK_PER_NODE`
    // (4,000) because one hypersparse simplex work op has comparable wall-time cost to one CP propagation step,
    // keeping B&B slices proportional to pure-CP portfolio peers without starving LP arms.
    val bnbLpWorkPerNode: Long = 4_000L,
    // Automatic in-root restarts: after inRootRestartMinNodes processed nodes (growing geometrically by
    // inRootRestartGrowth, capped at inRootRestartMaxCount automatic restarts) once early search produces new
    // clauses, bounds, cuts, or an incumbent, search re-runs root propagation, bounded level-0 probing
    // (up to inRootProbeCandidates fractional columns, capped at inRootProbeLpIterations float simplex pivots
    // per side in numerical mode), and up to inRootCutRoundsPerRestart additional root cut rounds (capped
    // cumulatively at inRootMaxCutRounds). Exceeding any cap stops that phase and resumes tree search with
    // whatever tightenings and cuts were already applied.
    val inRootRestartMinNodes: Long = 64L,
    val inRootRestartMaxCount: Int = 3,
    val inRootRestartGrowth: Int = 2,
    val inRootProbeCandidates: Int = 8,
    val inRootProbeLpIterations: Int = 50,
    val inRootCutRoundsPerRestart: Int = 2,
    val inRootMaxCutRounds: Int = 6,
    // Parallel work-stealing wait budget: while a sibling worker expands the root or current frontier node,
    // an idle worker yields up to parallelWaitYieldAttempts times before pausing its slice and returning
    // control to the caller or portfolio scheduler.
    val parallelWaitYieldAttempts: Int = 16,
    // Rounding dives on fractional LP points: run at every node up to roundingHeuristicFullDepth, and below that
    // only every roundingHeuristicCadence-th fractional point; skipped nodes proceed directly to branching.
    val roundingHeuristicFullDepth: Int = 4,
    val roundingHeuristicCadence: Long = 8L,
    // Retired rows at which the node LP is compacted on the next backtrack pop, and maximum pop depth across
    // which non-compacted backtracks retain live dual-feasible LU factors: depth 2 covers sibling (1) and
    // uncle/grandparent (2) switches whose active bounds stay close to the live basis; deeper pops exceed the
    // cap and reload the saved ancestor warm-start basis instead.
    val nodeLpCompactRetiredRows: Int = 32,
    val nodeLpLiveReuseMaxPopDepth: Int = 2,
    // Adaptive strong-branching probing caps: per-side simplex iteration limit matches average node solve cost
    // (probeSideNodeIterationFactor = 1 * avgNodeLpIterations, clamped to [probeMinIterationsPerSide,
    // BnbConfig.maxProbeIterationsPerSide]) so each probe side stays bounded by one typical node solve; probing
    // also requires at least 2 * probeMinIterationsPerSide remaining budget before launching a candidate (so
    // budget slivers do not pay scope setup for 1-pivot probes), and once at least one candidate is probed at a
    // node, further candidates stop once node probe iterations reach
    // max(2 * adaptiveSideLimit, remainingBudget / probeNodeBudgetDivisor) so early nodes do not exhaust the
    // initial probe budget in one cliff. Exceeding any cap stops probing and falls back to pseudocost scores.
    val probeSideNodeIterationFactor: Int = 1,
    val probeMinIterationsPerSide: Int = 10,
    val probeNodeBudgetDivisor: Int = 4,
    // Per-query yielding simplex allowance for numerical spatial-B&B node LPs and OBBT probes:
    // caps pivots at `spatialNodeLpPivotFactor * (m + numVars) + spatialNodeLpPivotBase` and
    // numerical/singular restarts at `spatialNodeLpMaxRestarts` (0 leaves a side unbounded).
    // The 50*(m + numVars) + 200 pivot budget scales linearly with relaxation size well above
    // typical spatial node solves (~60 pivots on 500-variable QPs) while bounding degenerate
    // cycling; 4 restarts bounds singular/numerical recovery loops (which otherwise spin through
    // dozens of singular refactorizations per pass on `qplib/QPLIB_3337`). Exceeding either yields
    // splittable nodes to fallback (retaining any dual-feasible stopped bound and splitting the
    // node box); unsplittable leaves escalate to an unbounded solve funded by the containing budget
    // before being declared unresolved.
    val spatialNodeLpPivotFactor: Int = 50,
    val spatialNodeLpPivotBase: Int = 200,
    val spatialNodeLpMaxRestarts: Int = 4,
    // Bits of the widest exact number the spatial search puts in the LP; wider cuts, guarded rows, and
    // tightened bounds are omitted from the node LP, keeping a weaker but sound relaxation.
    val spatialMaxLpBits: Int = 4096,
    // Exact spatial dyadic rounding: transcendental cut anchors above spatialExactCutAnchorMaxBits and FBBT
    // bounds above spatialExactBoundMaxBits are rounded onto a 2^-spatialExactRoundingBits grid (anchors
    // clamped to the box, bounds widened outward), preserving soundness while bounding rational growth.
    val spatialExactRoundingBits: Int = 32,
    // Spatial propagation steps per run, in numerical and in exact mode; exceeding stops the FBBT worklist
    // early and returns the bounds tightened so far, deferring further narrowing to child nodes.
    val spatialMaxPropagationSteps: Int = 4096,
    val spatialMaxExactPropagationSteps: Int = 128,
    // Spatial propagation keeps a bound only when it moves by more than this share of its size (smaller moves
    // are ignored without re-enqueuing, except when leaving zero or collapsing to a point or empty box):
    // fixed-node MINLP/QFNRA A/B (2 seeds) showed 1e-9 strictly beats both 1e-11 and 1e-6 on objective quality
    // (`alan`).
    val spatialMinImprovement: Double = 1e-9,
    // Spatial point polish: polishMaxRounds caps Newton rounds (returning the point reached so far or null if
    // no round improved, falling back to other repairs or branching); polishMaxIterations caps CG iterations
    // per round (using the accumulated step); a round leaving more than polishRequiredDecrease of the prior
    // residual stops early unless damped backtracking succeeds; polishLineSearchBacktracks caps step-size
    // halvings (up to 4, matching polishObjectiveBacktracks down to 1/16 step length) when a full Newton step
    // overshoots curved nonconvex constraints (exhausting the backtracks abandons that Newton advance and lets
    // other repairs or branching proceed); polishObjectiveSteps caps projected objective-descent steps after
    // reaching feasibility, each trying up to polishObjectiveBacktracks step-size halvings and up to
    // polishObjectiveReprojRounds Newton re-projection rounds per trial step (when exhausted, the trial is
    // accepted only if its residual stays within max(feasLimit, current.error), else the step is halved).
    val polishMaxRounds: Int = 12,
    val polishMaxIterations: Int = 200,
    val polishRequiredDecrease: Double = 0.5,
    val polishLineSearchBacktracks: Int = 4,
    val polishObjectiveSteps: Int = 6,
    val polishObjectiveBacktracks: Int = 4,
    val polishObjectiveReprojRounds: Int = 2,
    // Spatial primal exploration (validated by fixed-node QPLIB A/B across 30 QP/MIQP instances, 3 seeds,
    // raising feasible cases from 15/90 to 54/90):
    // - `spatialPreIncumbentPlungeLimit` (64 = 4 * BnbConfig.plungeLimit) is sized to cross the 50-80 discrete
    //   variable counts of nonconvex QPLIB MIQPs (`QPLIB_3728`, `QPLIB_3748`) in a single plunge before the
    //   first incumbent while keeping live LU factors; hitting it yields to normal best-bound selection.
    // - `spatialPrimalCompletionCadence` (4 = half of `roundingHeuristicCadence`) and
    //   `spatialPrimalCompletionIncumbentCadence` (16 = twice `roundingHeuristicCadence`) throttle fixed-discrete
    //   LP completions 4x once an incumbent exists; skipped checks proceed directly to branching.
    // - `spatialPrimalDiveMaxSteps` (24, matching `spatialBoundedObbtMaxColumns`) caps discrete fixing rounds per
    //   dive before rounding remaining coordinates, and `spatialPrimalDiveStepIterations` (80, ~1.3x the ~60-pivot
    //   typical spatial node solve noted on `spatialNodeLpPivotFactor`) gives each single-bound re-solve enough
    //   dual pivots to propagate linear couplings without tail stalls; exceeding either stops the dive and falls
    //   back to normal branching.
    // - `spatialPrimalDiveCadence` (8, matching `roundingHeuristicCadence`) and
    //   `spatialPrimalDiveIncumbentCadence` (32, 4x slower after an incumbent) throttle multi-LP dives, and
    //   `spatialMultistartPolishCadence` (8, matching `roundingHeuristicCadence`) bounds pre-incumbent midpoint
    //   and blended polish; skipped checks proceed directly to branching.
    val spatialPreIncumbentPlungeLimit: Int = 64,
    val spatialPrimalCompletionCadence: Long = 4L,
    val spatialPrimalCompletionIncumbentCadence: Long = 16L,
    val spatialPrimalDiveMaxSteps: Int = 24,
    val spatialPrimalDiveStepIterations: Int = 80,
    val spatialPrimalDiveCadence: Long = 8L,
    val spatialPrimalDiveIncumbentCadence: Long = 32L,
    val spatialMultistartPolishCadence: Long = 8L,
    // Incremental spatial estimator refresh: at non-root nodes, box-dependent estimators for an operator are
    // re-emitted only when an operand box narrows by at least `spatialEstimatorRefreshMinShrink` (or changes
    // boundedness/point/sign state) relative to the last synced snapshot on the active path, avoiding redundant
    // `LpScopedSolver.append` calls and preserving live simplex LU factorizations across plunges.
    val spatialEstimatorRefreshMinShrink: Double = 0.05,
    // Cap on globally valid convex tangent cuts permanently promoted across backtracks in numerical spatial B&B,
    // both globally and per operator; once full, additional tangent cuts are emitted node-scoped so the base LP
    // stays compact and well-conditioned without accumulating near-parallel rows.
    val spatialMaxGlobalTangents: Int = 256,
    val spatialMaxGlobalTangentsPerOp: Int = 4,
    // Root bounded OBBT budgets in numerical spatial B&B: caps the number of bounded nonlinear argument columns
    // probed, cumulative simplex pivots spent across bounded probes, and consecutive non-tightening columns before
    // stopping early; columns beyond these budgets keep their FBBT boxes and tighten via branching.
    val spatialBoundedObbtMaxColumns: Int = 24,
    val spatialBoundedObbtMaxTotalPivots: Int = 1000,
    val spatialBoundedObbtMaxStallColumns: Int = 4,
    // Maximum propagation steps after the virtual incumbent-cutoff row tightens a bound in numerical FBBT
    // (floored at 2 * numColumns up to spatialMaxPropagationSteps); exceeding stops further cutoff-driven
    // narrowing at that node and lets LP tangent cuts close the remaining gap on smooth tangent optima.
    val spatialCutoffFbbtMaxSteps: Int = 64,
    // Maximum linear equality row arity and target-column incident row count eligible for Pass-2 free real
    // variable substitution in numerical spatial presolve; rows or columns exceeding these fill-in limits
    // stay in the graph un-substituted.
    val spatialPresolveMaxSubstitutionRowArity: Int = 4,
    val spatialPresolveMaxSubstitutionRowUses: Int = 4,
    // A guard within the integrality tolerance of its value relaxes its row by the coefficient times that
    // tolerance; exceeding maxGuardCoefficient emits a dedicated slack column instead of big-M terms.
    val maxGuardCoefficient: Long = 10_000L,
    // Non-root spatial BQP and RLT cut separation: runs only up to `spatialNodeBqpRltMaxDepth` and emits at most
    // `spatialNodeBqpRltMaxCuts` cuts per node (keeping highest-efficacy non-parallel cuts) so deep node LPs stay
    // compact while root cuts remain active across the entire tree.
    val spatialNodeBqpRltMaxDepth: Int = 4,
    val spatialNodeBqpRltMaxCuts: Int = 8,
    // Lazy McCormick separation for numerical spatial B&B: when the expression graph has more than
    // `spatialLazyMcCormickThreshold` bilinear Product ops, skip eager 4-plane McCormick emission in
    // `buildNodeEstimatorRows` and separate at most `spatialLazyMcCormickMaxCutsPerRound` violated high-efficacy
    // McCormick cuts per root/node cut round, keeping large QPLIB/MINLPLib root LPs compact.
    val spatialLazyMcCormickThreshold: Int = 512,
    val spatialLazyMcCormickMaxCutsPerRound: Int = 128,
    // Maximum connected-component dimension for dense indefinite cyclic-Jacobi eigendecomposition reformulation
    // in numerical spatial B&B; larger indefinite blocks keep their original Product ops (handled by lazy
    // McCormick separation).
    val spatialQuadraticReformulationMaxEigenDim: Int = 64,
    // Exact linear compact frontier refutations: exceeding frontierRefutationMaxEntries evicts the oldest entry
    // in FIFO order; frontierRefutationWorkDivisor funds cumulative refutation work and per-verification budgets
    // as a 1/divisor share of granted source LP work (and remaining allocation), pausing further caching,
    // verification, and lookups until the solve earns more work while exact search continues; exceeding
    // compactRefutationMaxDepth or compactRefutationMaxVisited skips extracting a compact refutation from that
    // derivation.
    val frontierRefutationMaxEntries: Int = 32,
    val frontierRefutationWorkDivisor: Long = 8L,
    val compactRefutationMaxDepth: Int = 32,
    val compactRefutationMaxVisited: Int = 128,
    // Numerical polynomial portfolio slicing (when mixed mode interleaves spatial B&B with numerical LS on fewer
    // cores than workers): `spatialPortfolioBaseSliceWork` (64 work units, growing by 1.5x up to
    // `spatialPortfolioMaxSliceWork`) and `spatialPortfolioProbeSliceMillis` (500 ms) allow a productive LS arm
    // to complete an initial ~50-move descent burst in one slice while letting spatial B&B complete nodes
    // cleanly between slices.
    val spatialPortfolioBaseSliceWork: Long = 64L,
    val spatialPortfolioMaxSliceWork: Long = 1024L,
    val spatialPortfolioProbeSliceMillis: Long = 500L,
    // Numerical spatial local search (`NumericalSpatialLocalSearch`):
    // - `spatialLsTabuTenure` (7) forbids immediate reversal of recently moved decision columns unless aspiration
    //   beats the best violation or objective.
    // - `spatialLsWeightSmoothCadence` (32) and `spatialLsWeightSmoothFactor` (0.8, matching CBLS `smoothFactor`)
    //   decay adaptive constraint weights on stalls so early hard rows do not dominate indefinitely.
    // - `spatialLsMaxStallsBeforeRestart` (64) triggers a basin-hopping perturbation or fresh multi-start once a
    //   walk makes no progress; exceeding it restarts from the best/elite basin or a new random box sample.
    // - `spatialLsPolishCadence` (8) throttles coupled Newton/projected-descent `SpatialPointPolish` calls during
    //   stalled walks on models with continuous variables, and `spatialLsMaxConsecutivePolishSteps` (4) caps
    //   consecutive feasible polish descent bursts before returning to discrete/coordinate exploration.
    // - `spatialLsSampleViolatedRows` (4, matching CBLS `violatedSampleCount`) caps violated constraints sampled
    //   per infeasible repair pick; `spatialLsObjectiveWindow` (64) caps the rotating window of decision columns
    //   scanned per feasible descent step; `spatialLsPairSwapSample` (16) caps opposite-value discrete pair swaps
    //   probed at feasible 1-move local optima; exceeding each cap defers remaining candidates to subsequent steps.
    // - `spatialLsCheckCadence` (8) batches source verification during rapid improving 1-move descent once an
    //   initial checked incumbent is published; the first feasible point, every local optimum, and every slice
    //   boundary are still verified immediately so `timeToFirstFeasible` and soundness are unaffected.
    // - Budgeted mixed-mode LS pooling (`spatialLsInitialProbeWork`, `spatialLsMinProbeWork`,
    //   `spatialLsInitialProbeDivisor`, `spatialLsImprovementGrantWork`, `spatialLsMaxBudgetDivisor`,
    //   `spatialLsMaxBudgetedStalls`): under a fixed node budget in mixed mode, LS starts with a small pooled
    //   probe `min(spatialLsInitialProbeWork, max(spatialLsMinProbeWork, limit / spatialLsInitialProbeDivisor))`
    //   so unproductive LS retires early without starving spatial B&B; each global checked incumbent improvement
    //   earns `+spatialLsImprovementGrantWork` up to `limit / spatialLsMaxBudgetDivisor` (preserving at least half
    //   the fixed budget for spatial B&B); exceeding the pool cap or stalling `spatialLsMaxBudgetedStalls` moves
    //   without a global improvement retires the LS arm while spatial B&B continues. Standalone `LOCAL_SEARCH`
    //   and unbudgeted solves are not capped by these mixed-mode pool parameters.
    val spatialLsTabuTenure: Int = 7,
    val spatialLsTabuJitter: Int = 2,
    val spatialLsRecomputeCadence: Long = 64L,
    val spatialLsMaxRowRepairVars: Int = 32,
    val spatialLsWeightSmoothCadence: Int = 32,
    val spatialLsWeightSmoothFactor: Double = 0.8,
    val spatialLsWeightResetRestarts: Long = 4L,
    val spatialLsMaxStallsBeforeRestart: Int = 64,
    val spatialLsEscapeMinStalls: Int = 4,
    val spatialLsPolishCadence: Int = 8,
    val spatialLsMaxConsecutivePolishSteps: Int = 4,
    val spatialLsSampleViolatedRows: Int = 4,
    val spatialLsObjectiveWindow: Int = 64,
    val spatialLsPairSwapSample: Int = 16,
    // Profile noise probabilities, restart anchor adoption probability, perturbation ratios, and unbounded box
    // sampling spans for `NumericalSpatialLocalSearch` (controlling exploration vs intensification without hard
    // termination).
    val spatialLsBalancedNoiseProb: Double = 0.05,
    val spatialLsFjumpNoiseProb: Double = 0.12,
    val spatialLsPolishNoiseProb: Double = 0.03,
    val spatialLsAnchorRestartProb: Double = 0.65,
    val spatialLsSharedIntensifyPerturb: Double = 0.05,
    val spatialLsSharedPerturb: Double = 0.15,
    val spatialLsIntensifyPerturbBase: Double = 0.04,
    val spatialLsBalancedPerturbBase: Double = 0.08,
    val spatialLsBalancedPerturbStep: Double = 0.06,
    val spatialLsFjumpPerturb: Double = 0.25,
    val spatialLsRealStepFraction: Double = 0.25,
    val spatialLsIntPerturbBase: Double = 0.1,
    val spatialLsIntPerturbSpan: Double = 0.3,
    val spatialLsUnboundedIntSeedSpan: Int = 8,
    val spatialLsUnboundedRealSeedSpan: Double = 4.0,
    val spatialLsCheckCadence: Int = 8,
    val spatialLsInitialProbeWork: Long = 24L,
    val spatialLsMinProbeWork: Long = 8L,
    val spatialLsInitialProbeDivisor: Long = 16L,
    val spatialLsImprovementGrantWork: Long = 16L,
    val spatialLsMaxBudgetDivisor: Long = 2L,
    val spatialLsMaxBudgetedStalls: Int = 16,
) {
    val spatialExactCutAnchorMaxBits: Int get() = spatialExactRoundingBits
    val spatialExactBoundMaxBits: Int get() = 2 * spatialExactRoundingBits

    init {
        require(aggressiveRootCutRounds >= 0) { "aggressiveRootCutRounds must be >= 0" }
        require(rootCutSliceFraction.isFinite() && rootCutSliceFraction > 0.0 && rootCutSliceFraction <= 1.0) {
            "rootCutSliceFraction must be in (0, 1]"
        }
        require(nodeCutMaxDepth >= 0) { "nodeCutMaxDepth must be >= 0" }
        require(nodeCutFullDepth >= 0) { "nodeCutFullDepth must be >= 0" }
        require(nodeCutCadence > 0L) { "nodeCutCadence must be > 0" }
        require(nodeCutMaxCuts >= 0) { "nodeCutMaxCuts must be >= 0" }
        require(bnbLpWorkPerNode > 0L) { "bnbLpWorkPerNode must be > 0" }
        require(inRootRestartMinNodes > 0L) { "inRootRestartMinNodes must be > 0" }
        require(inRootRestartMaxCount >= 0) { "inRootRestartMaxCount must be >= 0" }
        require(inRootRestartGrowth >= 1) { "inRootRestartGrowth must be >= 1" }
        require(inRootProbeCandidates >= 0) { "inRootProbeCandidates must be >= 0" }
        require(inRootProbeLpIterations >= 0) { "inRootProbeLpIterations must be >= 0" }
        require(inRootCutRoundsPerRestart >= 0) { "inRootCutRoundsPerRestart must be >= 0" }
        require(inRootMaxCutRounds >= 0) { "inRootMaxCutRounds must be >= 0" }
        require(parallelWaitYieldAttempts >= 0) { "parallelWaitYieldAttempts must be >= 0" }
        require(roundingHeuristicFullDepth >= 0) { "roundingHeuristicFullDepth must be >= 0" }
        require(roundingHeuristicCadence > 0L) { "roundingHeuristicCadence must be > 0" }
        require(nodeLpCompactRetiredRows > 0) { "nodeLpCompactRetiredRows must be > 0" }
        require(nodeLpLiveReuseMaxPopDepth >= 0) { "nodeLpLiveReuseMaxPopDepth must be >= 0" }
        require(probeSideNodeIterationFactor >= 1) { "probeSideNodeIterationFactor must be >= 1" }
        require(probeMinIterationsPerSide >= 1) { "probeMinIterationsPerSide must be >= 1" }
        require(probeNodeBudgetDivisor >= 1) { "probeNodeBudgetDivisor must be >= 1" }
        require(spatialNodeLpPivotFactor >= 0) { "spatialNodeLpPivotFactor must be >= 0" }
        require(spatialNodeLpPivotBase >= 0) { "spatialNodeLpPivotBase must be >= 0" }
        require(spatialNodeLpMaxRestarts >= 0) { "spatialNodeLpMaxRestarts must be >= 0" }
        require(spatialMaxLpBits > 0) { "spatialMaxLpBits must be > 0" }
        require(spatialExactRoundingBits in 1..62) { "spatialExactRoundingBits must be in 1..62" }
        require(spatialMaxPropagationSteps > 0) { "spatialMaxPropagationSteps must be > 0" }
        require(spatialMaxExactPropagationSteps > 0) { "spatialMaxExactPropagationSteps must be > 0" }
        require(spatialMinImprovement.isFinite() && spatialMinImprovement >= 0.0) {
            "spatialMinImprovement must be >= 0"
        }
        require(polishMaxRounds >= 0) { "polishMaxRounds must be >= 0" }
        require(polishMaxIterations >= 0) { "polishMaxIterations must be >= 0" }
        require(polishRequiredDecrease.isFinite() && polishRequiredDecrease > 0.0 && polishRequiredDecrease <= 1.0) {
            "polishRequiredDecrease must be in (0, 1]"
        }
        require(polishLineSearchBacktracks >= 0) { "polishLineSearchBacktracks must be >= 0" }
        require(polishObjectiveSteps >= 0) { "polishObjectiveSteps must be >= 0" }
        require(polishObjectiveBacktracks >= 0) { "polishObjectiveBacktracks must be >= 0" }
        require(polishObjectiveReprojRounds >= 0) { "polishObjectiveReprojRounds must be >= 0" }
        require(spatialPreIncumbentPlungeLimit >= 0) { "spatialPreIncumbentPlungeLimit must be >= 0" }
        require(spatialPrimalCompletionCadence > 0L) { "spatialPrimalCompletionCadence must be > 0" }
        require(spatialPrimalCompletionIncumbentCadence > 0L) {
            "spatialPrimalCompletionIncumbentCadence must be > 0"
        }
        require(spatialPrimalDiveMaxSteps >= 0) { "spatialPrimalDiveMaxSteps must be >= 0" }
        require(spatialPrimalDiveStepIterations >= 0) { "spatialPrimalDiveStepIterations must be >= 0" }
        require(spatialPrimalDiveCadence > 0L) { "spatialPrimalDiveCadence must be > 0" }
        require(spatialPrimalDiveIncumbentCadence > 0L) { "spatialPrimalDiveIncumbentCadence must be > 0" }
        require(spatialMultistartPolishCadence > 0L) { "spatialMultistartPolishCadence must be > 0" }
        require(
            spatialEstimatorRefreshMinShrink.isFinite() &&
                spatialEstimatorRefreshMinShrink >= 0.0 &&
                spatialEstimatorRefreshMinShrink <= 1.0,
        ) {
            "spatialEstimatorRefreshMinShrink must be in [0, 1]"
        }
        require(spatialMaxGlobalTangents >= 0) { "spatialMaxGlobalTangents must be >= 0" }
        require(spatialMaxGlobalTangentsPerOp >= 0) { "spatialMaxGlobalTangentsPerOp must be >= 0" }
        require(spatialBoundedObbtMaxColumns >= 0) { "spatialBoundedObbtMaxColumns must be >= 0" }
        require(spatialBoundedObbtMaxTotalPivots >= 0) { "spatialBoundedObbtMaxTotalPivots must be >= 0" }
        require(spatialBoundedObbtMaxStallColumns >= 0) { "spatialBoundedObbtMaxStallColumns must be >= 0" }
        require(spatialCutoffFbbtMaxSteps >= 0) { "spatialCutoffFbbtMaxSteps must be >= 0" }
        require(spatialPresolveMaxSubstitutionRowArity >= 2) {
            "spatialPresolveMaxSubstitutionRowArity must be >= 2"
        }
        require(spatialPresolveMaxSubstitutionRowUses >= 1) {
            "spatialPresolveMaxSubstitutionRowUses must be >= 1"
        }
        require(maxGuardCoefficient > 0L) { "maxGuardCoefficient must be > 0" }
        require(spatialNodeBqpRltMaxDepth >= 0) { "spatialNodeBqpRltMaxDepth must be >= 0" }
        require(spatialNodeBqpRltMaxCuts >= 0) { "spatialNodeBqpRltMaxCuts must be >= 0" }
        require(spatialLazyMcCormickThreshold >= 0) { "spatialLazyMcCormickThreshold must be >= 0" }
        require(spatialLazyMcCormickMaxCutsPerRound > 0) { "spatialLazyMcCormickMaxCutsPerRound must be > 0" }
        require(spatialQuadraticReformulationMaxEigenDim >= 0) {
            "spatialQuadraticReformulationMaxEigenDim must be >= 0"
        }
        require(frontierRefutationMaxEntries > 0) { "frontierRefutationMaxEntries must be > 0" }
        require(frontierRefutationWorkDivisor >= 1L) { "frontierRefutationWorkDivisor must be >= 1" }
        require(compactRefutationMaxDepth > 0) { "compactRefutationMaxDepth must be > 0" }
        require(compactRefutationMaxVisited > 0) { "compactRefutationMaxVisited must be > 0" }
        require(spatialPortfolioBaseSliceWork > 0L) { "spatialPortfolioBaseSliceWork must be > 0" }
        require(spatialPortfolioMaxSliceWork >= spatialPortfolioBaseSliceWork) {
            "spatialPortfolioMaxSliceWork must be >= spatialPortfolioBaseSliceWork"
        }
        require(spatialPortfolioProbeSliceMillis > 0L) { "spatialPortfolioProbeSliceMillis must be > 0" }
        require(spatialLsTabuTenure >= 0) { "spatialLsTabuTenure must be >= 0" }
        require(spatialLsTabuJitter >= 0) { "spatialLsTabuJitter must be >= 0" }
        require(spatialLsRecomputeCadence > 0L) { "spatialLsRecomputeCadence must be > 0" }
        require(spatialLsMaxRowRepairVars > 0) { "spatialLsMaxRowRepairVars must be > 0" }
        require(spatialLsWeightSmoothCadence > 0) { "spatialLsWeightSmoothCadence must be > 0" }
        require(
            spatialLsWeightSmoothFactor.isFinite() &&
                spatialLsWeightSmoothFactor > 0.0 &&
                spatialLsWeightSmoothFactor <= 1.0,
        ) {
            "spatialLsWeightSmoothFactor must be in (0, 1]"
        }
        require(spatialLsWeightResetRestarts > 0L) { "spatialLsWeightResetRestarts must be > 0" }
        require(spatialLsMaxStallsBeforeRestart > 0) { "spatialLsMaxStallsBeforeRestart must be > 0" }
        require(spatialLsEscapeMinStalls > 0) { "spatialLsEscapeMinStalls must be > 0" }
        require(spatialLsPolishCadence > 0) { "spatialLsPolishCadence must be > 0" }
        require(spatialLsMaxConsecutivePolishSteps >= 0) { "spatialLsMaxConsecutivePolishSteps must be >= 0" }
        require(spatialLsSampleViolatedRows > 0) { "spatialLsSampleViolatedRows must be > 0" }
        require(spatialLsObjectiveWindow > 0) { "spatialLsObjectiveWindow must be > 0" }
        require(spatialLsPairSwapSample >= 0) { "spatialLsPairSwapSample must be >= 0" }
        require(spatialLsBalancedNoiseProb in 0.0..1.0) { "spatialLsBalancedNoiseProb must be in [0, 1]" }
        require(spatialLsFjumpNoiseProb in 0.0..1.0) { "spatialLsFjumpNoiseProb must be in [0, 1]" }
        require(spatialLsPolishNoiseProb in 0.0..1.0) { "spatialLsPolishNoiseProb must be in [0, 1]" }
        require(spatialLsAnchorRestartProb in 0.0..1.0) { "spatialLsAnchorRestartProb must be in [0, 1]" }
        require(spatialLsSharedIntensifyPerturb in 0.0..1.0) { "spatialLsSharedIntensifyPerturb must be in [0, 1]" }
        require(spatialLsSharedPerturb in 0.0..1.0) { "spatialLsSharedPerturb must be in [0, 1]" }
        require(spatialLsIntensifyPerturbBase in 0.0..1.0) { "spatialLsIntensifyPerturbBase must be in [0, 1]" }
        require(spatialLsBalancedPerturbBase in 0.0..1.0) { "spatialLsBalancedPerturbBase must be in [0, 1]" }
        require(spatialLsBalancedPerturbStep >= 0.0 && spatialLsBalancedPerturbStep.isFinite()) {
            "spatialLsBalancedPerturbStep must be finite and >= 0"
        }
        require(spatialLsFjumpPerturb in 0.0..1.0) { "spatialLsFjumpPerturb must be in [0, 1]" }
        require(spatialLsRealStepFraction > 0.0 && spatialLsRealStepFraction <= 1.0) {
            "spatialLsRealStepFraction must be in (0, 1]"
        }
        require(spatialLsIntPerturbBase >= 0.0 && spatialLsIntPerturbBase.isFinite()) {
            "spatialLsIntPerturbBase must be finite and >= 0"
        }
        require(spatialLsIntPerturbSpan >= 0.0 && spatialLsIntPerturbSpan.isFinite()) {
            "spatialLsIntPerturbSpan must be finite and >= 0"
        }
        require(spatialLsUnboundedIntSeedSpan > 0) { "spatialLsUnboundedIntSeedSpan must be > 0" }
        require(spatialLsUnboundedRealSeedSpan > 0.0 && spatialLsUnboundedRealSeedSpan.isFinite()) {
            "spatialLsUnboundedRealSeedSpan must be finite and > 0"
        }
        require(spatialLsCheckCadence > 0) { "spatialLsCheckCadence must be > 0" }
        require(spatialLsMinProbeWork > 0L) { "spatialLsMinProbeWork must be > 0" }
        require(spatialLsInitialProbeWork >= spatialLsMinProbeWork) {
            "spatialLsInitialProbeWork must be >= spatialLsMinProbeWork"
        }
        require(spatialLsInitialProbeDivisor > 0L) { "spatialLsInitialProbeDivisor must be > 0" }
        require(spatialLsImprovementGrantWork >= 0L) { "spatialLsImprovementGrantWork must be >= 0" }
        require(spatialLsMaxBudgetDivisor >= 1L) { "spatialLsMaxBudgetDivisor must be >= 1" }
        require(spatialLsMaxBudgetedStalls > 0) { "spatialLsMaxBudgetedStalls must be > 0" }
    }

    companion object {
        val DEFAULT: BnbTuning = BnbTuning()
    }
}
