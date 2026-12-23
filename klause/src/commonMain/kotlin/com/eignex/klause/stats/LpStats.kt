package com.eignex.klause.stats

import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult

/** Attempts of one exact certifier. A decline is an attempted check without a certificate; it never
 * says the float claim or the model is false. */
data class LpCertifierStats(
    /** Attempts across every production route. */
    val attempts: SumResult = ZERO_COUNT,
    /** Successful attempts across every production route. */
    val successes: SumResult = ZERO_COUNT,
    /** Attempts that produced no certificate across every production route. */
    val declines: SumResult = ZERO_COUNT,
    /** Attempts from search-node bounding. */
    val node: LpCertifierRouteStats = LpCertifierRouteStats(),
    /** Attempts from standalone LP consumers. */
    val standalone: LpCertifierRouteStats = LpCertifierRouteStats(),
    /** Attempts from decomposed component solves. */
    val component: LpCertifierRouteStats = LpCertifierRouteStats(),
    /** Attempts from root and presolve LP consumers. */
    val root: LpCertifierRouteStats = LpCertifierRouteStats(),
) {
    /** Combine independent route observations. */
    fun mergedWith(other: LpCertifierStats) = LpCertifierStats(
        attempts + other.attempts,
        successes + other.successes,
        declines + other.declines,
        node.mergedWith(other.node),
        standalone.mergedWith(other.standalone),
        component.mergedWith(other.component),
        root.mergedWith(other.root),
    )
}

/** Attempts of one exact certifier attributed to a single production route. */
data class LpCertifierRouteStats(
    /** Number of times the certifier ran on this route. */
    val attempts: SumResult = ZERO_COUNT,
    /** Number of attempts that yielded a certificate on this route. */
    val successes: SumResult = ZERO_COUNT,
    /** Number of attempts that yielded no certificate on this route. */
    val declines: SumResult = ZERO_COUNT,
) {
    /** Combine independent observations of this route. */
    fun mergedWith(other: LpCertifierRouteStats) = LpCertifierRouteStats(
        attempts + other.attempts,
        successes + other.successes,
        declines + other.declines,
    )
}

/** Complete modeled work and declines of rational basis verification, including abandoned attempts. */
data class LpBasisVerificationStats(
    /** Offered verification calls. */
    val calls: Long = 0L,
    /** Calls with valid, bounded source authority and basis declarations. */
    val eligible: Long = 0L,
    /** Factor factory invocations. */
    val factoryCalls: Long = 0L,
    /** Factor builds, including precision restarts and abandoned attempts. */
    val builds: Long = 0L,
    /** Calls reusing completed factors. */
    val reuse: Long = 0L,
    /** Triangular solve invocations, including failed solves. */
    val solves: Long = 0L,
    /** Arithmetic restarts across factors, solves and source verification. */
    val restarts: Long = 0L,
    /** Independent source point, dual and ray checks. */
    val checks: Long = 0L,
    /** Modeled work by operation phase. */
    val work: Map<String, Long> = emptyMap(),
    /** Cumulative modeled allocation reservations by operation phase. */
    val allocation: Map<String, Long> = emptyMap(),
    /** Terminal reasons, including resource exits retaining a complete independent proof. */
    val declines: Map<String, Long> = emptyMap(),
    /** Terminal counts keyed by operation phase and reason, separated by an underscore. */
    val terminalDeclines: Map<String, Long> = emptyMap(),
    /** Offered calls by consumer route. */
    val routes: Map<String, Long> = emptyMap(),
) {
    /** Combine independent complete observations without dropping failed work. */
    fun mergedWith(other: LpBasisVerificationStats) = LpBasisVerificationStats(
        calls + other.calls, eligible + other.eligible, factoryCalls + other.factoryCalls, builds + other.builds,
        reuse + other.reuse, solves + other.solves, restarts + other.restarts, checks + other.checks,
        mergeCounts(work, other.work), mergeCounts(allocation, other.allocation),
        mergeCounts(declines, other.declines), mergeCounts(terminalDeclines, other.terminalDeclines),
        mergeCounts(routes, other.routes),
    )
}

/** Exact continuation costs, including abandoned imports and arithmetic restarts. */
data class LpContinuationStats(
    /** Offered recovery invocations. */
    val calls: Long = 0,
    /** Invocations with validated neutral input and target declarations. */
    val eligible: Long = 0,
    /** Invocations producing a complete numerical source proof before policy. */
    val successes: Long = 0,
    /** Imported tableau builds, including abandoned builds. */
    val builds: Long = 0,
    /** Completed import pivots, including replay after overflow. */
    val imports: Long = 0,
    /** Completed feasibility pivots, including abandoned lanes. */
    val pivots: Long = 0,
    /** Dependent target columns replaced by logicals. */
    val repairs: Long = 0,
    /** Whole fixed-width operation restarts. */
    val restarts: Long = 0,
    /** Invocations resuming a compatible state. */
    val resumes: Long = 0,
    /** Invocations invalidating incompatible retained state. */
    val invalidations: Long = 0,
    /** Complete source verifier invocations. */
    val checks: Long = 0,
    /** Modeled work per phase. */
    val work: Map<String, Long> = emptyMap(),
    /** Modeled cumulative allocation reservations per phase. */
    val allocation: Map<String, Long> = emptyMap(),
    /** Terminal declines keyed by phase and reason. */
    val declines: Map<String, Long> = emptyMap(),
    /** Active invocation time, excluding time between resumes. */
    val elapsedNs: Long = 0,
) {
    /** Add disjoint invocation deltas. */
    fun mergedWith(other: LpContinuationStats) = LpContinuationStats(
        calls + other.calls, eligible + other.eligible, successes + other.successes, builds + other.builds,
        imports + other.imports, pivots + other.pivots, repairs + other.repairs, restarts + other.restarts,
        resumes + other.resumes, invalidations + other.invalidations, checks + other.checks,
        mergeCounts(work, other.work), mergeCounts(allocation, other.allocation),
        mergeCounts(declines, other.declines), elapsedNs + other.elapsedNs,
    )
}

internal fun ExactContinuationMetrics.toStats() = LpContinuationStats(
    calls = 1, eligible = if (eligible) 1 else 0, successes = if (success) 1 else 0,
    builds = builds.toLong(), imports = imports.toLong(), pivots = pivots.toLong(), repairs = repairs.toLong(),
    restarts = restarts.toLong(), resumes = if (resumed) 1 else 0, invalidations = if (invalidated) 1 else 0,
    checks = checks.toLong(), work = workByPhase.mapKeys { it.key.name },
    allocation = allocationByPhase.mapKeys { it.key.name },
    declines = decline?.let { mapOf("${phase.name}_${it.name}" to 1L) } ?: emptyMap(), elapsedNs = elapsedNs,
)

internal enum class LpRoute { NODE, STANDALONE, COMPONENT, ROOT }

/** Complete engine telemetry for one non-node production route. */
data class LpRouteSolveStats(
    /** Engine invocations on the route, including failed solves. */
    val passes: SumResult = ZERO_COUNT,
    /** Simplex pivots on the route. */
    val pivots: SumResult = ZERO_COUNT,
    /** Deterministic floating-point work on the route. */
    val workOps: SumResult = ZERO_COUNT,
    /** Invocations that requested reuse of a prior basis. */
    val warmStartAttempts: SumResult = ZERO_COUNT,
    /** Reuse attempts that retained the prior basis. */
    val warmStartHits: SumResult = ZERO_COUNT,
    /** Refactorizations from a cold slack basis. */
    val initialRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations after accepting a warm basis. */
    val warmStartRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations recovering a singular basis or update. */
    val singularRecoveryRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations after the eta-update chain limit. */
    val updateLimitRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations requested by the basis backend. */
    val backendRequestedRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations restoring unenforced gated rows. */
    val reconcileRecoveryRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations retrying a near-tolerance infeasibility candidate. */
    val numericalRecoveryRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations during primal simplex. */
    val primalRefactorizations: SumResult = ZERO_COUNT,
    /** Factorizations that came back singular. */
    val singularRefactorizations: SumResult = ZERO_COUNT,
    /** Solves abandoned because a pivot was numerically too small. */
    val smallPivotBails: SumResult = ZERO_COUNT,
) {
    /** Combine independent observations of this route. */
    fun mergedWith(other: LpRouteSolveStats) = LpRouteSolveStats(
        passes + other.passes,
        pivots + other.pivots,
        workOps + other.workOps,
        warmStartAttempts + other.warmStartAttempts,
        warmStartHits + other.warmStartHits,
        initialRefactorizations + other.initialRefactorizations,
        warmStartRefactorizations + other.warmStartRefactorizations,
        singularRecoveryRefactorizations + other.singularRecoveryRefactorizations,
        updateLimitRefactorizations + other.updateLimitRefactorizations,
        backendRequestedRefactorizations + other.backendRequestedRefactorizations,
        reconcileRecoveryRefactorizations + other.reconcileRecoveryRefactorizations,
        numericalRecoveryRefactorizations + other.numericalRecoveryRefactorizations,
        primalRefactorizations + other.primalRefactorizations,
        singularRefactorizations + other.singularRefactorizations,
        smallPivotBails + other.smallPivotBails,
    )
}

/**
 * LP-relaxation bounding counters, including merge, accumulation and snapshot support.
 * Zero for backends that never solve a relaxation.
 */
data class LpStats(
    /** Search nodes that entered LP bounding. */
    val nodePasses: SumResult = ZERO_COUNT,
    /** Standalone LP engine invocations. */
    val standalonePasses: SumResult = ZERO_COUNT,
    /** Decomposed component LP engine invocations. */
    val componentPasses: SumResult = ZERO_COUNT,
    /** Root or presolve LP engine invocations. */
    val rootPasses: SumResult = ZERO_COUNT,
    /** Pivots spent by standalone LP invocations. */
    val standalonePivots: SumResult = ZERO_COUNT,
    /** Deterministic work spent by standalone LP invocations. */
    val standaloneWorkOps: SumResult = ZERO_COUNT,
    /** Pivots spent by component LP invocations. */
    val componentPivots: SumResult = ZERO_COUNT,
    /** Deterministic work spent by component LP invocations. */
    val componentWorkOps: SumResult = ZERO_COUNT,
    /** Pivots spent by root or presolve LP invocations. */
    val rootPivots: SumResult = ZERO_COUNT,
    /** Deterministic work spent by root or presolve LP invocations. */
    val rootWorkOps: SumResult = ZERO_COUNT,
    /** Node LP-bounding passes that built and solved a relaxation; the denominator for prune, fix and pivot rates. */
    val solves: SumResult = ZERO_COUNT,
    /** Nodes pruned by the LP-relaxation bound: infeasible relaxation or bound ≥ incumbent.
     *  Split into [infeasible] (relaxation infeasible) and the remainder (bound dominated). */
    val pruned: SumResult = ZERO_COUNT,
    /** Subset of [pruned] where the relaxation itself was infeasible (a feasibility filter, not a
     *  bound); `pruned − infeasible` is the bound-dominated count. */
    val infeasible: SumResult = ZERO_COUNT,
    /** Root-node LP relaxation objective (the live dual bound at decision level 0), or NaN when the
     *  LP never solved at the root. Against the final objective this is the integrality gap. */
    val rootBound: Double = Double.NaN,
    /** Wall time (ms) spent inside LP bounding. */
    val ms: Long = 0L,
    /** Domain reductions applied by LP reduced-cost fixing. */
    val fixed: SumResult = ZERO_COUNT,
    /** Total simplex pivots across all node LP solves. */
    val pivots: SumResult = ZERO_COUNT,
    /**
     * Total deterministic LP work (floating-point operations) across all node LP solves.
     *
     * Unlike [pivots] this reflects what each pivot cost: a dense basis, a long eta chain and a
     * refactorization all charge more than a cheap sparse step. Reproducible run to run, so a budget
     * keyed on it behaves the same on a loaded machine as on an idle one.
     */
    val workOps: SumResult = ZERO_COUNT,
    /**
     * Deterministic node-LP work outside the simplex, on the [workOps] scale: relaxation builds, solver setup,
     * exact certification, reduced-cost fixing and scoped bound edits. [workOps] plus this is what a node LP costs.
     */
    val overheadOps: SumResult = ZERO_COUNT,
    /** Max sparse-LU fill ratio `(nnz L+U)/nnz B` over all factorizations; >1 = fill-in growth. */
    val luMaxFill: MaxResult = NO_MAX,
    /** Max sparse-LU density `(nnz L+U)/m²`; approaching 1.0 means the LU filled in to effectively dense. */
    val luMaxDensity: MaxResult = NO_MAX,
    /** Largest basis dimension `m` seen across all node LP solves, independent of [luMaxDensity]. */
    val luMaxDim: MaxResult = NO_MAX,
    /** LP cuts added by separators. */
    val cuts: SumResult = ZERO_COUNT,
    /** Fresh cuts generated by separators. */
    val cutCandidates: SumResult = ZERO_COUNT,
    /** Cuts selected into a relaxation build. */
    val cutSelected: SumResult = ZERO_COUNT,
    /** Largest number of cuts simultaneously active in a relaxation. */
    val cutActive: MaxResult = NO_MAX,
    /** Root domain reductions applied by reduced-cost fixing. */
    val rootReducedCostFixes: SumResult = ZERO_COUNT,
    /** Non-chronological backjumps driven by an LP infeasibility (Farkas) certificate. */
    val backjumps: SumResult = ZERO_COUNT,
    /** Node LP solves that started from a prior basis instead of the slack cold start — the warm-start
     *  hit rate. A warm basis saves pivots but not the factorization; [refactorizations] is that cost. */
    val seeded: SumResult = ZERO_COUNT,
    /** Sparse LU factorizations built across all node LP solves, for any reason. */
    val refactorizations: SumResult = ZERO_COUNT,
    /** Persistent solves that considered a warm basis. */
    val warmStartAttempts: SumResult = ZERO_COUNT,
    /** Persistent solves that retained a warm basis. */
    val warmStartHits: SumResult = ZERO_COUNT,
    /** Refactorizations from a cold slack basis. */
    val initialRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations needed after accepting a warm basis. */
    val warmStartRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations recovering a singular basis or update. */
    val singularRecoveryRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations after the eta-update chain limit. */
    val updateLimitRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations requested by the basis backend. */
    val backendRequestedRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations restoring unenforced gated rows. */
    val reconcileRecoveryRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations retrying a near-tolerance infeasibility candidate. */
    val numericalRecoveryRefactorizations: SumResult = ZERO_COUNT,
    /** Refactorizations during primal simplex. */
    val primalRefactorizations: SumResult = ZERO_COUNT,
    /** Whether root and node LP work spent the LP work allowance (`LpPlan.lpWorkBudgetFraction`),
     *  after which optional node LP work stops. */
    val workAllowanceSpent: Boolean = false,
    /** Whether the node LP was ever demoted to its floor budget, by the cumulative allowance or the
     *  per-node ratio; [workAllowanceSpent] records only the former. */
    val demoted: Boolean = false,
    /** Certified LP solves whose model decomposed into column components. */
    val componentSplits: SumResult = ZERO_COUNT,
    /** Largest component count any one decomposed solve produced; 0 when none decomposed. */
    val componentBlocks: MaxResult = NO_MAX,
    /** Certified solves whose exact integer certificate was produced. */
    val certified: SumResult = ZERO_COUNT,
    /** Declines because the model carries a real coefficient, which the integer certifier refuses by design. */
    val certifyDeclinedContinuous: SumResult = ZERO_COUNT,
    /** Declines for an arithmetic reason on an integer model: overflow, an out-of-range multiplier, or a
     *  negative reduced cost on an unbounded column. */
    val certifyDeclinedNumeric: SumResult = ZERO_COUNT,
    /** Solves that reached the rational decider — the slow lane every decline falls into. */
    val rationalFallbacks: SumResult = ZERO_COUNT,
    /** Largest row count seen at a certified solve. */
    val certifyMaxRows: MaxResult = NO_MAX,
    /** Farkas certificates produced by rational reconstruction of the float ray. */
    val farkasReconstructed: SumResult = ZERO_COUNT,
    /** Farkas certificates produced by rational basis verification. */
    val farkasExactBasis: SumResult = ZERO_COUNT,
    /** Farkas certificates produced by rounding the float ray. */
    val farkasRounded: SumResult = ZERO_COUNT,
    /** Dual-unbounded terminations no route could certify. */
    val farkasNone: SumResult = ZERO_COUNT,
    /** Per-route attempts of the integer dual certifier. */
    val integerCertify: LpCertifierStats = LpCertifierStats(),
    /** Per-route attempts of the safe float objective certifier. */
    val safeObjectiveLowerBound: LpCertifierStats = LpCertifierStats(),
    /** Per-route attempts of the exact basis feasibility certifier. */
    val exactBasisFeasible: LpCertifierStats = LpCertifierStats(),
    /** Complete rational basis verification work and resource exits. */
    val basisVerification: LpBasisVerificationStats = LpBasisVerificationStats(),
    /** Exact continuation invocation totals. */
    val continuation: LpContinuationStats = LpContinuationStats(),
    /** Per-route attempts of the exact Farkas certifier. */
    val exactFarkasRay: LpCertifierStats = LpCertifierStats(),
    /** Per-route attempts of the exact primal-point certifier. */
    val exactPointFeasible: LpCertifierStats = LpCertifierStats(),
    /** Per-route attempts of the rational fallback decider. */
    val rationalOutcome: LpCertifierStats = LpCertifierStats(),
    /** Continuous-model exact-input rationalization attempts. */
    val exactInputAttempts: SumResult = ZERO_COUNT,
    /** Exact-input rationalizations rejected before certification. */
    val exactInputRejections: SumResult = ZERO_COUNT,
    /**
     * Basis factorizations across all node LP solves that came back singular. Each goes to basis repair,
     * and a warm basis that stays singular falls back to the slack start, so [seeded] overcounts retained
     * warm bases.
     */
    val singularRefactorizations: SumResult = ZERO_COUNT,
    /** Node LP pivots abandoned because the pivot element was numerically too small. A scaled solve
     *  retries once unscaled; otherwise the bail loses the solve. */
    val smallPivotBails: SumResult = ZERO_COUNT,
    /** Smallest structural `|a_ij|` in the root relaxation, or NaN when never measured. With
     *  [rootMatrixMaxValue] this is what a scaling decision is made on. */
    val rootMatrixMinValue: Double = Double.NaN,
    /** Largest structural `|a_ij|` in the root relaxation, or NaN when never measured. */
    val rootMatrixMaxValue: Double = Double.NaN,
    /** Worst within-row `max/min` magnitude in the root relaxation, or NaN when never measured. The
     *  part of the spread that row scaling could absorb, as against a uniform rescale. */
    val rootRowRatio: Double = Double.NaN,
    /** Complete standalone-engine telemetry. */
    val standaloneRoute: LpRouteSolveStats = LpRouteSolveStats(),
    /** Complete decomposed-component engine telemetry. */
    val componentRoute: LpRouteSolveStats = LpRouteSolveStats(),
    /** Complete root and presolve engine telemetry. */
    val rootRoute: LpRouteSolveStats = LpRouteSolveStats(),
    /** Inclusive phase timings and outcomes, keyed by engine phase and consumer route. */
    val phases: Map<String, LpPhaseStats> = emptyMap(),
) {
    internal var scheduling: LpSchedulingStats = LpSchedulingStats.Empty
        private set

    internal fun withPhases(phases: Map<String, LpPhaseStats>): LpStats =
        copy(phases = phases).also { it.scheduling = scheduling }

    internal fun recordScheduling(stats: LpSchedulingStats) {
        scheduling = stats
    }

    /** Combine two workers' LP stats: counts and wall time add, maxima take the larger, and the root bound
     *  keeps the larger finite reading. */
    fun mergedWith(o: LpStats): LpStats = LpStats(
        phases = mergePhaseStats(phases, o.phases),
        nodePasses = nodePasses + o.nodePasses,
        standalonePasses = standalonePasses + o.standalonePasses,
        componentPasses = componentPasses + o.componentPasses,
        rootPasses = rootPasses + o.rootPasses,
        standalonePivots = standalonePivots + o.standalonePivots,
        standaloneWorkOps = standaloneWorkOps + o.standaloneWorkOps,
        componentPivots = componentPivots + o.componentPivots,
        componentWorkOps = componentWorkOps + o.componentWorkOps,
        rootPivots = rootPivots + o.rootPivots,
        rootWorkOps = rootWorkOps + o.rootWorkOps,
        standaloneRoute = standaloneRoute.mergedWith(o.standaloneRoute),
        componentRoute = componentRoute.mergedWith(o.componentRoute),
        rootRoute = rootRoute.mergedWith(o.rootRoute),
        solves = solves + o.solves,
        pruned = pruned + o.pruned,
        infeasible = infeasible + o.infeasible,
        rootBound = naNDeferring(rootBound, o.rootBound, ::maxOf),
        ms = ms + o.ms,
        fixed = fixed + o.fixed,
        pivots = pivots + o.pivots,
        workOps = workOps + o.workOps,
        overheadOps = overheadOps + o.overheadOps,
        luMaxFill = MaxResult(maxOf(luMaxFill.max, o.luMaxFill.max)),
        luMaxDensity = MaxResult(maxOf(luMaxDensity.max, o.luMaxDensity.max)),
        luMaxDim = MaxResult(maxOf(luMaxDim.max, o.luMaxDim.max)),
        cuts = cuts + o.cuts,
        cutCandidates = cutCandidates + o.cutCandidates,
        cutSelected = cutSelected + o.cutSelected,
        cutActive = MaxResult(maxOf(cutActive.max, o.cutActive.max)),
        rootReducedCostFixes = rootReducedCostFixes + o.rootReducedCostFixes,
        backjumps = backjumps + o.backjumps,
        seeded = seeded + o.seeded,
        refactorizations = refactorizations + o.refactorizations,
        warmStartAttempts = warmStartAttempts + o.warmStartAttempts,
        warmStartHits = warmStartHits + o.warmStartHits,
        initialRefactorizations = initialRefactorizations + o.initialRefactorizations,
        warmStartRefactorizations = warmStartRefactorizations + o.warmStartRefactorizations,
        singularRecoveryRefactorizations = singularRecoveryRefactorizations + o.singularRecoveryRefactorizations,
        updateLimitRefactorizations = updateLimitRefactorizations + o.updateLimitRefactorizations,
        backendRequestedRefactorizations = backendRequestedRefactorizations + o.backendRequestedRefactorizations,
        reconcileRecoveryRefactorizations = reconcileRecoveryRefactorizations + o.reconcileRecoveryRefactorizations,
        numericalRecoveryRefactorizations = numericalRecoveryRefactorizations + o.numericalRecoveryRefactorizations,
        primalRefactorizations = primalRefactorizations + o.primalRefactorizations,
        workAllowanceSpent = workAllowanceSpent || o.workAllowanceSpent,
        demoted = demoted || o.demoted,
        componentSplits = componentSplits + o.componentSplits,
        componentBlocks = MaxResult(maxOf(componentBlocks.max, o.componentBlocks.max)),
        singularRefactorizations = singularRefactorizations + o.singularRefactorizations,
        smallPivotBails = smallPivotBails + o.smallPivotBails,
        rootMatrixMinValue = naNDeferring(rootMatrixMinValue, o.rootMatrixMinValue, ::minOf),
        rootMatrixMaxValue = naNDeferring(rootMatrixMaxValue, o.rootMatrixMaxValue, ::maxOf),
        rootRowRatio = naNDeferring(rootRowRatio, o.rootRowRatio, ::maxOf),
        certified = certified + o.certified,
        certifyDeclinedContinuous = certifyDeclinedContinuous + o.certifyDeclinedContinuous,
        certifyDeclinedNumeric = certifyDeclinedNumeric + o.certifyDeclinedNumeric,
        rationalFallbacks = rationalFallbacks + o.rationalFallbacks,
        certifyMaxRows = MaxResult(maxOf(certifyMaxRows.max, o.certifyMaxRows.max)),
        farkasReconstructed = farkasReconstructed + o.farkasReconstructed,
        farkasExactBasis = farkasExactBasis + o.farkasExactBasis,
        farkasRounded = farkasRounded + o.farkasRounded,
        farkasNone = farkasNone + o.farkasNone,
        integerCertify = integerCertify.mergedWith(o.integerCertify),
        safeObjectiveLowerBound = safeObjectiveLowerBound.mergedWith(o.safeObjectiveLowerBound),
        exactBasisFeasible = exactBasisFeasible.mergedWith(o.exactBasisFeasible),
        basisVerification = basisVerification.mergedWith(o.basisVerification),
        continuation = continuation.mergedWith(o.continuation),
        exactFarkasRay = exactFarkasRay.mergedWith(o.exactFarkasRay),
        exactPointFeasible = exactPointFeasible.mergedWith(o.exactPointFeasible),
        rationalOutcome = rationalOutcome.mergedWith(o.rationalOutcome),
        exactInputAttempts = exactInputAttempts + o.exactInputAttempts,
        exactInputRejections = exactInputRejections + o.exactInputRejections,
    ).also { it.scheduling = scheduling.mergedWith(o.scheduling) }
}

internal enum class CheckedVariableCommit(val label: String) {
    Changed("VARIABLE_COMMIT_CHANGED"),
    Withheld("VARIABLE_COMMIT_WITHHELD"),
}

internal class LpSchedulingStats(
    val changed: Long,
    val withheld: Long,
    val standalonePointWork: Long,
) {
    val hasVariableCommit: Boolean get() = changed > 0L || withheld > 0L

    fun mergedWith(other: LpSchedulingStats): LpSchedulingStats = when {
        this === Empty -> other
        other === Empty -> this
        else -> LpSchedulingStats(changed + other.changed, withheld + other.withheld,
            standalonePointWork + other.standalonePointWork)
    }

    companion object {
        val Empty = LpSchedulingStats(0, 0, 0)
    }
}

internal fun LpStats.hasActivity(): Boolean =
    nodePasses.sum + standalonePasses.sum + componentPasses.sum + rootPasses.sum > 0.0
