package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit

/**
 * A trailed decision shared at one level of a [SearchSession]. Components interpret the decisions
 * they own, so a theory can follow Boolean branches without depending on finite domains.
 */
sealed interface SearchDecision {
    /** Assert the encoded Boolean [literal]. */
    data class Bool(val literal: Int) : SearchDecision

    /** Restrict source integer [variable] to values at or below [upper]. */
    data class IntAtMost(val variable: Int, val upper: Long) : SearchDecision

    /** Restrict source integer [variable] to values at or above [lower]. */
    data class IntAtLeast(val variable: Int, val lower: Long) : SearchDecision

    /** Fix source integer [variable] to [value]. */
    data class IntEqual(val variable: Int, val value: Long) : SearchDecision

    /** A theory-owned split or assertion whose representation is opaque to the shared engine. */
    data class Theory(
        /** Theory-local assertion payload. */
        val decision: SearchTheoryDecision,
    ) : SearchDecision
}

/** A typed theory-local assertion carried by [SearchDecision.Theory]. */
interface SearchTheoryDecision

/** A clause-form explanation that can enter the shared learned-clause database. */
data class SearchExplanation(
    /** The clause implied by the component. */
    val literals: IntArray,
)

/** One component's result while the shared session advances. */
sealed interface ComponentResult {
    /** The component made no terminal deduction. */
    data object Consistent : ComponentResult

    /** Without an [explanation] the engine must backtrack chronologically and cannot learn a clause. */
    data class Conflict(val explanation: SearchExplanation? = null) : ComponentResult

    /** The component cannot complete an exact check under the active limits. */
    data object Indeterminate : ComponentResult
}

/** Complete-check result contributed by one component at a candidate leaf. */
sealed interface ComponentCheck {
    /** The component accepts the leaf. */
    data object Feasible : ComponentCheck

    /** A leaf refutation can enter shared learning only with an [explanation]. */
    data class Infeasible(val explanation: SearchExplanation? = null) : ComponentCheck

    /** The component cannot decide the leaf exactly. */
    data object Indeterminate : ComponentCheck

    /** The component retains an unfinished check of this leaf for the next slice. */
    data object Paused : ComponentCheck
}

// The check result of a component whose last action at the leaf was a propagation or a lemma.
@InternalKlauseApi
fun ComponentResult.toCheck(): ComponentCheck = when (this) {
    ComponentResult.Consistent -> ComponentCheck.Feasible
    is ComponentResult.Conflict -> ComponentCheck.Infeasible(explanation)
    ComponentResult.Indeterminate -> ComponentCheck.Indeterminate
}

/**
 * The common incremental lifecycle for finite and arithmetic participants in [SearchSession].
 *
 * Components receive every shared decision and every retraction. They may retain theory-local or
 * finite-domain state. Only a [SearchExplanation] may enter the engine's learned-clause database;
 * an unexplained conflict remains usable for chronological backtracking but is never learned.
 * Participation does not imply mathematical completeness. An incomplete residual check returns
 * [ComponentCheck.Indeterminate], so traversal cannot turn undecided leaves into source exhaustion.
 */
interface SearchComponent {
    /** Called once after the session has constructed its post-build root. */
    fun initialize(context: SearchContext): ComponentResult = ComponentResult.Consistent

    /** Assert one shared decision at the current decision level. */
    fun assert(decision: SearchDecision, context: SearchContext): ComponentResult = ComponentResult.Consistent

    /** Restore this component to [decisionLevel]. */
    fun retract(decisionLevel: Int) {}

    /** Run any work made pending by assertions or peer deductions. */
    fun propagate(context: SearchContext): ComponentResult = ComponentResult.Consistent

    /** Decide the component's residual at a candidate leaf. */
    fun check(context: SearchContext): ComponentCheck = ComponentCheck.Feasible

    /** Called after the shared engine has returned every component to its root level. */
    fun onRestart(context: SearchContext) {}

    /**
     * Whether this component keeps its own conflict explanations in a database it propagates from, so the
     * shared engine does not retain a second copy. Independent of
     * [SearchConflictResolver.prefersNativeConflictAnalysis]. Consequences the shared analyzer derives are
     * always retained by the engine.
     */
    val retainsOwnExplanations: Boolean get() = false

    /**
     * Clause-form reason for a Boolean consequence this component published without one, or null when
     * it cannot name one. Asked only during conflict analysis. The clause must contain [literal] and hold
     * under the root problem.
     */
    fun reasonFor(literal: Int): SearchExplanation? = null

    /** Add this component's values to the shared complete model. */
    fun contributeModel(model: SearchModel, context: SearchContext) {}
}

/**
 * A component that can supply a complete, trailed split for the shared search engine. The session owns
 * levels, propagation scheduling, retraction, cancellation and model assembly. Traversal-only extensions
 * use [SearchBranchProposal] instead.
 */
interface SearchBrancher : SearchComponent {
    /**
     * Return the next exhaustive alternatives, or `null` when this component has no residual
     * search state. Alternatives must be mutually exclusive and cover the residual component state.
     */
    fun nextBranch(context: SearchContext): List<SearchDecision>?
}

@InternalKlauseApi
interface PreparingSearchComponent : SearchComponent {
    fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?>
}

// A search component whose native arithmetic or theory work counts toward backtrack slice budgets.
@InternalKlauseApi
interface MeteredSearchComponent : SearchComponent {
    val nativeWork: Long
}

// These components observe changes through shared state and peer callbacks. Their assertion callback
// is a no-op, but they still participate in initialization, propagation and leaf checks.
@InternalKlauseApi
interface NonAssertingComponent

/** A component that can exclude the model it contributed after the caller consumes it. */
interface SearchModelBlocker : SearchComponent {
    /** Post a permanent root-level exclusion for the current model. */
    fun blockModel(model: AssembledSearchModel, context: SearchContext): ComponentResult
}

/** A component that retains a native conflict analyzer and can resume from its learned assertion. */
interface SearchConflictResolver : SearchComponent {
    /** Whether this conflict should use native analysis before shared Boolean first-UIP analysis. */
    val prefersNativeConflictAnalysis: Boolean get() = true

    /** Analyse the most recent native conflict. */
    fun resolveConflict(context: SearchContext): SearchConflictResolution
}

/** Typed result of component-owned conflict analysis. */
sealed interface SearchConflictResolution {
    /** The shared engine should use ordinary chronological backtracking. */
    data object Chronological : SearchConflictResolution

    /** The engine should apply an asserting learned consequence. */
    data class Backjump(
        /** The full learned consequence and its canonical backjump metadata. */
        val conflict: SearchLearnedConflict,
    ) : SearchConflictResolution

    /** The analyzer proved a root contradiction. */
    data object Exhausted : SearchConflictResolution
}

/** A component-owned learned consequence applied by the shared CDCL traversal. */
interface SearchLearnedConflict {
    /** Shared decision level where the consequence becomes asserting. */
    val decisionLevel: Int

    /**
     * Whether the consequence is unit at [decisionLevel]. The traversal retracts only for an asserting
     * consequence; any other falls back to chronological backtracking from the level it refuted.
     */
    val asserting: Boolean

    /** Literal block distance of the consequence. */
    val lbd: Int

    /** Literal metadata for learned-conflict activity and telemetry; non-literal constraint kinds may expose none. */
    val guardLiterals: IntArray

    /** Decision levels participating in the analysis, for assumption-core accounting. */
    val decisionLevels: IntArray

    /** Assert and import this consequence after the runner retracts to [decisionLevel]. */
    fun apply(session: SearchSession): SearchLearnedConflictResult
}

// Only shared propagation remains: native registration and consequence publication have completed.
@InternalKlauseApi
interface SearchPendingLearnedPropagation {
    val propagationPending: Boolean
    fun continuePropagation(session: SearchSession): ComponentResult
}

/** Result of applying a [SearchLearnedConflict]. */
sealed interface SearchLearnedConflictResult {
    /** The consequence was asserted and propagated. */
    data object Resume : SearchLearnedConflictResult

    /** Propagation refuted [SearchLearnedConflict.decisionLevel] and yielded another learned consequence. */
    data class Backjump(
        /** The next consequence in the bounded cascade. */
        val conflict: SearchLearnedConflict,
    ) : SearchLearnedConflictResult

    /** The root is contradictory. */
    data object Exhausted : SearchLearnedConflictResult

    /** Propagation refuted [SearchLearnedConflict.decisionLevel]; the traversal backtracks chronologically below it. */
    data object Chronological : SearchLearnedConflictResult

    /** Exact propagation could not complete. */
    data object Indeterminate : SearchLearnedConflictResult
}

/**
 * Bound on the clause database a [SearchSession] has learned.
 *
 * A learned clause is implied by the root problem, so forgetting one only weakens propagation. The cap
 * is off by default.
 */
data class SearchLearnedDbParams(
    /** Retained clause cap applied at a restart boundary, or null to retain every learned clause. */
    val maxClauses: Int? = null,
    /** Clauses whose literal block distance is at most this are retained regardless of the cap. */
    val glueLbd: Int = 2,
    /** Maximum charged preparation and publication work for one reclamation attempt. */
    val reclamationWork: Long = 65_536L,
    /** Maximum modeled scratch bytes retained by one reclamation attempt. */
    val reclamationScratchBytes: Long = 1_048_576L,
) {
    init {
        require(maxClauses == null || maxClauses >= 0) { "learned clause cap must not be negative" }
        require(glueLbd >= 0) { "glue threshold must not be negative" }
        require(reclamationWork >= 0L && reclamationScratchBytes >= 0L)
    }
}

/** Limits and restart policy for one invocation of [SearchSession.solve]. */
data class SearchSolveParams(
    /** Maximum shared decisions across all restart runs. */
    val maxDecisions: Long = Long.MAX_VALUE,
    /** Schedule used by the shared engine after decision boundaries. */
    val restart: SearchRestartPolicy = SearchRestart.Never,
) {
    init {
        require(maxDecisions >= 0) { "maximum decisions must not be negative" }
    }
}

/** Shared state exposed to components without exposing finite CP domains. */
interface SearchContext {
    /** Execution controls; custom contexts can inject deadline, accounting and stop diagnostics. */
    val executionControls: SearchExecutionControls
        get() = SearchExecutionControlAdapter(com.eignex.klause.util.ExecutionControl(::cancelled))

    /** Current shared decision level. */
    val decisionLevel: Int

    /** Current value of Boolean variable [variable], or null when it is not assigned. */
    fun boolValue(variable: Int): Boolean?

    /** Tightest lower bound published for [variable], or null when no component has published one. */
    fun intLowerBound(variable: Int): Long?

    /** Tightest upper bound published for [variable], or null when no component has published one. */
    fun intUpperBound(variable: Int): Long?

    /** Antecedents of the current lower bound, or [SearchAtomPremise.Unavailable] when it has no proof. */
    fun intLowerBoundPremise(variable: Int): SearchAtomPremise = SearchAtomPremise.Unavailable

    /** Antecedents of the current upper bound, with the same trail lifetime as its value. */
    fun intUpperBoundPremise(variable: Int): SearchAtomPremise = SearchAtomPremise.Unavailable

    /**
     * Assert a Boolean consequence at the current shared level. [explanation] is retained for conflict
     * analysis and clause learning.
     */
    fun imply(literal: Int, explanation: SearchExplanation): ComponentResult

    /**
     * Publish a Boolean consequence whose explanation remains owned by the producing component, which
     * supplies it on demand through [SearchComponent.reasonFor].
     */
    fun publish(literal: Int): ComponentResult

    /** Publish a non-Boolean consequence, such as a CP bound tightening, to peer components. */
    fun publish(decision: SearchDecision): ComponentResult

    /** Publish an integer consequence with immutable source antecedents proved by its producer. */
    fun publish(decision: SearchDecision, premise: SearchAtomPremise): ComponentResult = publish(decision)

    /**
     * Name immutable, exclusive and exhaustive theory payloads in this session's source scope.
     *
     * The caller proves complementarity and supplies immutable payloads with stable equality/hash.
     * Payload source ids must belong to the session's immutable model. Returns null for unsupported
     * registration, incompatible existing meaning or resource exhaustion. Equal payload pairs reuse names
     * across retract/restart.
     */
    fun registerAtom(positive: SearchTheoryDecision, negative: SearchTheoryDecision): SearchTheoryAtom? = null

    /**
     * Allocate a fresh auxiliary Boolean variable id in this session's namespace, or return null when
     * dynamic allocation is unavailable or the registry limit is reached.
     */
    fun allocateBoolean(): Int? = null

    /**
     * Add a permanent, root-valid clause lemma to the shared search session.
     *
     * Permanent lemmas survive clause-database reductions, immediately participate in unit propagation
     * and conflict detection, and any unassigned literal of an unsatisfied permanent lemma is decided
     * before a candidate leaf is accepted.
     */
    fun addLemma(lemma: SearchExplanation): ComponentResult = ComponentResult.Indeterminate

    /**
     * Notify the session that dynamic component state changed and requires another propagation and
     * leaf-validation pass before the current state can be accepted.
     */
    fun requestPropagation() {}

    /** Boolean name of a source Boolean or a registered assertion owned by this session. */
    fun atomLiteral(decision: SearchDecision): Int? = (decision as? SearchDecision.Bool)?.literal

    /** Consume one complete component check from the solve-wide allowance. */
    fun consumeCheck(): Boolean

    /** True when the solve-wide cancellation token has fired. */
    fun cancelled(): Boolean

    /**
     * Ask the run to poll its cancellation token before it commits the branch being chosen. A brancher
     * that saw the deadline while probing calls this so committing the branch does not run another
     * fixpoint past the deadline.
     */
    fun requestCancellationPoll()
}

// The value of [literal], or null while its variable is unassigned.
@InternalKlauseApi
fun SearchContext.litTruth(literal: Int): Boolean? =
    boolValue(literal ushr 1)?.let { it == Lit.isPositive(literal) }

private fun Boolean?.rawTruth(): Int = when (this) {
    true -> 1
    false -> 0
    null -> -1
}

@InternalKlauseApi
fun SearchContext.rawBoolValue(variable: Int): Int =
    if (this is SearchSession) trail.rawBoolValue(variable) else boolValue(variable).rawTruth()

@InternalKlauseApi
fun SearchContext.rawLiteralTruth(literal: Int): Int =
    if (this is SearchSession) trail.literalTruth(literal) else litTruth(literal).rawTruth()
