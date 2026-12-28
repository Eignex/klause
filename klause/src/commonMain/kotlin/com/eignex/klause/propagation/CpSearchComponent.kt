package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.AtomPremiseVisit
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchConflictResolution
import com.eignex.klause.solver.search.SearchConflictResolver
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntegerBound
import com.eignex.klause.solver.search.SearchLearnedConflict
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.SearchModelBlocker
import com.eignex.klause.solver.search.SearchModelKey
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchTheoryDecision
import com.eignex.klause.solver.search.atomPremiseVisit
import com.eignex.klause.solver.search.canExplainAtoms
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.stats.ConflictAnalysisStatsSink
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

/**
 * The finite-domain participant in a shared search session.
 *
 * [PropagationSession] owns CP domains and conflict analysis. This adapter aligns its decision levels
 * with the shared trail and supplies CP's specialized learned constraints without exposing domains
 * to theory components.
 */
class CpSearchComponent(
    /** Native finite-domain propagation state. */
    val session: PropagationSession,
    /** Source id for each CP-local integer column; `null` keeps the ordinary identity mapping. */
    sourceIntIds: IntArray? = null,
    // Typed CP split policy; the shared runner owns applying and retracting its returned decisions.
    private val branching: CpBranching = CpBranching.Middle,
) : SearchBrancher,
    SearchModelBlocker,
    SearchConflictResolver {
    private val sourceIntIds = sourceIntIds?.copyOf()
    private val cpIntBySource = this.sourceIntIds?.let { ids ->
        IntArray((ids.maxOrNull() ?: -1) + 1) { -1 }.also { map ->
            for (local in ids.indices) map[ids[local]] = local
        }
    }
    private var sharedRootLevel = 0
    private var analysisSharedLevel = 0
    private val nativeLevelBySharedLevel = IntArrayList().apply { add(0) }
    private var lastResult: PropagationResult? = null
    private var lastUnusableRow: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow? = null
    internal val lastConflict: PropagationResult.Unsat? get() = lastResult as? PropagationResult.Unsat
    internal var propagationObserver: ((PropagationResult.Implied) -> Unit)? = null
    internal var propagationCountObserver: ((Int) -> Unit)? = null
    internal var cascadeConflictObserver: ((PropagationResult.Unsat) -> Unit)? = null
    private var sharedContext: com.eignex.klause.solver.search.SearchContext? = null
    internal fun releaseRetainedState() {
        sharedContext = null
        lastResult = null
        lastUnusableRow = null
        propagationObserver = null
        propagationCountObserver = null
        cascadeConflictObserver = null
        session.releaseRetainedState()
    }
    private var sourceChecks = session.projection.selection?.originalChecks
    private var enforcingPeers: Set<Int> = emptySet()

    internal fun useEnforcingPeers(factorIds: Set<Int>) {
        check(sharedContext == null)
        enforcingPeers = factorIds
        if (sourceChecks == null || factorIds.isEmpty()) return
        val selection = session.projection.selection ?: return
        sourceChecks = SelectedProjectionChecks(selection, factorIds)
    }

    internal var conflictStats: ConflictAnalysisStatsSink? = null

    private val singleComponent: Boolean
        get() = (sharedContext as? SearchSession)?.hasPeerComponents == false

    override val prefersNativeConflictAnalysis: Boolean
        get() = session.problem.numIntVars == 0 || singleComponent || when (val learned = lastConflict?.learnedClause) {
            is ConflictAnalyzer.AnalysisResult.LearnedPb -> usableMixedPb(learned)
            is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> usableIntegerRow(learned)
            else -> false
        }

    private fun usableIntegerRow(learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow): Boolean {
        val unusable = integerRowUnusable(learned) ?: return true
        // Native and mapped resolution can both consult one row.
        if (learned !== lastUnusableRow) {
            lastUnusableRow = learned
            session.explanationState.integerRowsUnusable++
            session.explanationState.integerRowsUnusableBy[unusable.ordinal]++
        }
        session.explanationState.arithmeticLearningTrace?.record("integer.decline.shared-assertion-or-premise")
        return false
    }

    private fun integerRowUnusable(learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow): IntegerRowUnusable? {
        try {
            val context = sharedContext as? SearchSession ?: return IntegerRowUnusable.SharedContext
            val nativeTarget = nativeTargetOf(learned)
            val state = session.explanationState
            val trail = state.integerLearningTrailAtLevel?.invoke(nativeTarget) ?: return IntegerRowUnusable.TargetTrail
            if (!learned.row.assertsAt(state, trail)) return IntegerRowUnusable.MappedAssertion
            if (!context.hasPeerPublications(this)) {
                return if (context.cancelled()) IntegerRowUnusable.Cancelled else null
            }
            for (guard in learned.row.guards) {
                val variable = Lit.variable(guard)
                val premise = if (variable < session.problem.numBoolVars) {
                    SearchAtomPremise.Asserted(SearchDecision.Bool(guard))
                } else {
                    val atom = state.atomIdOf(variable)
                    if (!Lit.isPositive(guard) || state.atoms.kind[atom] != AtomKind.EQ) {
                        return IntegerRowUnusable.GuardShape
                    }
                    val source = sourceIntId(state.atoms.intVar[atom])
                    val value = state.atoms.threshold[atom]
                    if (context.intLowerBound(source) != value || context.intUpperBound(source) != value) {
                        return IntegerRowUnusable.GuardShape
                    }
                    SearchAtomPremise.All(listOf(context.intLowerBoundPremise(source),
                        context.intUpperBoundPremise(source)))
                }
                if (!context.canExplainAtoms(premise)) {
                    return IntegerRowUnusable.GuardPremise
                }
            }
            for (index in learned.row.variables.indices) {
                if (context.cancelled()) return IntegerRowUnusable.Cancelled
                val variable = learned.row.variables[index]
                if (isBoolRowVar(variable)) {
                    val boolVar = rowBoolVar(variable)
                    if (!context.canAnalyze(boolVar)) return IntegerRowUnusable.BoundPremiseUnavailable
                    continue
                }
                val source = sourceIntId(variable)
                val premise = if (learned.row.coefficients[index] > BIG_ZERO) {
                    context.intLowerBoundPremise(source)
                } else {
                    context.intUpperBoundPremise(source)
                }
                boundPremiseUnusable(context.atomPremiseVisit(premise))?.let { return it }
            }
            return if (context.cancelled()) IntegerRowUnusable.Cancelled else null
        } catch (_: CheckedLongOverflowException) {
            return IntegerRowUnusable.Overflow
        } catch (_: FinitePropagationInterrupted) {
            session.explanationState.runCancelled = true
            return IntegerRowUnusable.Cancelled
        }
    }

    // Latest retained native level not above the backjump of [learned], or the shared root.
    private fun nativeTargetOf(learned: ConflictAnalyzer.AnalysisResult.LearnedConstraint): Int {
        for (level in minOf(nativeLevelBySharedLevel.size - 1, analysisSharedLevel - 1) downTo 0) {
            if (nativeLevelBySharedLevel[level] <= learned.backjumpLevel) return nativeLevelBySharedLevel[level]
        }
        return sharedRootLevel
    }

    private fun SearchSession.canAnalyze(variable: Int): Boolean = boolValue(variable) == null ||
        supportsNativeBooleanAnalysis(variable, this@CpSearchComponent, session.problem.numBoolVars)

    private fun boundPremiseUnusable(visit: AtomPremiseVisit): IntegerRowUnusable? = when (visit) {
        AtomPremiseVisit.Complete -> null
        AtomPremiseVisit.Limit -> IntegerRowUnusable.BoundPremiseLimit
        AtomPremiseVisit.Unavailable -> IntegerRowUnusable.BoundPremiseUnavailable
        AtomPremiseVisit.Uncited -> IntegerRowUnusable.BoundPremiseUncited
        AtomPremiseVisit.ReplayOwner -> IntegerRowUnusable.BoundPremiseReplayOwner
        AtomPremiseVisit.ReplayOrder -> IntegerRowUnusable.BoundPremiseReplayOrder
        AtomPremiseVisit.ReplayHistory -> IntegerRowUnusable.BoundPremiseReplayHistory
        AtomPremiseVisit.ReplayBuild -> IntegerRowUnusable.BoundPremiseReplayBuild
        AtomPremiseVisit.Cancelled -> IntegerRowUnusable.Cancelled
    }

    private fun usableMixedPb(learned: ConflictAnalyzer.AnalysisResult.LearnedPb): Boolean {
        val usable = checkMixedPb(learned)
        if (!usable) session.explanationState.arithmeticLearningTrace?.record("pb.decline.shared-assertion-or-premise")
        return usable
    }

    private fun checkMixedPb(learned: ConflictAnalyzer.AnalysisResult.LearnedPb): Boolean {
        val context = sharedContext as? SearchSession ?: return false
        val nativeTarget = nativeTargetOf(learned)
        val state = session.explanationState
        val compact = learned.compactWeights
        if (compact != null) {
            var available = 0L
            var maxFree = 0L
            for (i in learned.literals.indices) {
                if (context.cancelled()) return false
                val literal = learned.literals[i]
                val variable = Lit.variable(literal)
                if (!context.canAnalyze(variable)) return false
                val freed = !state.boolAssignedAt(variable) || state.booleanReasons.levelAt(variable) > nativeTarget
                val w = compact[i]
                if (freed || state.boolValueAt(variable) == Lit.isPositive(literal)) available += w
                if (freed && w > maxFree) maxFree = w
            }
            val slack = available - learned.compactDegree
            return slack < 0L || maxFree > slack
        }
        val exactWeights = learned.weights
        var available = BIG_ZERO
        var maxFree = BIG_ZERO
        for (i in learned.literals.indices) {
            if (context.cancelled()) return false
            val literal = learned.literals[i]
            val variable = Lit.variable(literal)
            if (!context.canAnalyze(variable)) return false
            val freed = !state.boolAssignedAt(variable) || state.booleanReasons.levelAt(variable) > nativeTarget
            if (freed || state.boolValueAt(variable) == Lit.isPositive(literal)) available += exactWeights[i]
            if (freed) maxFree = maxOf(maxFree, exactWeights[i])
        }
        val slack = available - learned.degree
        return slack < BIG_ZERO || maxFree > slack
    }

    /** Align shared decision level zero with CP's post-seed root. */
    fun rebase() {
        sharedRootLevel = session.decisionLevel
        nativeLevelBySharedLevel.clear()
        nativeLevelBySharedLevel.add(sharedRootLevel)
    }

    override fun initialize(context: com.eignex.klause.solver.search.SearchContext): ComponentResult =
        session.withCancellation(context.executionControls.cancellation) {
            session.explanationState.finiteWork.begin()
            try {
                initializeFacts(context)
            } catch (_: FinitePropagationInterrupted) {
                session.explanationState.runCancelled = true
                ComponentResult.Indeterminate
            }
        }

    private fun initializeFacts(context: com.eignex.klause.solver.search.SearchContext): ComponentResult {
        sharedContext = context
        if (session.fixpointCancelled) return ComponentResult.Indeterminate
        if (session.isUnsatAtRoot) return ComponentResult.Conflict()
        for (variable in 0 until session.problem.numBoolVars) {
            checkPublication()
            val value = session.boolValue(variable) ?: continue
            val publication = context.publish(Lit.make(variable, value))
            if (publication !is ComponentResult.Consistent) return publication
        }
        val premises = CpPublicationPremises(this, context, sharedRootLevel)
        for (variable in 0 until session.problem.numIntVars) {
            checkPublication()
            val domain = session.intDomain(variable)
            val lowerPremise = premises.bound(variable, upper = false)
            checkCompleteFixpoint()
            val lower = context.publish(
                SearchDecision.IntAtLeast(sourceIntId(variable), domain.min),
                lowerPremise,
            )
            if (lower !is ComponentResult.Consistent) return lower
            checkPublication()
            val upperPremise = premises.bound(variable, upper = true)
            checkCompleteFixpoint()
            val upper = context.publish(
                SearchDecision.IntAtMost(sourceIntId(variable), domain.max),
                upperPremise,
            )
            if (upper !is ComponentResult.Consistent) return upper
        }
        return if (session.fixpointCancelled) ComponentResult.Indeterminate else ComponentResult.Consistent
    }

    internal fun prepareInitialization(
        context: com.eignex.klause.solver.search.SearchContext,
    ): Iterator<ComponentResult?> = sequence {
        sharedContext = context
        if (session.fixpointCancelled) {
            yield(ComponentResult.Indeterminate)
            return@sequence
        }
        if (session.isUnsatAtRoot) {
            yield(ComponentResult.Conflict())
            return@sequence
        }
        for (variable in 0 until session.problem.numBoolVars) {
            if ((variable + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            val value = session.boolValue(variable) ?: continue
            val publication = context.publish(Lit.make(variable, value))
            if (publication !is ComponentResult.Consistent) {
                yield(publication)
                return@sequence
            }
        }
        val premises = CpPublicationPremises(this@CpSearchComponent, context, sharedRootLevel)
        for (variable in 0 until session.problem.numIntVars) {
            if ((variable + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            val domain = session.intDomain(variable)
            val lower = context.publish(
                SearchDecision.IntAtLeast(sourceIntId(variable), domain.min),
                premises.bound(variable, upper = false),
            )
            if (lower !is ComponentResult.Consistent) {
                yield(lower)
                return@sequence
            }
            val upper = context.publish(
                SearchDecision.IntAtMost(sourceIntId(variable), domain.max),
                premises.bound(variable, upper = true),
            )
            if (upper !is ComponentResult.Consistent) {
                yield(upper)
                return@sequence
            }
        }
        yield(if (session.fixpointCancelled) ComponentResult.Indeterminate else ComponentResult.Consistent)
    }.iterator()

    override fun assert(
        decision: SearchDecision,
        context: com.eignex.klause.solver.search.SearchContext,
    ): ComponentResult = session.withCancellation(context.executionControls.cancellation) {
        assertDecision(decision, context)
    }

    private fun assertDecision(
        decision: SearchDecision,
        context: com.eignex.klause.solver.search.SearchContext,
    ): ComponentResult {
        sharedContext = context
        lastResult = null
        analysisSharedLevel = context.decisionLevel
        if (session.fixpointCancelled) return ComponentResult.Indeterminate
        if (decision is SearchDecision.Bool && Lit.variable(decision.literal) >= session.problem.numBoolVars) {
            return if (context.atomLiteral(decision) != null) {
                ComponentResult.Consistent
            } else {
                ComponentResult.Indeterminate
            }
        }
        val result = when (decision) {
            is SearchDecision.Bool -> {
                val variable = Lit.variable(decision.literal)
                if (session.problem.numIntVars == 0 && propagationObserver == null) {
                    val base = session.explanationState.undoTop
                    val unsat = session.pinBoolWithoutImplied(variable, Lit.isPositive(decision.literal))
                    if (unsat != null) {
                        lastResult = unsat
                        conflict(unsat)
                    } else {
                        publishDirectBools(base, skippedVariable = variable) { context.publish(it) }
                    }
                } else {
                    result(session.pinBool(variable, Lit.isPositive(decision.literal)), context, variable)
                }
            }

            is SearchDecision.IntAtMost -> cpIntId(decision.variable)?.let {
                if (session.intDomain(it).max <= decision.upper) {
                    ComponentResult.Consistent
                } else {
                    result(session.pinIntAtMost(it, decision.upper), context)
                }
            } ?: ComponentResult.Consistent

            is SearchDecision.IntAtLeast -> cpIntId(decision.variable)?.let {
                if (session.intDomain(it).min >= decision.lower) {
                    ComponentResult.Consistent
                } else {
                    result(session.pinIntAtLeast(it, decision.lower), context)
                }
            } ?: ComponentResult.Consistent

            is SearchDecision.IntEqual -> cpIntId(decision.variable)?.let {
                result(session.pinInt(it, decision.value), context)
            } ?: ComponentResult.Consistent

            is SearchDecision.Theory -> {
                when (val theory = decision.decision) {
                    is CpRestrictionDecision.ExcludeValue -> cpIntId(theory.variable)?.let {
                        result(session.pinIntHole(it, theory.value), context)
                    } ?: ComponentResult.Consistent

                    is CpRestrictionDecision.RestrictSurvivors -> cpIntId(theory.variable)?.let {
                        result(session.pinIntSurvivors(it, theory.survivors), context)
                    } ?: ComponentResult.Consistent

                    else -> {
                        val bound = (theory as? RegisteredTheoryDecision)?.payload as? SearchIntegerBound
                        if (bound != null && bound.strict && cpIntId(bound.variable) != null) {
                            val premise = if (bound.upper) {
                                context.intLowerBoundPremise(bound.variable)
                            } else {
                                context.intUpperBoundPremise(bound.variable)
                            }
                            ComponentResult.Conflict(
                                context.explainAtoms(
                                    SearchAtomPremise.All(listOf(SearchAtomPremise.Asserted(decision), premise)),
                                ),
                            )
                        } else {
                            ComponentResult.Consistent
                        }
                    }
                }
            }
        }
        recordNativeLevel(context.decisionLevel)
        // A cut fixpoint reports no conflict, so this node stands on factors that never fired: hand it back as
        // undecided for the traversal to retract. A refutation the fixpoint did reach holds, since an
        // under-propagated state only under-tightens, but a cancelled conflict analysis still asks the traversal
        // to poll cancellation before pushing another chronological branch.
        if (session.fixpointCancelled) {
            if (result is ComponentResult.Consistent) return ComponentResult.Indeterminate
            context.requestCancellationPoll()
        }
        return result
    }

    private fun result(
        result: PropagationResult,
        context: com.eignex.klause.solver.search.SearchContext,
        skippedVariable: Int = -1,
    ): ComponentResult = when (result) {
        is PropagationResult.Implied -> {
            lastResult = result
            publish(result, context, skippedVariable)
        }

        is PropagationResult.Unsat -> {
            lastResult = result
            conflict(result)
        }
    }

    private fun conflict(result: PropagationResult.Unsat): ComponentResult.Conflict = ComponentResult.Conflict(
        result.booleanConflictClause()
            ?.takeIf { literals -> literals.all { Lit.variable(it) < session.problem.numBoolVars } }
            ?.let(::SearchExplanation),
    )

    /** Publish a CP fixpoint's Boolean facts and integer bounds, each with its CP premise, to [context]. */
    fun publish(
        result: PropagationResult.Implied,
        context: com.eignex.klause.solver.search.SearchContext,
        skippedVariable: Int = -1,
    ): ComponentResult = publish(result, context, skippedVariable, publishBool = { context.publish(it) }) {
            decision,
            premise,
        ->
        context.publish(decision, premise)
    }

    /** Import facts already applied by the native CP session at its current shared level. */
    fun import(result: PropagationResult.Implied, shared: SearchSession): ComponentResult =
        publish(result, shared, skippedVariable = -1, publishBool = { shared.publishBoolFrom(this, it) }) {
                decision,
                premise,
            ->
            shared.publishFrom(this, decision, premise)
        }

    internal fun prepareRestartClauseImports(shared: SearchSession): Iterator<ComponentResult?> = sequence {
        if (session.fixpointCancelled) {
            yield(ComponentResult.Indeterminate)
            return@sequence
        }
        val fixpoint = session.prepareRestartClauseFixpoint()
        var root: PropagationResult? = null
        while (root == null) {
            root = session.withCancellation(shared.executionControls.cancellation) { fixpoint.next() }
            if (session.fixpointCancelled) {
                session.abandonRestartClauseFixpoint()
                yield(ComponentResult.Indeterminate)
                return@sequence
            }
            if (root == null) yield(null)
        }
        if (root is PropagationResult.Unsat) {
            lastResult = root
            yield(conflict(root))
            return@sequence
        }
        check(root is PropagationResult.Implied)
        propagationObserver?.invoke(root)
        val cursor = PublicationCursor()
        while (true) {
            val publication = session.withCancellation(shared.executionControls.cancellation) {
                publish(
                    root,
                    shared,
                    skippedVariable = -1,
                    cursor = cursor,
                    publishBool = { shared.publishBoolFrom(this@CpSearchComponent, it) },
                ) { decision, premise ->
                    shared.publishFrom(this@CpSearchComponent, decision, premise)
                }
            }
            if (publication == ComponentResult.Indeterminate && shared.cancelled()) {
                // Native propagation and its mark are complete. Retry from the first undelivered fact.
                session.explanationState.runCancelled = false
                yield(null)
                continue
            }
            if (publication != ComponentResult.Consistent) {
                yield(publication)
                return@sequence
            }
            break
        }
        while (true) {
            val result = shared.propagate()
            if (result != ComponentResult.Indeterminate || session.fixpointCancelled || !shared.cancelled()) {
                yield(result)
                return@sequence
            }
            yield(null)
        }
    }.iterator()

    private fun publish(
        result: PropagationResult.Implied,
        context: com.eignex.klause.solver.search.SearchContext,
        skippedVariable: Int,
        cursor: PublicationCursor? = null,
        publishBool: (Int) -> ComponentResult,
        publish: (SearchDecision, SearchAtomPremise) -> ComponentResult,
    ): ComponentResult {
        if (session.fixpointCancelled) return ComponentResult.Indeterminate
        session.explanationState.finiteWork.begin()
        return try {
            if (cursor == null) {
                propagationObserver?.invoke(result)
                propagationCountObserver?.let { observer ->
                    val deductions = result.deductions
                    val count = result.numBools + result.numInts + deductions.intMinKeys.size +
                        deductions.intMaxKeys.size + deductions.intHoleVarIds.size + deductions.intSetKeys.size
                    observer(count)
                }
            }
            publishFixpoint(result, context, skippedVariable, cursor, publishBool, publish)
        } catch (_: FinitePropagationInterrupted) {
            session.explanationState.runCancelled = true
            ComponentResult.Indeterminate
        }
    }

    private inline fun publishDirectBools(
        base: Int,
        skippedVariable: Int,
        publishBool: (Int) -> ComponentResult,
    ): ComponentResult {
        if (session.fixpointCancelled) return ComponentResult.Indeterminate
        val state = session.explanationState
        val top = state.undoTop
        if (top <= base) {
            propagationCountObserver?.invoke(0)
            return ComponentResult.Consistent
        }
        state.finiteWork.begin()
        var impliedCount = 0
        val denseTruth = state.assignments.denseTruth
        return try {
            if (denseTruth != null) {
                for (i in base until top) {
                    val variable = state.undoVarAt(i)
                    if (variable == skippedVariable || session.isDecisionBoolPinned(variable)) continue
                    val code = denseTruth[variable].toInt()
                    if (code == 0) continue
                    impliedCount++
                    checkPublication()
                    val res = publishBool(Lit.make(variable, code == 2))
                    if (res !is ComponentResult.Consistent) return res
                }
            } else {
                for (i in base until top) {
                    val variable = state.undoVarAt(i)
                    if (variable == skippedVariable || session.isDecisionBoolPinned(variable)) continue
                    if (!state.boolAssignedAt(variable)) continue
                    impliedCount++
                    checkPublication()
                    val res = publishBool(Lit.make(variable, state.boolValueAt(variable)))
                    if (res !is ComponentResult.Consistent) return res
                }
            }
            propagationCountObserver?.invoke(impliedCount)
            if (session.fixpointCancelled) ComponentResult.Indeterminate else ComponentResult.Consistent
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            ComponentResult.Indeterminate
        }
    }

    private fun checkPublication() {
        checkCompleteFixpoint()
        session.explanationState.checkFiniteWork()
    }

    private fun checkCompleteFixpoint() {
        if (session.fixpointCancelled) throw FinitePropagationInterrupted()
    }

    private fun publishFixpoint(
        result: PropagationResult.Implied,
        context: com.eignex.klause.solver.search.SearchContext,
        skippedVariable: Int,
        cursor: PublicationCursor?,
        publishBool: (Int) -> ComponentResult,
        publish: (SearchDecision, SearchAtomPremise) -> ComponentResult,
    ): ComponentResult {
        val booleans = publishFacts(result.boolKeys, 0, cursor) { variable, index ->
            if (variable != skippedVariable) {
                publishBool(Lit.make(variable, result.boolValues[index]))
            } else {
                ComponentResult.Consistent
            }
        }
        if (booleans !is ComponentResult.Consistent) return booleans
        if (session.problem.numIntVars == 0) return ComponentResult.Consistent
        // Queued assertions are delivered after this callback, keeping the native point fixed.
        val premises = CpPublicationPremises(this, context, sharedRootLevel)
        val integers = publishFacts(result.intKeys, result.boolKeys.size, cursor) { variable, index ->
            val value = result.intValues[index]
            val source = sourceIntId(variable)
            if (context.intLowerBound(source) == value && context.intUpperBound(source) == value) {
                return@publishFacts ComponentResult.Consistent
            }
            val premise = SearchAtomPremise.All(
                listOf(premises.bound(variable, false), premises.bound(variable, true)),
            )
            checkCompleteFixpoint()
            publish(SearchDecision.IntEqual(source, value), premise)
        }
        if (integers !is ComponentResult.Consistent) return integers
        val deductions = result.deductions
        val minOffset = result.boolKeys.size + result.intKeys.size
        val minima = publishFacts(deductions.intMinKeys, minOffset, cursor) { variable, index ->
            val value = deductions.intMinValues[index]
            val source = sourceIntId(variable)
            if (context.intLowerBound(source)?.let { it >= value } == true) {
                return@publishFacts ComponentResult.Consistent
            }
            val premise = premises.bound(variable, false)
            checkCompleteFixpoint()
            publish(SearchDecision.IntAtLeast(source, value), premise)
        }
        if (minima !is ComponentResult.Consistent) return minima
        return publishFacts(deductions.intMaxKeys, minOffset + deductions.intMinKeys.size, cursor) { variable, index ->
            val value = deductions.intMaxValues[index]
            val source = sourceIntId(variable)
            if (context.intUpperBound(source)?.let { it <= value } == true) {
                return@publishFacts ComponentResult.Consistent
            }
            val premise = premises.bound(variable, true)
            checkCompleteFixpoint()
            publish(SearchDecision.IntAtMost(source, value), premise)
        }
    }

    private inline fun publishFacts(
        keys: IntArray,
        offset: Int,
        cursor: PublicationCursor?,
        publish: (Int, Int) -> ComponentResult,
    ): ComponentResult {
        val first = if (cursor == null) 0 else (cursor.next - offset).coerceIn(0, keys.size)
        for (index in first until keys.size) {
            checkPublication()
            val result = publish(keys[index], index)
            if (result !is ComponentResult.Consistent) return result
            cursor?.next = offset + index + 1
        }
        return if (session.fixpointCancelled) ComponentResult.Indeterminate else ComponentResult.Consistent
    }

    private class PublicationCursor {
        var next = 0
    }

    override val retainsOwnExplanations: Boolean get() = true

    override fun reasonFor(literal: Int): SearchExplanation? {
        val context = sharedContext ?: return null
        val premise = session.sharedBooleanPremise(Lit.variable(literal), context, ::sourceIntId, sharedRootLevel)
            ?: return null
        return context.explainAtoms(premise, SearchDecision.Bool(literal))
    }

    override fun retract(decisionLevel: Int) {
        val target = if (decisionLevel < nativeLevelBySharedLevel.size) {
            nativeLevelBySharedLevel[decisionLevel]
        } else {
            sharedRootLevel
        }
        val rolledBack = target < session.decisionLevel
        session.popToLevel(target)
        // A failed native pin already restored its completed parent before returning its conflict.
        if (rolledBack || lastResult is PropagationResult.Unsat) session.explanationState.runCancelled = false
        nativeLevelBySharedLevel.truncateTo(decisionLevel + 1)
    }

    /** Owned finite assignment contributed by this component. */
    val assignmentKey = SearchModelKey(Sample::class)

    override fun contributeModel(model: SearchModel, context: com.eignex.klause.solver.search.SearchContext) {
        for (variable in 0 until session.problem.numIntVars) {
            val value = session.intDomain(variable).min
            val source = sourceIntId(variable)
            model.contribute(SearchExactIntValue(SourceIntId(source)), bigIntOf(value))
        }
        model.contribute(
            assignmentKey,
            Sample(
                BooleanArray(session.problem.numBoolVars) { variable -> session.boolValue(variable) ?: false },
                LongArray(session.problem.numIntVars) { variable -> session.intDomain(variable).min },
            ),
        )
    }

    override fun nextBranch(context: com.eignex.klause.solver.search.SearchContext): List<SearchDecision>? =
        if (branching === CpBranching.None) null else branching.alternatives(session, ::sourceIntId)

    /**
     * Refuses a leaf standing on a fixpoint the deadline cut short: the factors it never fired could be violated
     * by the under-propagated state.
     */
    override fun check(context: com.eignex.klause.solver.search.SearchContext): ComponentCheck =
        if (session.fixpointCancelled) ComponentCheck.Indeterminate
        else session.checkSelectedProjection(sourceChecks, enforcingPeers)

    // The clause a consumed model is excluded by, given the model and its native assignment, for a search whose
    // objective rules out more than the model itself; null, or a null clause, excludes its exact assignment.
    internal var modelNogood: ((com.eignex.klause.solver.search.AssembledSearchModel, Sample) -> IntArray?)? = null

    override fun blockModel(
        model: com.eignex.klause.solver.search.AssembledSearchModel,
        context: com.eignex.klause.solver.search.SearchContext,
    ): ComponentResult {
        val sample = checkNotNull(model.valueOf(assignmentKey))
        val nogood = modelNogood?.invoke(model, sample) ?: session.assignmentNogood(sample.bools, sample.ints)
        if (nogood.isEmpty()) return ComponentResult.Conflict()
        return when (val result = session.addLearnedClause(Clause(nogood), lbd = nogood.size, permanent = true)) {
            is PropagationResult.Implied -> publish(result, context)
            is PropagationResult.Unsat -> {
                if (session.fixpointCancelled) context.requestCancellationPoll()
                ComponentResult.Conflict()
            }
        }
    }

    override fun resolveConflict(context: com.eignex.klause.solver.search.SearchContext): SearchConflictResolution {
        val unsat = lastResult as? PropagationResult.Unsat ?: return SearchConflictResolution.Chronological
        val learned = mappedLearnedConstraint(unsat.learnedClause as? ConflictAnalyzer.AnalysisResult.LearnedConstraint)
        if (learned == null) {
            conflictStats?.observeNotApplicable()
            return SearchConflictResolution.Chronological
        }
        if (!learned.asserting) {
            conflictStats?.observeNonAsserting()
            return SearchConflictResolution.Chronological
        }
        if (learned.isContradiction && learned.backjumpLevel == 0) {
            return SearchConflictResolution.Exhausted
        }
        return SearchConflictResolution.Backjump(CpLearnedConflict(learned))
    }

    internal fun mappedLearnedConstraint(
        learned: ConflictAnalyzer.AnalysisResult.LearnedConstraint?,
    ): ConflictAnalyzer.AnalysisResult.LearnedConstraint? = when {
        session.problem.numIntVars > 0 && learned is ConflictAnalyzer.AnalysisResult.LearnedPb &&
            !usableMixedPb(learned) -> learned.fallbackClause
        learned is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow && !usableIntegerRow(learned) ->
            learned.fallbackClause
        else -> learned
    }

    // Native level standing for shared level `sharedLevel`.
    internal fun nativeLevelOf(sharedLevel: Int): Int =
        if (sharedLevel < nativeLevelBySharedLevel.size) nativeLevelBySharedLevel[sharedLevel] else sharedRootLevel

    /** Shared level corresponding to the latest native level not above [nativeLevel]. */
    fun sharedLevelForNative(nativeLevel: Int): Int {
        // A rejected native pin has already undone its own level; its shared scope still awaits retraction.
        val latest = if (lastResult is PropagationResult.Unsat) {
            minOf(nativeLevelBySharedLevel.size - 1, analysisSharedLevel - 1)
        } else {
            nativeLevelBySharedLevel.size - 1
        }
        for (level in latest downTo 0) {
            if (nativeLevelBySharedLevel[level] <= nativeLevel) return level
        }
        return 0
    }

    private inner class CpLearnedConflict(private val learned: ConflictAnalyzer.AnalysisResult.LearnedConstraint) :
        SearchLearnedConflict {
        override val decisionLevel: Int get() = sharedLevelForNative(learned.backjumpLevel)
        override val asserting: Boolean get() = learned.asserting
        override val lbd: Int get() = learned.lbd
        override val guardLiterals: IntArray get() = learned.guardLiterals
        override val decisionLevels: IntArray get() = learned.decisionLevels

        override fun apply(session: SearchSession): SearchLearnedConflictResult {
            this@CpSearchComponent.session.explanationState.arithmeticLearningTrace?.record(
                "analysis.mapped-target", learned.backjumpLevel.toLong(), decisionLevel.toLong(),
                this@CpSearchComponent.session.decisionLevel.toLong())
            if (this@CpSearchComponent.session.problem.numIntVars == 0 && propagationObserver == null) {
                val base = this@CpSearchComponent.session.explanationState.undoTop
                val unsat = this@CpSearchComponent.session.addLearnedWithoutImplied(learned)
                if (unsat != null) {
                    lastResult = unsat
                    cascadeConflictObserver?.invoke(unsat)
                    if (this@CpSearchComponent.session.fixpointCancelled) session.requestCancellationPoll()
                    return afterLearned(unsat, session, { it.propagate() }) { CpLearnedConflict(it) }
                }
                lastResult = PropagationResult.Implied.EMPTY
                val imported = publishDirectBools(base, skippedVariable = -1) { lit ->
                    session.publishBoolFrom(this@CpSearchComponent, lit)
                }
                return when (if (imported == ComponentResult.Consistent) session.propagate() else imported) {
                    ComponentResult.Consistent -> SearchLearnedConflictResult.Resume
                    is ComponentResult.Conflict -> SearchLearnedConflictResult.Chronological
                    ComponentResult.Indeterminate -> SearchLearnedConflictResult.Indeterminate
                }
            }
            val result = this@CpSearchComponent.session.addLearned(learned)
            lastResult = result
            if (result is PropagationResult.Unsat) {
                cascadeConflictObserver?.invoke(result)
                if (this@CpSearchComponent.session.fixpointCancelled) session.requestCancellationPoll()
            }
            return afterLearned(result, session, { it.propagate() }) { CpLearnedConflict(it) }
        }
    }

    // Carries an implied consequence into the shared search, or maps a further conflict to the next consequence.
    internal inline fun afterLearned(
        result: PropagationResult,
        session: SearchSession,
        propagate: (SearchSession) -> ComponentResult,
        next: (ConflictAnalyzer.AnalysisResult.LearnedConstraint) -> SearchLearnedConflict,
    ): SearchLearnedConflictResult = when (result) {
        // The clause stays in this component's own database. Copying it into the shared one would give the same
        // clause two watch indexes and two reduction policies, and the shared analyzer reaches this component's
        // reasoning through `reasonFor` instead.
        is PropagationResult.Implied -> {
            val imported = import(result, session)
            when (if (imported == ComponentResult.Consistent) propagate(session) else imported) {
                ComponentResult.Consistent -> SearchLearnedConflictResult.Resume
                is ComponentResult.Conflict -> SearchLearnedConflictResult.Chronological
                ComponentResult.Indeterminate -> SearchLearnedConflictResult.Indeterminate
            }
        }

        is PropagationResult.Unsat -> {
            val learned = mappedLearnedConstraint(
                result.learnedClause as? ConflictAnalyzer.AnalysisResult.LearnedConstraint,
            )
            when {
                learned == null -> SearchLearnedConflictResult.Chronological
                learned.backjumpLevel == 0 && learned.isContradiction -> SearchLearnedConflictResult.Exhausted
                else -> SearchLearnedConflictResult.Backjump(next(learned))
            }
        }
    }

    private fun cpIntId(sourceIntId: Int): Int? {
        val map = cpIntBySource ?: return sourceIntId
        return map.getOrNull(sourceIntId)?.takeIf { it >= 0 }
    }

    internal fun sourceIntId(cpIntId: Int): Int = sourceIntIds?.get(cpIntId) ?: cpIntId

    private fun recordNativeLevel(sharedLevel: Int) {
        while (nativeLevelBySharedLevel.size <= sharedLevel) nativeLevelBySharedLevel.add(session.decisionLevel)
        nativeLevelBySharedLevel[sharedLevel] = session.decisionLevel
    }
}

/** Supplies finite-domain splits without owning a search trail. */
fun interface CpBranching {
    /** Exhaustive alternatives for the current CP state, or null once all CP columns are fixed. */
    fun alternatives(session: PropagationSession, sourceIntId: (Int) -> Int): List<SearchDecision>?

    /** First unfixed column, split at its inclusive midpoint. */
    data object Middle : CpBranching {
        override fun alternatives(session: PropagationSession, sourceIntId: (Int) -> Int): List<SearchDecision>? {
            for (variable in 0 until session.problem.numIntVars) {
                val domain = session.intDomain(variable)
                if (domain.min == domain.max) continue
                // Unsigned halving preserves the inclusive midpoint even for the full signed Long range.
                val middle = domain.min + ((domain.max - domain.min) ushr 1)
                return listOf(
                    SearchDecision.IntAtMost(sourceIntId(variable), middle),
                    SearchDecision.IntAtLeast(sourceIntId(variable), middle + 1),
                )
            }
            return null
        }
    }

    /** Leave residual selection to another shared [SearchBrancher]. */
    data object None : CpBranching {
        override fun alternatives(session: PropagationSession, sourceIntId: (Int) -> Int): List<SearchDecision>? = null
    }
}

internal sealed interface CpRestrictionDecision : SearchTheoryDecision {
    data class ExcludeValue(val variable: Int, val value: Long) : CpRestrictionDecision

    class RestrictSurvivors(val variable: Int, val survivors: LongArray) : CpRestrictionDecision {
        override fun equals(other: Any?): Boolean =
            other is RestrictSurvivors && variable == other.variable && survivors.contentEquals(other.survivors)

        override fun hashCode(): Int = 31 * variable + survivors.contentHashCode()
    }
}

// Why a derived row could not be applied on the shared trail; [key] names the lifecycle counter.
internal enum class IntegerRowUnusable {
    SharedContext,
    TargetTrail,
    MappedAssertion,
    GuardShape,
    GuardPremise,
    BoundPremiseLimit,
    BoundPremiseUnavailable,
    BoundPremiseUncited,
    BoundPremiseReplayOwner,
    BoundPremiseReplayOrder,
    BoundPremiseReplayHistory,
    BoundPremiseReplayBuild,
    Cancelled,
    Overflow,
    ;

    val key: String = "learningIntegerUnusable$name"
}
