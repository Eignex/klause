package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.asFraction
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.ProductionLpCertificationPolicy
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.solver.search.BooleanWatchHandle
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntegerBound
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.SourceBoundPredicate
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.retractLate
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/**
 * Incremental exact linear integer and real arithmetic component supporting dynamic variable and row
 * addition during a live [com.eignex.klause.solver.search.SearchSession].
 *
 * Unlike [ExactLiraSearchComponent], this component owns its own growing column and row tables rather
 * than a fixed factor model, allowing peer components (congruence closure, strings, quantifiers, or
 * persistent sessions) to introduce fresh real/integer coordinates and linear constraints at any
 * decision level while sharing one exact LP state.
 */
class IncrementalLiraComponent : SearchComponent,
    SearchBrancher,
    SearchBranchProposal,
    AutoCloseable {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    private var solveContext: LpSolveContext = LpSolveContext.Production
    private var context: SearchContext? = null
    private var operationStop = ExecutionControl.Never
    private var pollContextStop = true
    private val lpStop = LinearOperationCancellation({ operationStop }) {
        pollContextStop && context?.cancelled() == true
    }

    private val lpDelegate: Lazy<LpPropagator> = lazy {
        LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            effort = {
                LpEffortProfile(
                    continuation = solveContext.continuationLimits,
                )
            },
            solveContext = solveContext,
            cancellation = lpStop,
            certificationObserver = object : LpCertificationObserver {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    if (cost is LpCertifierCost.Metered) chargeRelaxation(cost.work)
                }

                override fun observeExactInput(accepted: Boolean) = Unit

                override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) {
                    chargeRelaxation(metrics.workOps)
                }

                override fun observeBasisVerification(metrics: ExactBasisMetrics) {
                    chargeRelaxation(metrics.work)
                }

                override fun observeContinuation(metrics: ExactContinuationMetrics) {
                    chargeRelaxation(metrics.work)
                }
            },
            onEdit = { work -> lpStop.charge(work) },
        )
    }
    private val lp: LpPropagator by lpDelegate

    private val coreDelegate: Lazy<IncrementalLiraCore> = lazy {
        IncrementalLiraCore(
            lp = lp,
            modelKey = Any(),
            marginPosition = MarginPosition.Leading,
            solveContext = { solveContext },
            onWork = { stats ->
                lpStop.charge(stats.preparationWork + stats.floatWork + stats.continuationWork)
            },
        ).apply {
            enableTableauGmi()
            enableMixedPointCompletion()
        }
    }
    internal val core: IncrementalLiraCore by coreDelegate

    internal fun solveWith(context: LpSolveContext) {
        check(this.context == null && !lpDelegate.isInitialized() && !coreDelegate.isInitialized())
        solveContext = context
    }

    /** Number of real variables currently registered with this component. */
    val realVarCount: Int get() = if (coreDelegate.isInitialized()) core.realVarCount else 0

    /** Number of integer variables currently registered with this component. */
    val intVarCount: Int get() = if (coreDelegate.isInitialized()) core.intVarCount else 0

    private var hasLinearStructure = false
    private var lpInitialized = false
    internal val lpUsed: Boolean get() = lpInitialized || (coreDelegate.isInitialized() && core.installed)
    private val differences = IncrementalDifferences()
    private val registeredTheoryGuards = IntHashSet()
    private val untrackedAssertionLevels = IntArrayList()
    internal var watchedBooleans: BooleanWatchHandle? = null
    private val guardedByBoolVar = MutableIntObjectMap<ArrayList<GuardedRow>>()

    // The atoms the leaf leaves open whose truth a peer took from the candidate since the last check.
    private val readComparisons = IntHashSet()
    private val lateGuardedRows = ArrayList<GuardedRow>()
    private val pendingLateRecheckRows = ArrayList<GuardedRow>()
    private val equalityLiterals = HashMap<EqualityKey, Int>()
    private var pendingLeafConflict: SearchExplanation? = null
    private var hasPendingLeafConflict = false
    private var needsExactPoint = false
    private var retainedExactPoint: List<BigFraction>? = null
    private var retainedFloatPoint: DoubleArray? = null
    private var verifiedPoint: List<BigFraction>? = null
    private var verifiedLpState: LpExactState? = null
    private var verifiedFromDifference: Boolean = false
    private var verifiedStructuralCount: Int = -1
    private var verifiedUnconditionalCount: Int = -1
    private var verifiedAssertedCount: Int = -1
    private var verifiedDisequalityCount: Int = -1

    /**
     * Allocate a new real variable with optional exact rational bounds and return its variable id.
     *
     * Can be called before initialization or mid-search at any decision level; the variable persists
     * across backtracking and restarts.
     */
    fun addRealVariable(lower: BigFraction? = null, upper: BigFraction? = null): Int = appended {
        val variable = core.addRealVariable(lower, upper)
        differences.registerDeclaredBounds(core.realColumn(variable), lower, upper, context)
        variable
    }

    /**
     * Allocate a new integer variable with optional exact integer bounds and return its variable id.
     *
     * Can be called before initialization or mid-search at any decision level; the variable persists
     * across backtracking and restarts.
     */
    fun addIntVariable(lower: BigInt? = null, upper: BigInt? = null): Int = appended {
        val variable = core.addIntVariable(lower, upper)
        differences.registerDeclaredBounds(
            core.intColumn(variable), lower?.asFraction(), upper?.asFraction(), context,
        )
        variable
    }

    private inline fun appended(register: () -> Int): Int {
        check(!core.closed) { "incremental linear component is closed" }
        hasLinearStructure = true
        val variable = register()
        invalidateRetainedPoints()
        clearLeafConflict()
        context?.requestPropagation()
        return variable
    }

    /**
     * Add an unconditional root-valid linear relation over existing real and integer variables.
     *
     * Returns `false` if any term references an unknown variable or the relation cannot be admitted.
     */
    fun addRow(
        terms: List<SourceBoundTerm>,
        op: LinearOp,
        rhs: BigFraction,
        strict: Boolean = false,
    ): Boolean {
        check(!core.closed) { "incremental linear component is closed" }
        hasLinearStructure = true
        val normalized = core.normalizeRelation(terms, op, rhs, strict) ?: return false
        reducedOrContradiction(core.reducePureInteger(normalized))?.let {
            core.addUnconditionalRow(it)
            differences.register(it, RealDifferenceEdge.ALWAYS, context)
        }
        clearLeafConflict()
        context?.requestPropagation()
        return true
    }

    /**
     * Bind a linear relation to Boolean [literal]. When [literal] holds on the trail, the relation is
     * enforced; when [reified] is true and `literal xor 1` holds, its exact complement is enforced.
     *
     * Returns `false` if [literal] is negative or any term references an unknown variable.
     */
    fun addGuardedRow(
        literal: Int,
        terms: List<SourceBoundTerm>,
        op: LinearOp,
        rhs: BigFraction,
        strict: Boolean = false,
        reified: Boolean = true,
    ): Boolean {
        check(!core.closed) { "incremental linear component is closed" }
        if (literal < 0) return false
        hasLinearStructure = true
        val normalized = core.normalizeRelation(terms, op, rhs, strict) ?: return false
        val currentDepth = context?.decisionLevel ?: 0
        val positive = reducedOrContradiction(core.reducePureInteger(normalized))
        val negative = if (reified) reducedOrContradiction(core.reducePureInteger(normalized.complemented())) else null
        positive?.let { differences.register(it, literal, context) }
        negative?.let { differences.register(it, literal xor 1, context) }
        val row = GuardedRow(literal, positive, negative, reified, minSeenLevel = currentDepth)
        val variable = literal ushr 1
        val bucket = guardedByBoolVar[variable] ?: ArrayList<GuardedRow>().also {
            guardedByBoolVar.put(variable, it)
            watchedBooleans?.watch(variable)
        }
        bucket.add(row)
        if (currentDepth > 0) lateGuardedRows.add(row)
        val ctx = context
        if (ctx != null) {
            activateGuardedIfAssigned(row, ctx)
        }
        return true
    }

    /**
     * Register or reuse a canonical Boolean literal for the exact linear equality `sum(terms) = rhs`.
     *
     * Asserting the returned literal enforces equality; asserting its complement (`lit xor 1`) enforces
     * disequality. Returns `null` when dynamic Boolean allocation is unavailable or terms are invalid.
     */
    fun equalityLiteral(
        context: SearchContext,
        terms: List<SourceBoundTerm>,
        rhs: BigFraction = BigFraction.ZERO,
    ): Int? {
        check(!core.closed) { "incremental linear component is closed" }
        val normalized = core.normalizeRelation(terms, LinearOp.EQ, rhs, strict = false) ?: return null
        val key = core.canonicalEqualityKey(normalized.ordered, normalized.rhs)
        equalityLiterals[key]?.let { return it }
        val variable = context.allocateBoolean() ?: return null
        val literal = variable shl 1
        if (!addGuardedRow(literal, terms, LinearOp.EQ, rhs, strict = false, reified = true)) return null
        equalityLiterals[key] = literal
        return literal
    }

    internal fun beginQuery(context: SearchContext, stop: ExecutionControl, useDifferences: Boolean): Boolean {
        clearVerifiedLeaf()
        val structuralCount = if (coreDelegate.isInitialized()) core.structuralCount else 0
        val marginColumn = if (coreDelegate.isInitialized()) core.marginColumnIndex else -1
        return differences.beginQuery(context, stop, useDifferences, structuralCount, marginColumn)
    }

    internal fun comparisonValue(literal: Int): Boolean {
        val relation = comparison(literal).positive ?: return true
        readComparisons.add(literal)
        return core.relationSatisfied(relation, checkNotNull(core.candidatePoint))
    }

    private fun comparison(literal: Int): GuardedRow =
        checkNotNull(guardedByBoolVar[literal ushr 1]).first { it.literal == literal && it.reified }

    // The rows that keep every linear atom at its truth in the candidate point, where [truth] completes the Boolean
    // assignment of the leaf. An atom the leaf left open is kept too, because the completion reads it off the point.
    internal fun modelCell(truth: (Int) -> Boolean): LiraModelCell? {
        if (!hasLinearStructure) return LiraModelCell(0, emptyList(), ArrayList())
        val point = core.candidatePoint ?: return null
        val cell = core.modelCell() ?: return null
        val settled = ArrayList<NormalizedLinearRelation>()
        guardedByBoolVar.forEach { _, guarded ->
            for (row in guarded) {
                val kept = when {
                    row.reified -> row.heldAt(point)
                    truth(row.literal) -> row.positive
                    else -> row.negative
                }
                if (kept != null) settled.add(kept)
            }
        }
        core.settle(cell, settled)
        return cell
    }

    // The side of a reified row that holds at [point], or null when the row holds at every point.
    private fun GuardedRow.heldAt(point: List<BigFraction>): NormalizedLinearRelation? =
        if (positive == null || core.relationSatisfied(positive, point)) positive else negative

    // Moves the candidate to a point of the leaf that also satisfies what [narrow] adds, and answers whether there is
    // one. The comparisons a peer read off the candidate keep their truth, and [narrow] has to keep the rest.
    internal fun moveCandidate(context: SearchContext, narrow: (LiraModelCell) -> Unit): Boolean {
        if (!hasLinearStructure) return false
        val cell = core.leafCell() ?: return false
        val point = checkNotNull(core.candidatePoint)
        val settled = ArrayList<NormalizedLinearRelation>()
        readComparisons.forEach { literal -> comparison(literal).heldAt(point)?.let(settled::add) }
        core.settle(cell, settled)
        narrow(cell)
        val moved = withinOperation(context) { core.pointWithin(cell, lpStop) } ?: return false
        if (!core.verifyPointAgainstAllActive(moved)) return false
        core.candidatePoint = moved
        clearVerifiedLeaf()
        return true
    }

    /** Exact integer value of [variable] in the current feasible candidate, or `null` if unavailable. */
    fun currentIntValue(variable: Int): BigInt? =
        if (coreDelegate.isInitialized()) core.currentIntValue(variable) else null

    /** Exact rational value of [variable] in the current feasible candidate, or `null` if unavailable. */
    fun currentRealValue(variable: Int): BigFraction? =
        if (coreDelegate.isInitialized()) core.currentRealValue(variable) else null

    override fun initialize(context: SearchContext): ComponentResult {
        if (coreDelegate.isInitialized() && core.closed) return ComponentResult.Indeterminate
        if (context.cancelled()) return ComponentResult.Indeterminate
        this.context = context
        return ComponentResult.Consistent
    }

    override fun assertBoolean(literal: Int, context: SearchContext): ComponentResult {
        this.context = context
        return assertGuardedBoolean(literal, decision = null, context)
    }

    private fun assertGuardedBoolean(
        literal: Int,
        decision: SearchDecision.Bool?,
        context: SearchContext,
    ): ComponentResult {
        if (!hasLinearStructure || guardedByBoolVar.size == 0) return ComponentResult.Consistent
        val bucket = guardedByBoolVar[literal ushr 1] ?: return ComponentResult.Consistent
        val linear = core
        if (linear.closed || linear.declined || context.cancelled()) return ComponentResult.Indeterminate
        clearLeafConflict()
        differences.assign(literal, context.decisionLevel)
        var premise: SearchAtomPremise.Asserted? = null
        for (i in bucket.indices) {
            bucket[i].enforcedBy(literal)?.let {
                val asserted = premise ?: SearchAtomPremise.Asserted(decision ?: SearchDecision.Bool(literal))
                    .also { created -> premise = created }
                linear.enqueueAssertion(it, asserted, context.decisionLevel)
            }
        }
        return ComponentResult.Consistent
    }

    private fun ensureLpInstalled(context: SearchContext): Boolean {
        if (!lpInitialized) {
            if (lp.initialize(context) !is ComponentResult.Consistent) return false
            lpInitialized = true
        }
        if (!core.installed) {
            if (!core.install()) return false
            core.dirty = true
        }
        return true
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        this.context = context
        if (decision is SearchDecision.Bool) {
            return assertGuardedBoolean(decision.literal, decision, context)
        }
        if (!hasLinearStructure) return ComponentResult.Consistent
        if (core.closed || core.declined || context.cancelled()) return ComponentResult.Indeterminate
        clearLeafConflict()
        when (decision) {
            is SearchDecision.Bool -> Unit

            is SearchDecision.Theory -> {
                val registered = decision.decision as? RegisteredTheoryDecision
                val payload = registered?.payload ?: decision.decision
                val premise = if (registered != null) {
                    SearchAtomPremise.Asserted(decision)
                } else {
                    SearchAtomPremise.Unavailable
                }
                val normalized = when (payload) {
                    is SourceBoundPredicate -> {
                        val atom = payload.sourceBound
                        val op = if (atom.upper) LinearOp.LE else LinearOp.GE
                        core.normalizeRelation(atom.terms, op, atom.threshold, atom.strict)
                    }

                    is SearchIntegerBound ->
                        integerBound(payload.variable, payload.upper, payload.exactThreshold().asFraction())

                    else -> null
                } ?: return ComponentResult.Consistent
                val reduced = reducedOrContradiction(core.reducePureInteger(normalized))
                if (reduced != null) {
                    core.enqueueAssertion(reduced, premise, context.decisionLevel)
                    if (registered != null && context.atomLiteral(decision) == registered.literal) {
                        val guard = registered.literal
                        if (guard !in registeredTheoryGuards) {
                            val lateContext = if (differences.isAssigned(guard)) context else null
                            if (differences.register(reduced, guard, lateContext)) {
                                registeredTheoryGuards.add(guard)
                            }
                        }
                        differences.assign(guard, context.decisionLevel)
                    } else {
                        untrackedAssertionLevels.add(context.decisionLevel)
                    }
                }
                if (normalized.allInteger) core.recordIntBranch(context.decisionLevel)
            }

            is SearchDecision.IntAtMost -> {
                untrackedAssertionLevels.add(context.decisionLevel)
                enqueueIntegerBound(decision.variable, upper = true, decision.upper, context)
            }

            is SearchDecision.IntAtLeast -> {
                untrackedAssertionLevels.add(context.decisionLevel)
                enqueueIntegerBound(decision.variable, upper = false, decision.lower, context)
            }

            is SearchDecision.IntEqual -> {
                untrackedAssertionLevels.add(context.decisionLevel)
                enqueueIntegerBound(decision.variable, upper = false, decision.value, context)
                enqueueIntegerBound(decision.variable, upper = true, decision.value, context)
            }
        }
        return ComponentResult.Consistent
    }

    private fun integerBound(variable: Int, upper: Boolean, value: BigFraction): NormalizedLinearRelation? =
        core.normalizeRelation(integerTerm(variable), if (upper) LinearOp.LE else LinearOp.GE, value, strict = false)

    private fun enqueueIntegerBound(variable: Int, upper: Boolean, value: Long, context: SearchContext) {
        val relation = integerBound(variable, upper, BigFraction.ofLong(value)) ?: return
        val premise = if (upper) context.intUpperBoundPremise(variable) else context.intLowerBoundPremise(variable)
        core.enqueueAssertion(relation, premise, context.decisionLevel)
    }

    override fun retract(decisionLevel: Int) {
        if (!hasLinearStructure || !coreDelegate.isInitialized() || core.closed) return
        differences.retract(decisionLevel)
        while (!untrackedAssertionLevels.isEmpty() && untrackedAssertionLevels.last() > decisionLevel) {
            untrackedAssertionLevels.truncateTo(untrackedAssertionLevels.size - 1)
        }
        val coreChanged = core.retract(decisionLevel)
        var lateChanged = false
        lateGuardedRows.retractLate(decisionLevel) { row ->
            if (!row.pendingRecheck) {
                row.pendingRecheck = true
                pendingLateRecheckRows.add(row)
                lateChanged = true
            }
        }
        if (coreChanged || lateChanged) {
            needsExactPoint = false
            clearLeafConflict()
        } else if (hasPendingLeafConflict) {
            clearLeafConflict()
        }
    }

    override fun propagate(context: SearchContext): ComponentResult {
        if (!hasLinearStructure) return ComponentResult.Consistent
        if (core.closed || core.declined || context.cancelled()) return ComponentResult.Indeterminate
        this.context = context
        return withinOperation(context) {
            if (pendingLateRecheckRows.isNotEmpty()) recheckGuardedAtLevel(context)
            val propagated = differences.propagate(context, lpStop, core.structuralCount, core.marginColumnIndex)
            if (propagated !is ComponentResult.Consistent) return@withinOperation propagated
            if (canUseDifferenceModel()) {
                core.clearFloatCandidate()
                return@withinOperation settled(null, exactPending = true)
            }
            val prepared = prepareRelaxation(context)
            if (prepared !is ComponentResult.Consistent) return@withinOperation prepared
            if (!core.dirty && (core.candidatePoint != null || core.hasFloatCandidate || needsExactPoint)) {
                return@withinOperation ComponentResult.Consistent
            }
            core.solvePendingConflict(
                context,
                fallbackPremises = { core.allActivePremise() },
            )?.let { return@withinOperation it }
            if (acceptsRetainedPoint()) return@withinOperation ComponentResult.Consistent
            val partial = solveContext.certificationPolicy === ProductionLpCertificationPolicy
            // The graph checks active differences on the trail. Keep the full LP check at the root
            // and before integer branching or model completion, where an exact point is required.
            if (partial && differences.active && context.decisionLevel > 0) {
                core.clearFloatCandidate()
                return@withinOperation settled(null, exactPending = true)
            }
            if (partial) {
                val floatPt = retainedFloatPoint
                if (floatPt != null && core.points.acceptsFloatPoint(floatPt, lpStop)) {
                    return@withinOperation settled(null, exactPending = true)
                }
            }
            solveCurrentRelaxation(context, partialConflictOnly = partial)
        }
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        if (!hasLinearStructure || !coreDelegate.isInitialized() || core.intVarCount == 0) return null
        if (core.closed || core.declined || context.cancelled()) return null
        this.context = context
        if (core.latticeInfeasible || hasPendingLeafConflict) return null
        if (canUseDifferenceModel() && tryDifferenceBranch(context)) return null
        if (core.hasPendingColumns ||
            (core.candidatePoint == null && !core.hasFloatCandidate && (core.dirty || needsExactPoint))
        ) {
            when (val ensured = ensureExactCandidate(context)) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> {
                    recordLeafConflict(ensured.explanation)
                    return null
                }
                ComponentResult.Indeterminate -> return null
            }
        }
        if (core.candidatePoint == null && core.hasFloatCandidate) {
            val recovered = withinOperation(context) {
                val rows = core.collectActiveCompactInequalities()
                core.recoverFromFloatCandidate(
                    rows, context, lpStop, fallbackPremises = { core.allActivePremise() },
                )
            }
            when (recovered) {
                is MixedRecoveryOutcome.Conflict -> {
                    recordLeafConflict(recovered.explanation)
                    return null
                }

                is MixedRecoveryOutcome.Split -> return recovered.alternatives
                is MixedRecoveryOutcome.FoundPoint -> core.candidatePoint = recovered.point
                MixedRecoveryOutcome.Unavailable -> return null
            }
        }
        val point = core.candidatePoint ?: return null
        if (core.intVarCount == 0) return null
        val fractional = core.mostFractionalInteger(point)
        if (fractional < 0) return null
        val gmi = withinOperation(context) { core.tryTableauGmi(context, point, lpStop) }
        when (gmi) {
            is SmtGmiFeasibility.Conflict -> {
                recordLeafConflict(gmi.explanation)
                return null
            }

            is SmtGmiFeasibility.Point -> {
                val structural = gmi.values.take(core.structuralCount)
                val strictOk = core.activeStrictCount == 0 ||
                    core.hasPositiveMargin(structural) ||
                    core.satisfiesActiveStrict(structural)
                if (strictOk && core.verifyPointAgainstAllActive(structural)) {
                    core.candidatePoint = structural
                    return null
                }
            }

            null -> Unit
        }
        val splits = core.intBranchDepth >= LATTICE_SPLIT_DEPTH
        val reduced = withinOperation(context) { core.tryLatticeReduction(context, splits, lpStop) }
        when (reduced) {
            is LatticeReductionOutcome.Infeasible -> {
                core.latticeInfeasible = true
                recordLeafConflict(reduced.explanation)
                return null
            }

            is LatticeReductionOutcome.FoundPoint -> {
                core.candidatePoint = reduced.point
                return null
            }

            is LatticeReductionOutcome.Split -> return reduced.alternatives
            LatticeReductionOutcome.Unavailable -> Unit
        }
        return core.splitInteger(fractional, point[core.intColumn(fractional)], context)
    }

    override fun check(context: SearchContext): ComponentCheck {
        readComparisons.clear()
        if (!hasLinearStructure) return ComponentCheck.Feasible
        if (core.closed || core.declined || context.cancelled()) return ComponentCheck.Indeterminate
        this.context = context
        if (hasPendingLeafConflict) {
            return ComponentCheck.Infeasible(pendingLeafConflict)
        }
        if (core.latticeInfeasible) {
            return ComponentCheck.Infeasible(core.explainAllActivePremises(context))
        }
        if (isVerifiedLeafValid()) return ComponentCheck.Feasible
        if (canUseDifferenceModel()) {
            tryDifferenceLeafCheck(context)?.let { return it }
        }
        if (core.dirty || needsExactPoint || (core.candidatePoint == null && !core.hasFloatCandidate)) {
            when (val ensured = ensureExactCandidate(context)) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> return ComponentCheck.Infeasible(ensured.explanation)
                ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
            }
        }
        val point = core.candidatePoint ?: return ComponentCheck.Indeterminate
        for (index in 0 until core.intVarCount) {
            if (!point[core.intColumn(index)].isInteger) return ComponentCheck.Indeterminate
        }
        for (disequality in core.activeDisequalities) {
            val lhs = core.evaluateOrdered(disequality.relation.ordered, point)
            if (lhs == disequality.relation.rhs) {
                return core.splitDisequalityLemma(disequality, context)
            }
        }
        if (!core.verifyPointAgainstAllActive(point)) return ComponentCheck.Indeterminate
        recordVerifiedLeaf(point, fromDifference = false)
        return ComponentCheck.Feasible
    }

    override fun onRestart(context: SearchContext) {
        if (!hasLinearStructure || !coreDelegate.isInitialized()) return
        needsExactPoint = false
        clearLeafConflict()
        core.onRestart()
    }

    override fun contributeModel(model: SearchModel, context: SearchContext) {
        if (!hasLinearStructure || !coreDelegate.isInitialized()) return
        val point = core.candidatePoint ?: return
        for (realId in 0 until core.realVarCount) {
            val column = core.realColumn(realId)
            if (column < point.size) model.contribute(SearchExactRealValue(SourceRealId(realId)), point[column])
        }
        for (intId in 0 until core.intVarCount) {
            val column = core.intColumn(intId)
            if (column < point.size && point[column].isInteger) {
                model.contribute(SearchExactIntValue(SourceIntId(intId)), point[column].num)
            }
        }
    }

    override fun close() {
        invalidateRetainedPoints()
        if (coreDelegate.isInitialized()) {
            core.close()
        } else if (lpDelegate.isInitialized()) {
            lp.close()
        }
    }

    private fun invalidateRetainedPoints() {
        retainedExactPoint = null
        retainedFloatPoint = null
        clearVerifiedLeaf()
    }

    private fun clearVerifiedLeaf() {
        verifiedPoint = null
        verifiedLpState = null
        verifiedFromDifference = false
        verifiedStructuralCount = -1
        verifiedUnconditionalCount = -1
        verifiedAssertedCount = -1
        verifiedDisequalityCount = -1
    }

    private fun recordVerifiedLeaf(point: List<BigFraction>, fromDifference: Boolean) {
        verifiedPoint = point
        verifiedLpState = if (fromDifference) null else lp.state
        verifiedFromDifference = fromDifference
        verifiedStructuralCount = core.structuralCount
        verifiedUnconditionalCount = core.unconditionalRowCount
        verifiedAssertedCount = core.assertedCount
        verifiedDisequalityCount = core.activeDisequalities.size
    }

    private fun canUseDifferenceModel(): Boolean =
        solveContext.certificationPolicy === ProductionLpCertificationPolicy &&
            differences.active &&
            !differences.mixed &&
            untrackedAssertionLevels.isEmpty()

    private fun isVerifiedLeafValid(): Boolean {
        val cachedPoint = core.candidatePoint
        if (pendingLateRecheckRows.isNotEmpty() || core.hasPendingColumns || core.dirty || needsExactPoint) {
            return false
        }
        if (cachedPoint == null || cachedPoint !== verifiedPoint) return false
        if (core.structuralCount != verifiedStructuralCount ||
            core.unconditionalRowCount != verifiedUnconditionalCount ||
            core.assertedCount != verifiedAssertedCount
        ) {
            return false
        }
        return if (verifiedFromDifference) {
            canUseDifferenceModel() && !differences.hasPendingWork
        } else {
            val cachedState = if (lpDelegate.isInitialized()) lp.state else null
            cachedState != null && cachedState === verifiedLpState &&
                core.activeDisequalities.size == verifiedDisequalityCount
        }
    }

    private fun tryDifferenceBranch(context: SearchContext): Boolean = withinOperation(context) {
        if (pendingLateRecheckRows.isNotEmpty()) recheckGuardedAtLevel(context)
        val propagated = differences.propagate(context, lpStop, core.structuralCount, core.marginColumnIndex)
        when (propagated) {
            ComponentResult.Consistent -> {
                val point = differences.extractStructuralPoint(core, integralOnly = true, lpStop)
                if (point != null && core.mostFractionalInteger(point) < 0 &&
                    core.verifyPointOrViolatedDisequality(point) !is PointVerificationResult.Invalid
                ) {
                    core.clearFloatCandidate()
                    settled(point, exactPending = false)
                    true
                } else {
                    context.cancelled() || lpStop()
                }
            }

            is ComponentResult.Conflict -> {
                recordLeafConflict(propagated.explanation)
                true
            }

            ComponentResult.Indeterminate -> true
        }
    }

    private fun tryDifferenceLeafCheck(context: SearchContext): ComponentCheck? = withinOperation(context) {
        if (pendingLateRecheckRows.isNotEmpty()) recheckGuardedAtLevel(context)
        val point = if (core.dirty || needsExactPoint || differences.hasPendingWork || core.candidatePoint == null) {
            val propagated = differences.propagate(context, lpStop, core.structuralCount, core.marginColumnIndex)
            when (propagated) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> return@withinOperation ComponentCheck.Infeasible(propagated.explanation)
                ComponentResult.Indeterminate -> return@withinOperation ComponentCheck.Indeterminate
            }
            val extracted = differences.extractStructuralPoint(
                core, integralOnly = core.intVarCount > 0, lpStop,
            )
            if (extracted == null) {
                return@withinOperation if (context.cancelled() || lpStop()) ComponentCheck.Indeterminate else null
            }
            extracted
        } else {
            checkNotNull(core.candidatePoint)
        }
        when (val verification = core.verifyPointOrViolatedDisequality(point)) {
            PointVerificationResult.Valid -> {
                if (!context.consumeCheck() || context.cancelled() || lpStop()) {
                    return@withinOperation ComponentCheck.Indeterminate
                }
                core.clearFloatCandidate()
                settled(point, exactPending = false)
                recordVerifiedLeaf(point, fromDifference = true)
                ComponentCheck.Feasible
            }

            is PointVerificationResult.ViolatedDisequality -> {
                if (!context.consumeCheck() || context.cancelled() || lpStop()) {
                    return@withinOperation ComponentCheck.Indeterminate
                }
                core.clearFloatCandidate()
                settled(point, exactPending = false)
                core.splitDisequalityLemma(verification.disequality, context)
            }

            PointVerificationResult.Invalid -> null
        }
    }

    private fun clearLeafConflict() {
        hasPendingLeafConflict = false
        pendingLeafConflict = null
        clearVerifiedLeaf()
    }

    private fun recordLeafConflict(explanation: SearchExplanation?) {
        hasPendingLeafConflict = true
        pendingLeafConflict = explanation
        clearVerifiedLeaf()
    }

    private fun ensureExactCandidate(context: SearchContext): ComponentResult = withinOperation(context) {
        val prepared = prepareRelaxation(context)
        if (prepared !is ComponentResult.Consistent) return@withinOperation prepared
        core.solvePendingConflict(
            context,
            fallbackPremises = { core.allActivePremise() },
        )?.let { return@withinOperation it }
        if (acceptsRetainedPoint()) return@withinOperation ComponentResult.Consistent
        solveCurrentRelaxation(context, partialConflictOnly = false)
    }

    private fun prepareRelaxation(context: SearchContext): ComponentResult {
        if (!ensureLpInstalled(context)) return ComponentResult.Indeterminate
        if (pendingLateRecheckRows.isNotEmpty()) recheckGuardedAtLevel(context)
        return core.flushPending(context)
    }

    private fun acceptsRetainedPoint(): Boolean {
        val exact = retainedExactPoint
        if (exact == null || !core.points.acceptsPoint(exact, lpStop, immutable = true)) return false
        core.clearFloatCandidate()
        settled(exact, exactPending = false)
        return true
    }

    private fun settled(point: List<BigFraction>?, exactPending: Boolean): ComponentResult {
        core.candidatePoint = point
        core.dirty = false
        needsExactPoint = exactPending
        return ComponentResult.Consistent
    }

    private fun chargeRelaxation(work: Long) {
        lpStop.charge(work)
        core.observeSearchWork(work)
    }

    private inline fun <T> withinOperation(context: SearchContext, action: () -> T): T {
        val previous = operationStop
        val previousPoll = pollContextStop
        val parent = context.executionControls.cancellation
        val local = context.executionControls.operationAllowance(parent)
        operationStop = local
        // operationAllowance always includes parent when active, so avoid polling context.cancelled() twice.
        pollContextStop = local === ExecutionControl.Never
        lpStop.begin()
        return try {
            action()
        } finally {
            val localStopped = local() && !parent()
            lpStop.end()
            operationStop = previous
            pollContextStop = previousPoll
            if (localStopped) context.executionControls.reportStop(SearchStopCause.OperationAllowance)
        }
    }

    private fun activateGuardedIfAssigned(row: GuardedRow, context: SearchContext) {
        val truth = context.litTruth(row.literal) ?: return
        val held = if (truth) row.literal else row.literal xor 1
        // An active guard still schedules propagation when its relation reduces to a tautology.
        if (held != row.literal && !row.reified) return
        row.enforcedBy(held)?.let {
            core.enqueueAssertion(it, SearchAtomPremise.Asserted(SearchDecision.Bool(held)), context.decisionLevel)
        }
        context.requestPropagation()
    }

    private fun recheckGuardedAtLevel(context: SearchContext) {
        // Re-assert only late guarded rows whose activation literal is still active after backtracking.
        val activePremises = core.activeAssertedBoolPairs()
        for (row in pendingLateRecheckRows) {
            row.pendingRecheck = false
            val truth = context.litTruth(row.literal) ?: continue
            val held = if (truth) row.literal else row.literal xor 1
            val relation = row.enforcedBy(held) ?: continue
            if (activePremises.add(relation to held)) {
                core.enqueueAssertion(
                    relation, SearchAtomPremise.Asserted(SearchDecision.Bool(held)), context.decisionLevel,
                )
            }
        }
        pendingLateRecheckRows.clear()
    }

    private fun reducedOrContradiction(reduced: ReducedIntegerRelation): NormalizedLinearRelation? = when (reduced) {
        is ReducedIntegerRelation.Relation -> reduced.relation
        ReducedIntegerRelation.Tautology -> null
        ReducedIntegerRelation.Contradiction -> CONSTANT_CONTRADICTION
    }

    private fun solveCurrentRelaxation(context: SearchContext, partialConflictOnly: Boolean): ComponentResult {
        core.solvePendingConflict(
            context,
            fallbackPremises = { core.allActivePremise() },
        )?.let { return it }
        if (!context.consumeCheck()) return ComponentResult.Indeterminate
        val hasStrict = core.activeStrictCount > 0
        val solved = core.solveRelaxation(
            context = context,
            partialConflictOnly = partialConflictOnly,
            requirePositiveMargin = hasStrict,
            stop = lpStop,
            onZeroMarginCandidate = { result ->
                result.exactPrimal?.take(core.structuralCount)?.let(core::satisfiesActiveStrict) == true
            },
            fallbackPremises = { core.allActivePremise() },
        )
        return when (solved) {
            is RelaxationSolveOutcome.Conflict -> ComponentResult.Conflict(solved.explanation)
            is RelaxationSolveOutcome.Indeterminate -> {
                if (partialConflictOnly) {
                    if (context.cancelled() || lpStop()) return ComponentResult.Indeterminate
                    retainPartialFloat(solved.certified?.float, hasStrict)
                    settled(null, exactPending = true)
                } else {
                    settledOnFloat(solved.certified?.float)
                }
            }

            is RelaxationSolveOutcome.Feasible -> {
                if (hasStrict && !solved.marginSatisfied && !core.satisfiesActiveStrict(solved.primal)) {
                    settledOnFloat(solved.certified.float)
                } else {
                    core.clearFloatCandidate()
                    retainedExactPoint =
                        solved.certified.witness?.let(core.points::retainCertifiedPoint)
                            ?: solved.primal
                    retainedFloatPoint = null
                    settled(solved.primal, exactPending = false)
                }
            }
        }
    }

    private fun settledOnFloat(result: FloatLpResult?): ComponentResult =
        if (core.captureFloatCandidate(result, lpStop)) settled(null, exactPending = false)
        else ComponentResult.Indeterminate

    private fun retainPartialFloat(floatRes: FloatLpResult?, hasStrict: Boolean) {
        if (floatRes == null || !floatRes.optimal) return
        val coords = core.structuralCount
        if (floatRes.primal.size < coords) return
        if (hasStrict && core.usesStrictMargin) {
            val margin = floatRes.primal[core.marginColumnIndex]
            if (!margin.isFinite() || margin <= FLOAT_HINT_MIN_STRICT_MARGIN) return
        }
        val copy = floatRes.primal.copyOf(coords)
        if (copy.all(Double::isFinite)) retainedFloatPoint = copy
    }

    private class GuardedRow(
        val literal: Int,
        val positive: NormalizedLinearRelation?,
        val negative: NormalizedLinearRelation?,
        val reified: Boolean,
        override var minSeenLevel: Int,
    ) : LateEntry {
        var pendingRecheck: Boolean = false

        fun enforcedBy(held: Int): NormalizedLinearRelation? = when (held) {
            literal -> positive
            literal xor 1 -> negative
            else -> null
        }
    }

    private companion object {
        val CONSTANT_CONTRADICTION = NormalizedLinearRelation(
            ordered = ExactOrderedTerms.EMPTY,
            op = LinearOp.EQ,
            rhs = BigFraction.ONE,
            strict = false,
            allInteger = false,
        )
    }
}
