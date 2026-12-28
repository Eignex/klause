package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.asFraction
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.CertifiedLpResult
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
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchIntegerBound
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundPredicate
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.retractLate
import com.eignex.klause.util.ExecutionControl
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
    private val lpStop = LinearOperationCancellation({ operationStop }) { context?.cancelled() == true }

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
    private val guardedByBoolVar = MutableIntObjectMap<ArrayList<GuardedRow>>()
    private val lateGuardedRows = ArrayList<GuardedRow>()
    private val pendingLateRecheckRows = ArrayList<GuardedRow>()
    private val equalityLiterals = HashMap<EqualityKey, Int>()
    private val partialExactLpBackoff = PartialExactLpBackoff()
    private var pendingLeafConflict: SearchExplanation? = null
    private var hasPendingLeafConflict = false
    private var needsExactPoint = false
    private var retainedExactPoint: List<BigFraction>? = null
    private var retainedFloatPoint: DoubleArray? = null
    private var verifiedPoint: List<BigFraction>? = null
    private var verifiedLpState: LpExactState? = null
    private var verifiedUnconditionalCount: Int = -1
    private var verifiedAssertedCount: Int = -1
    private var verifiedDisequalityCount: Int = -1

    /**
     * Allocate a new real variable with optional exact rational bounds and return its variable id.
     *
     * Can be called before initialization or mid-search at any decision level; the variable persists
     * across backtracking and restarts.
     */
    fun addRealVariable(lower: BigFraction? = null, upper: BigFraction? = null): Int {
        check(!core.closed) { "incremental linear component is closed" }
        hasLinearStructure = true
        val realId = core.addRealVariable(lower, upper)
        invalidateRetainedPoints()
        clearLeafConflict()
        context?.requestPropagation()
        return realId
    }

    /**
     * Allocate a new integer variable with optional exact integer bounds and return its variable id.
     *
     * Can be called before initialization or mid-search at any decision level; the variable persists
     * across backtracking and restarts.
     */
    fun addIntVariable(lower: BigInt? = null, upper: BigInt? = null): Int {
        check(!core.closed) { "incremental linear component is closed" }
        hasLinearStructure = true
        val intId = core.addIntVariable(lower, upper)
        invalidateRetainedPoints()
        clearLeafConflict()
        context?.requestPropagation()
        return intId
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
        when (val reduced = core.reducePureInteger(normalized)) {
            is ReducedIntegerRelation.Relation -> core.addUnconditionalRow(reduced.relation)
            ReducedIntegerRelation.Tautology -> Unit
            ReducedIntegerRelation.Contradiction -> core.addUnconditionalRow(CONSTANT_CONTRADICTION)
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
        val posReduced = core.reducePureInteger(normalized)
        val negReduced = if (reified) core.reducePureInteger(normalized.complemented()) else null
        val row = GuardedRow(literal, posReduced, negReduced, reified, minSeenLevel = currentDepth)
        val variable = literal ushr 1
        val bucket = guardedByBoolVar[variable] ?: ArrayList<GuardedRow>().also { guardedByBoolVar.put(variable, it) }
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
            if (!hasLinearStructure || guardedByBoolVar.size == 0) return ComponentResult.Consistent
            val bucket = guardedByBoolVar[decision.literal ushr 1] ?: return ComponentResult.Consistent
            if (core.closed || core.declined || context.cancelled()) return ComponentResult.Indeterminate
            clearLeafConflict()
            for (i in bucket.indices) {
                val row = bucket[i]
                if (decision.literal == row.literal) {
                    enqueueReduced(row.positive, SearchAtomPremise.Asserted(decision), context.decisionLevel)
                } else if (row.reified && decision.literal == (row.literal xor 1)) {
                    row.negative?.let {
                        enqueueReduced(it, SearchAtomPremise.Asserted(decision), context.decisionLevel)
                    }
                }
            }
            return ComponentResult.Consistent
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

                    is SearchIntegerBound -> {
                        val op = if (payload.upper) LinearOp.LE else LinearOp.GE
                        core.normalizeRelation(
                            listOf(SourceBoundTerm(SearchIntValue(payload.variable), BigFraction.ONE)),
                            op,
                            payload.exactThreshold().asFraction(),
                            strict = false,
                        )
                    }

                    else -> null
                } ?: return ComponentResult.Consistent
                enqueueReduced(core.reducePureInteger(normalized), premise, context.decisionLevel)
                if (normalized.allInteger) core.recordIntBranch(context.decisionLevel)
            }

            is SearchDecision.IntAtMost -> {
                if (decision.variable !in 0 until core.intVarCount) return ComponentResult.Consistent
                val rel = core.normalizeRelation(
                    listOf(SourceBoundTerm(SearchIntValue(decision.variable), BigFraction.ONE)),
                    LinearOp.LE,
                    BigFraction.of(decision.upper, 1L),
                    strict = false,
                ) ?: return ComponentResult.Consistent
                core.enqueueAssertion(rel, context.intUpperBoundPremise(decision.variable), context.decisionLevel)
            }

            is SearchDecision.IntAtLeast -> {
                if (decision.variable !in 0 until core.intVarCount) return ComponentResult.Consistent
                val rel = core.normalizeRelation(
                    listOf(SourceBoundTerm(SearchIntValue(decision.variable), BigFraction.ONE)),
                    LinearOp.GE,
                    BigFraction.of(decision.lower, 1L),
                    strict = false,
                ) ?: return ComponentResult.Consistent
                core.enqueueAssertion(rel, context.intLowerBoundPremise(decision.variable), context.decisionLevel)
            }

            is SearchDecision.IntEqual -> {
                if (decision.variable !in 0 until core.intVarCount) return ComponentResult.Consistent
                val value = BigFraction.of(decision.value, 1L)
                val terms = listOf(SourceBoundTerm(SearchIntValue(decision.variable), BigFraction.ONE))
                val loRel = core.normalizeRelation(terms, LinearOp.GE, value, strict = false)
                    ?: return ComponentResult.Consistent
                val hiRel = core.normalizeRelation(terms, LinearOp.LE, value, strict = false)
                    ?: return ComponentResult.Consistent
                core.enqueueAssertion(loRel, context.intLowerBoundPremise(decision.variable), context.decisionLevel)
                core.enqueueAssertion(hiRel, context.intUpperBoundPremise(decision.variable), context.decisionLevel)
            }
        }
        return ComponentResult.Consistent
    }

    override fun retract(decisionLevel: Int) {
        if (!hasLinearStructure || !coreDelegate.isInitialized() || core.closed) return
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
            if (!ensureLpInstalled(context)) return@withinOperation ComponentResult.Indeterminate
            if (pendingLateRecheckRows.isNotEmpty()) {
                recheckGuardedAtLevel(context)
            }
            val flushResult = core.flushPending(context)
            if (flushResult !is ComponentResult.Consistent) return@withinOperation flushResult
            if (!core.dirty && (core.candidatePoint != null || core.hasFloatCandidate || needsExactPoint)) {
                return@withinOperation ComponentResult.Consistent
            }
            core.solvePendingConflict(
                context,
                fallbackPremises = { core.allActivePremise() },
            )?.let { return@withinOperation it }
            val exact = retainedExactPoint
            if (exact != null && core.acceptsPoint(exact, lpStop)) {
                core.clearFloatCandidate()
                core.candidatePoint = exact
                core.dirty = false
                needsExactPoint = false
                return@withinOperation ComponentResult.Consistent
            }
            val partial = solveContext.certificationPolicy === ProductionLpCertificationPolicy
            if (partial) {
                val floatPt = retainedFloatPoint
                if (floatPt != null && core.acceptsFloatPoint(floatPt, lpStop)) {
                    core.candidatePoint = null
                    core.dirty = false
                    needsExactPoint = true
                    return@withinOperation ComponentResult.Consistent
                }
                if (context.decisionLevel > 0 && !partialExactLpBackoff.shouldSolve()) {
                    partialExactLpBackoff.recordSkipped()
                    core.candidatePoint = null
                    core.dirty = false
                    needsExactPoint = true
                    return@withinOperation ComponentResult.Consistent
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
        if (core.intBranchDepth >= LATTICE_REDUCTION_THRESHOLD) {
            val reduced = withinOperation(context) { core.tryLatticeReduction(context, lpStop) }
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
        }
        val value = point[core.intColumn(fractional)]
        val atom = SourceBoundAtom.integerSplit(
            context,
            listOf(SourceBoundTerm(SearchIntValue(fractional), BigFraction.ONE)),
            value,
        ) ?: return null
        return atom.alternatives()
    }

    override fun check(context: SearchContext): ComponentCheck {
        if (!hasLinearStructure) return ComponentCheck.Feasible
        if (core.closed || core.declined || context.cancelled()) return ComponentCheck.Indeterminate
        this.context = context
        if (hasPendingLeafConflict) {
            return ComponentCheck.Infeasible(pendingLeafConflict)
        }
        if (core.latticeInfeasible) {
            return ComponentCheck.Infeasible(core.explainAllActivePremises(context))
        }
        val cachedPoint = core.candidatePoint
        val cachedState = if (lpDelegate.isInitialized()) lp.state else null
        if (!core.hasPendingColumns && !core.dirty && !needsExactPoint && cachedPoint != null &&
            cachedPoint === verifiedPoint &&
            cachedState != null && cachedState === verifiedLpState &&
            core.unconditionalRowCount == verifiedUnconditionalCount &&
            core.assertedCount == verifiedAssertedCount &&
            core.activeDisequalities.size == verifiedDisequalityCount
        ) {
            return ComponentCheck.Feasible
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
        verifiedPoint = point
        verifiedLpState = lp.state
        verifiedUnconditionalCount = core.unconditionalRowCount
        verifiedAssertedCount = core.assertedCount
        verifiedDisequalityCount = core.activeDisequalities.size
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
        verifiedUnconditionalCount = -1
        verifiedAssertedCount = -1
        verifiedDisequalityCount = -1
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

    private fun enqueueReduced(reduced: ReducedIntegerRelation, premise: SearchAtomPremise, level: Int) {
        when (reduced) {
            is ReducedIntegerRelation.Relation -> core.enqueueAssertion(reduced.relation, premise, level)
            ReducedIntegerRelation.Tautology -> Unit
            ReducedIntegerRelation.Contradiction -> core.enqueueAssertion(CONSTANT_CONTRADICTION, premise, level)
        }
    }

    private fun ensureExactCandidate(context: SearchContext): ComponentResult = withinOperation(context) {
        if (!ensureLpInstalled(context)) return@withinOperation ComponentResult.Indeterminate
        if (pendingLateRecheckRows.isNotEmpty()) {
            recheckGuardedAtLevel(context)
        }
        val flushResult = core.flushPending(context)
        if (flushResult !is ComponentResult.Consistent) return@withinOperation flushResult
        core.solvePendingConflict(
            context,
            fallbackPremises = { core.allActivePremise() },
        )?.let { return@withinOperation it }
        val exact = retainedExactPoint
        if (exact != null && core.acceptsPoint(exact, lpStop)) {
            core.clearFloatCandidate()
            core.candidatePoint = exact
            core.dirty = false
            needsExactPoint = false
            return@withinOperation ComponentResult.Consistent
        }
        solveCurrentRelaxation(context, partialConflictOnly = false)
    }

    private fun chargeRelaxation(work: Long) {
        lpStop.charge(work)
        core.observeSearchWork(work)
    }

    private inline fun <T> withinOperation(context: SearchContext, action: () -> T): T {
        val previous = operationStop
        val parent = context.executionControls.cancellation
        val local = context.executionControls.operationAllowance(parent)
        operationStop = local
        lpStop.begin()
        return try {
            action()
        } finally {
            val localStopped = local() && !parent()
            lpStop.end()
            operationStop = previous
            if (localStopped) context.executionControls.reportStop(SearchStopCause.OperationAllowance)
        }
    }

    private fun activateGuardedIfAssigned(row: GuardedRow, context: SearchContext) {
        val value = context.boolValue(row.literal ushr 1) ?: return
        val positive = (row.literal and 1) == 0
        if (value == positive) {
            enqueueReduced(
                row.positive,
                SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal)),
                context.decisionLevel,
            )
            context.requestPropagation()
        } else if (row.reified) {
            row.negative?.let {
                enqueueReduced(
                    it,
                    SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal xor 1)),
                    context.decisionLevel,
                )
                context.requestPropagation()
            }
        }
    }

    private fun recheckGuardedAtLevel(context: SearchContext) {
        // Re-assert only late guarded rows whose activation literal is still active after backtracking.
        val activePremises = core.activeAssertedBoolPairs()
        for (i in pendingLateRecheckRows.indices) {
            val row = pendingLateRecheckRows[i]
            row.pendingRecheck = false
            val value = context.boolValue(row.literal ushr 1) ?: continue
            val positive = (row.literal and 1) == 0
            if (value == positive) {
                val relation = reducedOrContradiction(row.positive) ?: continue
                if (activePremises.add(relation to row.literal)) {
                    core.enqueueAssertion(
                        relation,
                        SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal)),
                        context.decisionLevel,
                    )
                }
            } else if (row.reified) {
                val relation = row.negative?.let(::reducedOrContradiction) ?: continue
                if (activePremises.add(relation to (row.literal xor 1))) {
                    core.enqueueAssertion(
                        relation,
                        SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal xor 1)),
                        context.decisionLevel,
                    )
                }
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
            is RelaxationSolveOutcome.Conflict -> {
                if (partialConflictOnly) partialExactLpBackoff.recordConflict()
                ComponentResult.Conflict(solved.explanation)
            }
            is RelaxationSolveOutcome.Indeterminate -> {
                if (partialConflictOnly) {
                    if (context.cancelled() || lpStop()) return ComponentResult.Indeterminate
                    observePartialNonConflict(solved.certified)
                    retainPartialFloat(solved.certified?.float, hasStrict)
                    core.candidatePoint = null
                    core.dirty = false
                    needsExactPoint = true
                    ComponentResult.Consistent
                } else if (core.captureFloatCandidate(solved.certified?.float, lpStop)) {
                    core.candidatePoint = null
                    core.dirty = false
                    needsExactPoint = false
                    ComponentResult.Consistent
                } else {
                    ComponentResult.Indeterminate
                }
            }

            is RelaxationSolveOutcome.Feasible -> {
                if (partialConflictOnly) observePartialNonConflict(solved.certified)
                if (hasStrict && !solved.marginSatisfied && !core.satisfiesActiveStrict(solved.primal)) {
                    if (core.captureFloatCandidate(solved.certified.float, lpStop)) {
                        core.candidatePoint = null
                        core.dirty = false
                        needsExactPoint = false
                        ComponentResult.Consistent
                    } else {
                        ComponentResult.Indeterminate
                    }
                } else {
                    core.clearFloatCandidate()
                    retainedExactPoint = solved.certified.witness?.let(core::retainCertifiedPoint) ?: solved.primal
                    retainedFloatPoint = null
                    core.candidatePoint = solved.primal
                    core.dirty = false
                    needsExactPoint = false
                    ComponentResult.Consistent
                }
            }
        }
    }

    private fun observePartialNonConflict(certified: CertifiedLpResult?) {
        if (certified == null) return
        val escalatedToExact = certified.continuation != null ||
            certified.reconstruction != null ||
            certified.refinement != null ||
            certified.exactPoint != null ||
            certified.float == null
        if (escalatedToExact) {
            partialExactLpBackoff.recordExpensiveNonConflict()
        } else {
            partialExactLpBackoff.recordFastSolve()
        }
    }

    private class PartialExactLpBackoff {
        private var consecutiveExpensive: Int = 0
        private var skipDelay: Int = 0
        private var skipped: Int = 0

        fun shouldSolve(): Boolean = skipDelay == 0 || skipped >= skipDelay

        fun recordSkipped() {
            if (skipDelay > 0 && skipped < Int.MAX_VALUE) skipped++
        }

        fun recordConflict() {
            consecutiveExpensive = 0
            skipDelay = 0
            skipped = 0
        }

        fun recordFastSolve() {
            consecutiveExpensive = 0
            skipDelay = 0
            skipped = 0
        }

        fun recordExpensiveNonConflict() {
            if (skipDelay > 0) {
                skipDelay = if (skipDelay >= PARTIAL_EXACT_LP_BACKOFF_MAX / 2) {
                    PARTIAL_EXACT_LP_BACKOFF_MAX
                } else {
                    skipDelay * 2
                }
                skipped = 0
            } else {
                consecutiveExpensive++
                if (consecutiveExpensive >= PARTIAL_EXACT_LP_BACKOFF_THRESHOLD) {
                    skipDelay = PARTIAL_EXACT_LP_BACKOFF_INITIAL
                    skipped = 0
                }
            }
        }
    }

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
        val positive: ReducedIntegerRelation,
        val negative: ReducedIntegerRelation?,
        val reified: Boolean,
        override var minSeenLevel: Int,
    ) : LateEntry {
        var pendingRecheck: Boolean = false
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
