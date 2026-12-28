package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.differenceFragmentOf
import com.eignex.klause.arithmetic.difference.realDifferenceFragmentOf
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.ir.indices
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.asFraction
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPremisedBound
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.closeSourceLpOwners
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpPhaseMetrics
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.ProductionLpCertificationPolicy
import com.eignex.klause.lp.exactComparison
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.selectedFactorProjections
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solution.snapshotValues
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactAlgebraicRealValue
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealExpressionValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchIntegerBound
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.SearchModelKey
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundPredicate
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.SourceCoordinateAgreement
import com.eignex.klause.solver.search.allowanceSharesDeadline
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.encodingSourceRealCount
import com.eignex.klause.theory.linearTheoryModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.removeKeysAbove
import com.eignex.util.collections.valueAtMaxKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import kotlin.math.abs
import kotlin.math.round

/** An exact integer/rational witness for an open QF_LIRA or QF_LIA model. */
class ExactLiraAssignment(
    /** Boolean values indexed by model Boolean variable id. */
    bools: BooleanArray,
    /** Arbitrary-precision integer values indexed by model integer variable id. */
    ints: Array<BigInt>,
    /** Rational real values indexed by model real variable id. */
    reals: List<BigFraction>,
) {
    private val booleanValues: BooleanArray = bools.copyOf()

    /** Independent copy of the Boolean coordinates. */
    val bools: BooleanArray get() = booleanValues.copyOf()

    private val integerValues: Array<BigInt> = ints.copyOf()

    /** Independent copy of the integer coordinates. */
    val ints: Array<BigInt> get() = integerValues.copyOf()

    private val realValues: List<BigFraction> = snapshotValues(reals)

    /** Owned read-only rational coordinates. */
    val reals: List<BigFraction> get() = realValues

    /** Boolean coordinate without exporting its buffer. */
    fun boolValue(id: Int): Boolean = booleanValues[id]

    /** Authoritative arbitrary-precision integer coordinate. */
    fun intValue(id: Int): BigInt = integerValues[id]

    /** Capture replacement coordinates in an owned witness. */
    fun copy(
        bools: BooleanArray = booleanValues,
        ints: Array<BigInt> = integerValues,
        reals: List<BigFraction> = realValues,
    ): ExactLiraAssignment = ExactLiraAssignment(bools, ints, reals)

    /** Coordinate view for destructuring. */
    operator fun component1(): BooleanArray = bools

    /** Coordinate view for destructuring. */
    operator fun component2(): Array<BigInt> = ints

    /** Coordinate view for destructuring. */
    operator fun component3(): List<BigFraction> = reals

    override fun equals(other: Any?): Boolean = other is ExactLiraAssignment &&
        booleanValues.contentEquals(other.booleanValues) &&
        integerValues.contentEquals(other.integerValues) &&
        realValues == other.realValues

    override fun hashCode(): Int =
        31 * (31 * booleanValues.contentHashCode() + integerValues.contentHashCode()) + realValues.hashCode()

    override fun toString(): String = "ExactLiraAssignment(bools=${booleanValues.contentToString()}, " +
        "ints=${integerValues.contentToString()}, reals=$realValues)"
}

/** Incremental source arithmetic on the shared LP and search lifecycles. */
class ExactLiraSearchComponent internal constructor(
    private val preparedSource: PreparedExactLiraSource,
    private val modelContribution: ((ExactLiraAssignment, SearchModel) -> Unit)?,
    private val finiteIntVars: IntArray = intArrayOf(),
) : SearchComponent,
    SearchBrancher,
    SearchBranchProposal,
    SourceCoordinateAgreement,
    AutoCloseable {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    constructor(
        model: Problem,
        modelContribution: ((ExactLiraAssignment, SearchModel) -> Unit)? = null,
    ) : this(model, model.selectedFactorProjections(), modelContribution = modelContribution)

    /** Open private exact state from the selected whole source relations. */
    constructor(
        model: Problem,
        projections: PreparedFactorProjections,
        finiteIntegerVariables: IntArray = intArrayOf(),
        modelContribution: ((ExactLiraAssignment, SearchModel) -> Unit)? = null,
    ) : this(legacyExactLiraSource(requireNotNull(projections.linearTheoryModel(EncodingTarget.LINEAR)) {
        "unsupported selected exact linear encoding"
    }.also { projections.requireSource(model) }), modelContribution, finiteIntegerVariables.copyOf())

    private val model = preparedSource.model
    private val sourceRealCount = model.encodingSourceRealCount
    private var smtStats: SmtStatsSink? = null
    private var primaryLpObserver: LpCertificationObserver? = null
    private val bools = IntArray(model.numBoolVars) { LIRA_UNASSIGNED }
    private var unassignedBooleans = model.numBoolVars
    private var completeTraversalObserved = false
    private var mixedPointCompletion = false
    private var tableauGmiRequested = false
    private val boolLevels = IntArray(model.numBoolVars) { -1 }
    private val boolTrail = IntArrayList()
    private val root = SearchNode()
    private val disjunctionAtoms = HashMap<Int, List<DisjunctAtom>>()
    private val disjunctOwner = Any()
    private val hasSourceDisjunctions = model.factors.any { it.linearForm is LinearForm.Disjunction }
    private val exactForms = preparedSource.exactForms
    private val preparedRows = preparedSource.preparedRows
    private val rowIndex = StaticSourceRowIndex(model, preparedRows, hasSourceDisjunctions)
    private var incrementalSourceRows = false
    private var assertedRootFixings: List<BigFraction?>? = null
    private var sourceRowVisits = 0L
    private var impliedDisjunct = false
    private val reductionDelegate = lazy {
        ExactLiraReductionCache(
            model,
            exactForms,
            disjunctionAtoms,
            rowIndex.indexGuardedByFactor,
            { solveContext },
            lpTuning = lpTuning,
            boolGuardedByFactor = rowIndex.boolGuardedByFactor,
        ) {
            smtStats?.observeSourceLp(it)
        }
    }
    private val reduction by reductionDelegate
    private val nodesByLevel = MutableIntObjectMap<SearchNode>()
    private var node = root
    private var assignment: ExactLiraAssignment? = null
    private var outcome: ComponentCheck? = null
    private var unconsumedLpPoint: List<BigFraction>? = null
    private var retainedLpPoint: List<BigFraction>? = null
    private var retainedFloatPoint: DoubleArray? = null
    private var useSourcePolarityAtOpening = false
    private var crashViolatedLogicalsAtOpening = false
    private var firstNumericalQuery = true
    private var deferPartialNumericalChecks = false
    private var partialNumericalCheckDeferred = false
    private var sourceCheckedPoint: List<BigFraction>? = null
    private var sourceCheckedTrailPrefix = 0
    private var floatSourceCheckedPoint: DoubleArray? = null
    private var floatSourceCheckedTrailPrefix = 0
    private var candidate: List<BigFraction>? = null
        set(value) {
            field = value
            unconsumedLpPoint = null
            if (systemDelegate.isInitialized()) system.core.resetGmiAttempt()
        }
    private var dirty = true
    private var useIntegerDifference = false
    private var integerDifference: IntegerDifferencePropagation? = null
    private var useRealDifference = false
    private var realDifference: DifferencePropagation? = null
    private var publishedIntegerBoundLevel: Int? = null
    private var sourceInstalled = false
    private var solveContext = LpSolveContext.Production
    private var lpTuning = LpTuning.DEFAULT
    private var solveStop: ExecutionControl? = null
    private var operationStop = ExecutionControl.Never
    private var operationAccounting: WorkMeter? = null
    private var parentStop = ExecutionControl.Never
    private var pollContextStop = true
    private val lpStop = LinearOperationCancellation({ operationStop }) {
        pollContextStop && context?.cancelled() == true
    }
    internal var operationBudgetExhausted = false
        private set
    private val arithmeticRows = preparedSource.arithmeticRows
    private val arithmeticVariables = preparedSource.arithmeticVariables
    private val branchNames = HashMap<SourceBoundAtom, SearchDecision>()
    private var context: SearchContext? = null

    private val pointHints = ExactLiraPointHints(
        model = model,
        preparedRows = preparedRows,
        exactForms = exactForms,
        bools = bools,
        disjunctOwner = disjunctOwner,
        operationStop = { operationStop },
        operationAccounting = { operationAccounting },
        parentStop = { parentStop },
        observeStage = { stage -> observeCompleteStage(stage) },
    )

    private val partialLinear = PartialLinearPropagation(
        model = model,
        rowIndex = rowIndex,
        bools = bools,
        boolLevels = boolLevels,
        coreProvider = { system.core },
        lpProvider = { lp },
    )

    private val lpDelegate: Lazy<LpPropagator> = lazy {
        LpPropagator(
            object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
                override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                    accept(decision, context)
                override fun propagate(context: SearchContext): ComponentResult = relax(context)
                override fun check(context: SearchContext): ComponentCheck = outcome ?: ComponentCheck.Indeterminate
                override fun nextBranch(context: SearchContext): List<SearchDecision>? = branch(context)
                override fun retract(decisionLevel: Int) = retractSource(decisionLevel)
            },
            effort = {
                LpEffortProfile(
                    pricing = LpPricingOptions(crashViolatedLogicals = crashViolatedLogicalsAtOpening),
                    continuation = solveContext.continuationLimits,
                )
            },
            solveContext = solveContext,
            cancellation = lpStop,
            certificationObserver = object : LpCertificationObserver {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    if (cost is LpCertifierCost.Metered) chargeRelaxation(cost.work)
                    primaryLpObserver?.observe(certifier, success, cost)
                }
                override fun observeExactInput(accepted: Boolean) {
                    primaryLpObserver?.observeExactInput(accepted)
                }
                override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) {
                    reduction.observeSearch(metrics.workOps)
                    primaryLpObserver?.observeSolve(metrics, component)
                }
                override fun observePhase(metrics: LpPhaseMetrics) {
                    primaryLpObserver?.observePhase(metrics)
                }
                override fun observeBasisVerification(metrics: ExactBasisMetrics) {
                    chargeRelaxation(metrics.work)
                    primaryLpObserver?.observeBasisVerification(metrics)
                }
                override fun observeContinuation(metrics: ExactContinuationMetrics) {
                    chargeRelaxation(metrics.work)
                    primaryLpObserver?.observeContinuation(metrics)
                    smtStats?.observeContinuation(metrics)
                }
                override fun observeContinuationRejection(key: String, count: Long) {
                    primaryLpObserver?.observeContinuationRejection(key, count)
                    smtStats?.observeContinuationRejection(key, count)
                }
            },
        )
    }
    private val lp: LpPropagator by lpDelegate

    private fun chargeRelaxation(work: Long) {
        lpStop.charge(work)
        reduction.observeSearch(work)
    }

    private val systemDelegate = lazy {
        LiveQfLraSystem(
            source = model,
            lp = lp,
            rowForms = exactForms,
            strictMargin = model.numIntVars == 0,
            preparationStop = lpStop,
            solveContext = { solveContext },
            lpTuning = lpTuning,
            onWork = { smtStats?.observeSourceLp(it) },
        ).also { created ->
            if (mixedPointCompletion) created.core.enableMixedPointCompletion()
            if (tableauGmiRequested && model.numIntVars > 0) created.core.enableTableauGmi()
        }
    }
    private val system by systemDelegate

    internal fun solveWith(context: LpSolveContext, lpTuning: LpTuning = LpTuning.DEFAULT) {
        check(this.context == null)
        solveContext = context
        this.lpTuning = lpTuning
    }

    internal fun useSolveStop(stop: ExecutionControl?) {
        check(context == null)
        solveStop = stop
    }

    internal val lpMetrics get() = lp.metrics

    internal fun observeWith(stats: SmtStatsSink) {
        smtStats = stats
    }

    internal fun observePrimaryLpWith(observer: LpCertificationObserver) {
        check(context == null && primaryLpObserver == null)
        primaryLpObserver = observer
    }

    internal val defaultPointHintsRetired: Boolean get() = pointHints.defaultRetired

    internal fun useMixedPointCompletion() {
        check(context == null)
        mixedPointCompletion = true
        if (systemDelegate.isInitialized()) system.core.enableMixedPointCompletion()
    }

    internal fun useTableauGmi() {
        check(context == null)
        if (model.numIntVars > 0) {
            tableauGmiRequested = true
            if (systemDelegate.isInitialized()) system.core.enableTableauGmi()
        }
    }

    internal fun useDefaultDisjunctionHints() {
        check(context == null)
        pointHints.defaultDisjunctionHints = model.numIntVars > 0 || model.numRealVars > 0
    }

    internal fun observeCompleteTraversal() {
        check(context == null && !completeTraversalObserved)
        completeTraversalObserved = true
        smtStats?.observeCompleteSearchBooleans(bools.size, unassignedBooleans)
        observeCompleteStage("OPENING")
    }

    internal fun deferAlternatePartialNumericalChecks() {
        check(context == null && completeTraversalObserved && model.numIntVars == 0)
        deferPartialNumericalChecks = true
    }

    internal fun useSourcePolarityForOpeningPoint() {
        check(context == null && completeTraversalObserved && model.numIntVars == 0)
        useSourcePolarityAtOpening = true
    }

    internal fun useViolatedLogicalCrashAtOpening() {
        check(context == null && completeTraversalObserved && model.numIntVars == 0)
        crashViolatedLogicalsAtOpening = true
    }

    internal fun partialPointHints(
        stop: ExecutionControl,
        defaultOpening: Boolean = false,
    ): Pair<IntArray, SearchCandidateHints>? {
        check(context == null)
        return pointHints.prepare(stop, defaultOpening, { context }, { dirty })
    }

    internal fun partialPointHintAvailable(): Boolean = pointHints.available(context, dirty)

    internal fun releasePartialPointHints() = pointHints.release()

    internal fun usePartialLinearPropagation() {
        val current = context
        check(current == null || current.decisionLevel == 0)
        partialLinear.enabled = true
    }

    internal fun useIncrementalLinearPropagation() {
        useIncrementalSourceRows()
        partialLinear.incrementalAffine = true
    }

    internal fun useIntegerDifferenceStructure() {
        check(context == null)
        useIntegerDifference = true
    }

    internal fun useRealDifferenceStructure() {
        check(context == null)
        useRealDifference = true
    }

    internal val prefersRelativeIntegerBranches: Boolean get() = integerDifference?.hasRelativeBranches == true

    internal fun useIncrementalSourceRows() {
        usePartialLinearPropagation()
        reusePartialLinearDeclines()
        incrementalSourceRows = true
        partialLinear.incrementalSourceRows = true
    }

    internal fun reusePartialLinearDeclines() {
        check(context == null || context?.decisionLevel == 0)
        partialLinear.cacheDeclines = true
    }

    init {
        require(preparedSource.validated || model.supportsExactLira() || model.supportsExactLra()) {
            "unsupported exact linear component"
        }
        nodesByLevel.put(0, root)
        for ((index, factor) in model.factors.withIndex()) {
            if ((factor.linearForm as? LinearForm.Disjunction)?.rows?.isEmpty() == true) {
                disjunctionAtoms[index] = emptyList()
            }
        }
    }

    override fun initialize(context: SearchContext): ComponentResult {
        check(this.context == null) { "a theory component belongs to one immutable source session" }
        this.context = context
        val contextStop = context.executionControls.cancellation
        parentStop = solveStop ?: contextStop
        pollContextStop = solveStop != null && solveStop !== contextStop
        beginOperation()
        return try {
            val differenceFragment = if (useIntegerDifference && model.numRealVars == 0 &&
                solveContext.certificationPolicy === ProductionLpCertificationPolicy
            ) {
                differenceFragmentOf(model.factors, model.numIntVars, model.intBounds, complete = true, stop = lpStop)
            } else null
            integerDifference = differenceFragment?.let {
                IntegerDifferencePropagation.prepare(it, model.numBoolVars, finiteIntVars.isEmpty(), lpStop)
            }
            val realDifferenceFragment = if (useRealDifference && model.numIntVars == 0 && model.numRealVars > 0 &&
                solveContext.certificationPolicy === ProductionLpCertificationPolicy
            ) {
                realDifferenceFragmentOf(
                    model.factors, model.numRealVars, model.realLower, model.realUpper, complete = true, stop = lpStop,
                )
            } else null
            realDifference = realDifferenceFragment?.let {
                DifferencePropagation.prepare(it, model.numBoolVars, lpStop)
            }
            if ((integerDifference != null || realDifference != null) && pointHints.hasRows) {
                pointHints.retireDefault(smtStats)
            }
            val needsLp = (integerDifference == null && realDifference == null) || finiteIntVars.isNotEmpty()
            if ((needsLp && !installSource()) || operationStop()) {
                ComponentResult.Indeterminate
            } else {
                val initialized = lp.initialize(context)
                when {
                    operationStop() -> ComponentResult.Indeterminate
                    differenceFragment != null && initialized is ComponentResult.Consistent ->
                        publishIntegerDifferenceRootBounds(
                            differenceFragment, model.intBounds, finiteIntVars, context, lpStop,
                        )
                    else -> initialized
                }
            }
        } finally {
            endOperation(context)
        }
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (extendsBooleanTrailOnly(decision, context) && !parentStop.pollStop()) {
            operationBudgetExhausted = false
            context.executionControls.beginOperation()
            return lp.assertWithin(decision, context, parentStop)
        }
        beginOperation()
        return try {
            if (operationStop()) {
                ComponentResult.Indeterminate
            } else {
                if (decision is SearchDecision.Theory &&
                    !isDeferredDifferenceBranch(decision) &&
                    (!installSource() || !lp.atLevel(context.decisionLevel, lpStop))
                ) return ComponentResult.Indeterminate
                val result = lp.assertWithin(decision, context, operationStop)
                if (operationStop()) ComponentResult.Indeterminate else result
            }
        } finally {
            endOperation(context)
        }
    }

    // These notifications run no arithmetic, so a share of the parent's deadline cannot expire before the parent does.
    // A custom allowance may stop on anything and the last assignment opens complete reasoning; both keep an operation.
    private fun extendsBooleanTrailOnly(decision: SearchDecision, context: SearchContext): Boolean =
        decision is SearchDecision.Bool && unassignedBooleans > 1 && context.executionControls.allowanceSharesDeadline

    private fun isDeferredDifferenceBranch(decision: SearchDecision.Theory): Boolean {
        if (sourceInstalled) return false
        val registered = decision.decision as? RegisteredTheoryDecision ?: return false
        val bound = registered.payload as? SourceBoundAtom ?: return false
        return integerDifference?.covers(bound) == true
    }

    private fun acceptDifferenceImplication(
        literal: Int,
        explanation: SearchExplanation,
        context: SearchContext,
    ): ComponentResult {
        val implied = context.imply(literal, explanation)
        // Registered theory atoms arrive through the trail's assertion queue.
        return if (implied is ComponentResult.Consistent && Lit.variable(literal) in bools.indices) {
            accept(SearchDecision.Bool(literal), context)
        } else {
            implied
        }
    }

    override fun propagate(context: SearchContext): ComponentResult = lp.propagate(context)

    override fun check(context: SearchContext): ComponentCheck = if (finiteIntVars.any { variable ->
            context.intLowerBound(variable) == null ||
                context.intLowerBound(variable) != context.intUpperBound(variable)
        }
    ) {
        ComponentCheck.Indeterminate
    } else {
        lp.check(context)
    }

    override fun shareSourcePredicates(context: SearchContext): ComponentResult {
        beginOperation()
        return try {
            if (operationStop()) return ComponentResult.Indeterminate
            val rows = agreementSourceRows(context, candidate)
                ?: return if (operationStop()) ComponentResult.Indeterminate else ComponentResult.Consistent
            for (row in rows) {
                if (row.columns.any { it in sourceRealCount until model.numRealVars }) continue
                operationAccounting?.charge(row.columns.size.toLong() + 1L)
                if (operationStop()) return ComponentResult.Indeterminate
                val terms = row.columns.indices.map { sourceBoundTerm(row.columns[it], row.coefficients[it]) }
                val atom = SourceBoundAtom.rationalSplit(context, terms, row.rhs, row.strict)
                    ?: return agreementDeclined(context)
                if (context.boolValue(atom.positive.literal ushr 1) != (atom.positive.literal and 1 == 0)) {
                    val result = context.publish(SearchDecision.Theory(atom.positive))
                    if (result != ComponentResult.Consistent) return result
                }
            }
            ComponentResult.Consistent
        } finally {
            endOperation(context)
        }
    }

    override fun checkSourceCoordinates(model: AssembledSearchModel, context: SearchContext): ComponentCheck {
        beginOperation()
        return try {
            if (outcome != ComponentCheck.Feasible || operationStop() || !context.consumeCheck()) {
                return ComponentCheck.Indeterminate
            }
            val point = ArrayList<BigFraction>(this.model.numRealVars + this.model.numIntVars)
            for (variable in 0 until this.model.numRealVars) {
                if (variable >= sourceRealCount) {
                    point += candidate?.get(variable) ?: return coordinateDeclined(context)
                    continue
                }
                operationAccounting?.charge(1L)
                if (operationStop()) return ComponentCheck.Indeterminate
                val id = SourceRealId(variable)
                if (model.valueOf(SearchExactAlgebraicRealValue(id)) != null ||
                    model.valueOf(SearchExactRealExpressionValue(id)) != null
                ) {
                    return coordinateDeclined(context)
                }
                point += model.valueOf(SearchExactRealValue(id)) ?: return coordinateDeclined(context)
            }
            for (variable in 0 until this.model.numIntVars) {
                operationAccounting?.charge(1L)
                if (operationStop()) return ComponentCheck.Indeterminate
                point += model.valueOf(SearchExactIntValue(SourceIntId(variable)))?.asFraction()
                    ?: return coordinateDeclined(context)
            }
            operationAccounting?.charge(point.size.toLong() + 1L)
            if (operationStop()) return ComponentCheck.Indeterminate
            val rows = agreementSourceRows(context, point) ?: return coordinateDeclined(context)
            operationAccounting?.charge(rows.sumOf { it.columns.size.toLong() + 1L })
            val arithmetic = MixedPointArithmetic(lpStop)
            if (!lpStop() && arithmetic.satisfies(point, rows) && !lpStop()) {
                ComponentCheck.Feasible
            } else if (operationStop() || lpStop()) {
                ComponentCheck.Indeterminate
            } else {
                coordinateDeclined(context)
            }
        } finally {
            endOperation(context)
        }
    }

    private fun agreementSourceRows(
        context: SearchContext,
        pointForDisequalities: List<BigFraction>? = null,
    ): List<ExactRationalInequality>? {
        operationAccounting?.charge(model.numIntVars.toLong() + model.numRealVars + preparedRows.size + 1L)
        if (operationStop()) return null
        val bounded = node.withPublishedBounds(model.numIntVars, context::intLowerBound, context::intUpperBound)
        return reduction.sourceRows(bools, bounded, lpStop, pointForDisequalities = pointForDisequalities)
    }

    private fun coordinateDeclined(context: SearchContext): ComponentCheck {
        if (!operationStop()) context.executionControls.reportStop(SearchStopCause.RepresentationDecline)
        return ComponentCheck.Indeterminate
    }

    private fun agreementDeclined(context: SearchContext): ComponentResult {
        if (!operationStop()) context.executionControls.reportStop(SearchStopCause.RepresentationDecline)
        return ComponentResult.Indeterminate
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        beginOperation()
        return try {
            if (operationStop()) {
                outcome = ComponentCheck.Indeterminate
                null
            } else {
                val branches = integerDifference?.nextBranch(context, lpStop) ?: lp.nextBranch(context)
                if (operationStop()) {
                    outcome = ComponentCheck.Indeterminate
                    null
                } else {
                    branches
                }
            }
        } finally {
            endOperation(context)
        }
    }

    override fun retract(decisionLevel: Int) = lp.retract(decisionLevel)

    override fun onRestart(context: SearchContext) {
        if (systemDelegate.isInitialized()) system.core.clearFloatCandidate()
        pointHints.clearActive()
        lp.onRestart(context)
    }

    override fun close() {
        integerDifference?.close()
        integerDifference = null
        realDifference = null
        partialLinear.release()
        retainedLpPoint = null
        retainedFloatPoint = null
        sourceCheckedPoint = null
        sourceCheckedTrailPrefix = 0
        floatSourceCheckedPoint = null
        floatSourceCheckedTrailPrefix = 0
        rowIndex.releaseRecheckBuffers()
        if (systemDelegate.isInitialized()) system.releasePoint()
        pointHints.release()
        closeSourceLpOwners(
            listOfNotNull(
                if (lpDelegate.isInitialized()) lp else null,
                if (reductionDelegate.isInitialized()) reduction else null,
            ),
        )
    }

    private fun registerDisjunction(index: Int, context: SearchContext): List<DisjunctAtom>? {
        val rows = model.factors[index].linearRows
        val disjuncts = ArrayList<DisjunctAtom>(rows.size)
        for ((rowOffset, row) in rows.withIndex()) {
            val address = RowAddress(index, rowOffset)
            disjuncts += registerDisjunct(row, context, address) ?: return null
        }
        disjunctionAtoms[index] = disjuncts
        return disjuncts
    }

    private fun nameableDisjunct(row: LinearRow): Boolean {
        if (row.booleanVariables().isNotEmpty() || (0 until row.size).any { term ->
                val ref = row.ref(term)
                Term.isReal(ref) && Term.realVar(ref) >= sourceRealCount
            }
        ) {
            return false
        }
        val comparison = row.exactComparison(model.numRealVars, truth = true) { false }
        return comparison.ordered.isNotEmpty() && (comparison.op == LinearOp.LE || comparison.op == LinearOp.GE)
    }

    private fun sourceBoundTerm(column: Int, coefficient: BigFraction): SourceBoundTerm {
        val source = if (column < model.numRealVars) {
            SearchRealValue(column)
        } else {
            SearchIntValue(column - model.numRealVars)
        }
        return SourceBoundTerm(source, coefficient)
    }

    private fun registerDisjunct(row: LinearRow, context: SearchContext, address: RowAddress): DisjunctAtom? {
        if (!nameableDisjunct(row)) {
            val atom = context.registerAtom(
                NamedDisjunctDecision(disjunctOwner, address, holds = true),
                NamedDisjunctDecision(disjunctOwner, address, holds = false),
            ) ?: return null
            return DisjunctAtom(atom.positive, atom.negative, address)
        }
        val comparison = row.exactComparison(model.numRealVars, truth = true) { false }
        val ordered = comparison.ordered
        val terms = List(ordered.size) { sourceBoundTerm(ordered.columnAt(it), ordered.coefficientAt(it)) }
        // An integral activity has no value strictly between consecutive integers, so the row and its
        // complement are both non-strict and share their names with source integer branching.
        var integral = !comparison.strict
        if (integral) {
            for (index in 0 until ordered.size) {
                if (ordered.columnAt(index) < model.numRealVars || !ordered.coefficientAt(index).isInteger) {
                    integral = false
                    break
                }
            }
        }
        return when (comparison.op) {
            LinearOp.LE -> {
                val split = if (integral) {
                    SourceBoundAtom.integerSplit(context, terms, comparison.bound)
                } else {
                    SourceBoundAtom.rationalSplit(context, terms, comparison.bound, comparison.strict)
                }
                split?.let { DisjunctAtom(it.positive, it.negative, address) }
            }

            LinearOp.GE -> {
                val split = if (integral) {
                    val ceiling = comparison.bound.ceilInteger()
                    SourceBoundAtom.integerSplit(context, terms, (ceiling - BIG_ONE).asFraction())
                } else {
                    SourceBoundAtom.rationalSplit(context, terms, comparison.bound, !comparison.strict)
                }
                split?.let { DisjunctAtom(it.negative, it.positive, address) }
            }

            // An equality is two bounds and a disequality a union of two, so neither is one exact pair.
            LinearOp.EQ, LinearOp.NE -> null
        }
    }

    // The shared engine sees each disjunct only as an atom, so the disjunction itself is held here; a
    // learned clause carrying it could be forgotten by a database reduction. Reports whether it implied a disjunct,
    // whose row reaches this component only when the engine delivers the implication.
    private fun enforceDisjunctions(context: SearchContext): ComponentResult {
        impliedDisjunct = false
        for ((factorIndex, disjuncts) in disjunctionAtoms) {
            val rows = model.factors[factorIndex].linearRows
            if (rows.any { pureBoolRowHolds(it, bools) == true }) continue
            if (disjuncts.any { context.truth(it.holds) == true }) continue
            val undecided = disjuncts.filter {
                context.truth(it.holds) == null && pureBoolRowHolds(rows[it.address.row], bools) != false
            }
            if (undecided.size > 1) continue
            val open = undecided.singleOrNull()
            val reason = disjunctionReason(rows, disjuncts, open, context) ?: return ComponentResult.Indeterminate
            if (open == null) {
                smtStats?.observeConflict(reason.literals.size)
                outcome = ComponentCheck.Infeasible(reason)
                return ComponentResult.Conflict(reason)
            }
            val implied = context.imply(open.holds.literal, reason)
            if (implied !is ComponentResult.Consistent) return implied
            impliedDisjunct = true
        }
        return ComponentResult.Consistent
    }

    private fun disjunctionReason(
        rows: List<LinearRow>,
        disjuncts: List<DisjunctAtom>,
        open: DisjunctAtom?,
        context: SearchContext,
    ): SearchExplanation? {
        val leaves = ArrayList<SearchAtomPremise>(disjuncts.size)
        for (disjunct in disjuncts) {
            if (disjunct === open) continue
            if (context.truth(disjunct.fails) == true) {
                leaves.add(SearchAtomPremise.Asserted(SearchDecision.Theory(disjunct.fails)))
            } else if (pureBoolRowHolds(rows[disjunct.address.row], bools) == false) {
                for (variable in rows[disjunct.address.row].booleanVariables()) {
                    leaves.add(
                        SearchAtomPremise.Asserted(
                            SearchDecision.Bool(Lit.make(variable, bools[variable] == LIRA_TRUE)),
                        ),
                    )
                }
            } else {
                leaves.add(SearchAtomPremise.Asserted(SearchDecision.Theory(disjunct.fails)))
            }
        }
        return context.explainAtoms(
            SearchAtomPremise.All(leaves),
            open?.let { SearchDecision.Theory(it.holds) },
        )
    }

    private fun isIndexGuardedResolved(guarded: IndexGuardedDisjunction, context: SearchContext): Boolean {
        val lo = context.intLowerBound(guarded.intVar) ?: return false
        val hi = context.intUpperBound(guarded.intVar) ?: return false
        return lo > guarded.value || hi < guarded.value ||
            (lo == guarded.value && hi == guarded.value && rowIndex.sourceAssertionLevels[guarded.preparedIndex] >= 0)
    }

    private fun disjunctionBranch(context: SearchContext): List<SearchDecision>? {
        var registered = false
        for ((index, factor) in model.factors.withIndex()) {
            if (factor.linearForm !is LinearForm.Disjunction) continue
            rowIndex.indexGuardedByFactor[index]?.let { if (isIndexGuardedResolved(it, context)) continue }
            rowIndex.boolGuardedByFactor[index]?.let { if (it.isResolved(bools)) continue }
            val rows = factor.linearRows
            if (rows.any { pureBoolRowHolds(it, bools) == true }) continue
            val disjuncts = disjunctionAtoms[index] ?: run {
                val created = registerDisjunction(index, context)
                if (created == null) {
                    outcome = ComponentCheck.Indeterminate
                    return null
                }
                registered = true
                created
            }
            if (disjuncts.any { context.truth(it.holds) == true }) continue
            val first = disjuncts.firstOrNull {
                context.truth(it.holds) == null && pureBoolRowHolds(rows[it.address.row], bools) != false
            }
            val open = if (first != null) {
                pointHints.preferredDisjunct(
                    factor = index,
                    disjuncts = disjuncts,
                    first = first,
                    context = context,
                    mixedPointCompletion = mixedPointCompletion,
                    exact = candidate,
                    numerical = if (systemDelegate.isInitialized()) system.core.currentFloatCandidate else null,
                    core = system.core,
                ) {
                    outcome = ComponentCheck.Indeterminate
                }
            } else {
                null
            }
            if (outcome != null) return null
            if (open != null) return listOf(SearchDecision.Theory(open.holds), SearchDecision.Theory(open.fails))
            val reason = disjunctionReason(rows, disjuncts, null, context)
            outcome = if (reason == null) {
                ComponentCheck.Indeterminate
            } else {
                smtStats?.observeConflict(reason.literals.size)
                ComponentCheck.Infeasible(reason)
            }
            return null
        }
        if (registered) captureCompleteWitness(candidate)
        return null
    }

    private fun accept(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (decision is SearchDecision.Bool && decision.literal ushr 1 !in bools.indices) {
            return ComponentResult.Consistent
        }
        assignment = null
        outcome = null
        candidate = null
        if (systemDelegate.isInitialized()) system.core.clearFloatCandidate()
        val priorHints = pointHints.snapshotValues()
        pointHints.clearActive()
        val wasDirty = dirty
        dirty = true
        when (decision) {
            is SearchDecision.Bool -> {
                val variable = decision.literal ushr 1
                if (incrementalSourceRows) rowIndex.markChangedSourceBoolean(variable)
                partialLinear.markBool(variable)
                val value = if (decision.literal and 1 == 0) LIRA_TRUE else FALSE
                val priorValue = bools[variable]
                if (priorValue == LIRA_UNASSIGNED) {
                    boolTrail.add(variable)
                    boolLevels[variable] = context.decisionLevel
                    unassignedBooleans--
                    if (completeTraversalObserved) {
                        smtStats?.observeCompleteSearchBooleans(bools.size, unassignedBooleans)
                    }
                } else if (priorValue != value) {
                    sourceCheckedPoint = null
                    floatSourceCheckedPoint = null
                }
                bools[variable] = value
                if (priorValue != LIRA_UNASSIGNED && priorValue != value) {
                    node = node.copy(
                        retainedReduction = null,
                        disequalityDirections = emptyMap(),
                        directionPremises = emptyMap(),
                    )
                } else if (node.retainedReduction != null) {
                    node = node.copy(retainedReduction = null)
                }
                if ((variable !in arithmeticVariables.indices || !arithmeticVariables[variable]) &&
                    !rowIndex.isBoolGuardVar(variable) &&
                    unassignedBooleans > 0
                ) {
                    nodesByLevel.put(context.decisionLevel, node)
                    dirty = wasDirty
                    if (!dirty) pointHints.restoreValues(priorHints, context.decisionLevel)
                    return ComponentResult.Consistent
                }
            }

            is SearchDecision.Theory -> when (val payload = decision.decision) {
                is RegisteredTheoryDecision -> {
                    val disjunct = payload.payload as? NamedDisjunctDecision
                    if (disjunct != null && disjunct.owner === disjunctOwner) {
                        if (context.atomLiteral(decision) == null) return ComponentResult.Indeterminate
                        if (incrementalSourceRows) rowIndex.markPendingAddress(disjunct.address)
                        sourceCheckedPoint = null
                        floatSourceCheckedPoint = null
                        node = node.copy(
                            rowAssertions = node.rowAssertions + (disjunct.address to payload),
                            retainedReduction = null,
                        )
                        nodesByLevel.put(context.decisionLevel, node)
                        return ComponentResult.Consistent
                    }
                    val privateDirection = payload.payload as? NamedPrivateDisequality
                    if (privateDirection != null && privateDirection.owner === disjunctOwner) {
                        if (context.atomLiteral(decision) == null) return ComponentResult.Indeterminate
                        if (incrementalSourceRows) rowIndex.markPendingAddress(privateDirection.address)
                        sourceCheckedPoint = null
                        floatSourceCheckedPoint = null
                        node = node.withDirection(privateDirection.address, privateDirection.direction).copy(
                            directionPremises = node.directionPremises +
                                (privateDirection.address to SearchAtomPremise.Asserted(decision)),
                            retainedReduction = null,
                        )
                        nodesByLevel.put(context.decisionLevel, node)
                        return ComponentResult.Consistent
                    }
                    val integer = payload.payload as? SearchIntegerBound
                    val atom = if (integer != null) {
                        markChangedIntVar(integer.variable, context.decisionLevel)
                        SourceBoundAtom.side(
                            listOf(SourceBoundTerm(SearchIntValue(integer.variable), BigFraction.ONE)),
                            integer.exactThreshold().asFraction(),
                            integer.upper,
                            operationStop,
                        ) ?: return ComponentResult.Indeterminate
                    } else {
                        (payload.payload as? SourceBoundPredicate)?.sourceBound ?: return ComponentResult.Consistent
                    }
                    if (context.atomLiteral(decision) == null) return ComponentResult.Indeterminate
                    branchNames[atom] = decision
                    if (isDeferredDifferenceBranch(decision)) {
                        node = node.copy(sourceBranches = node.sourceBranches + atom, retainedReduction = null)
                        nodesByLevel.put(context.decisionLevel, node)
                        return ComponentResult.Consistent
                    }
                    if (system.sourceTerms(atom) == null) return ComponentResult.Indeterminate
                    val branchRows = atom.sourceRows(model.numRealVars)
                    val retained = node.retainedReduction?.takeIf { reduced ->
                        reduced.budget.run(
                            branchRows,
                            model.numRealVars + model.numIntVars,
                            operationStop,
                        ) {
                            branchRows.all { row ->
                                reduced.system.transform(row).columns.all(reduced.system::boundedColumn)
                            }
                        } == true
                    }
                    node = node.copy(sourceBranches = node.sourceBranches + atom, retainedReduction = retained)
                    if (!system.assertAtom(atom, SearchAtomPremise.Asserted(decision))) {
                        return ComponentResult.Indeterminate
                    }
                    system.sourceTerms(atom)?.let {
                        partialLinear.markComparison(ExactOrderedTerms(it), context.decisionLevel)
                    }
                    if (node.assertedSourceBranchCount == node.sourceBranches.lastIndex) {
                        node = node.copy(assertedSourceBranchCount = node.sourceBranches.size)
                    }
                }
            }

            is SearchDecision.IntAtMost -> {
                if (integerDifference != null && publishedIntegerBoundLevel == null) {
                    publishedIntegerBoundLevel = context.decisionLevel
                }
                markChangedIntVar(decision.variable, context.decisionLevel)
                node = node.copy(retainedReduction = null)
            }

            is SearchDecision.IntAtLeast -> {
                if (integerDifference != null && publishedIntegerBoundLevel == null) {
                    publishedIntegerBoundLevel = context.decisionLevel
                }
                markChangedIntVar(decision.variable, context.decisionLevel)
                node = node.copy(retainedReduction = null)
            }

            is SearchDecision.IntEqual -> {
                if (integerDifference != null && publishedIntegerBoundLevel == null) {
                    publishedIntegerBoundLevel = context.decisionLevel
                }
                markChangedIntVar(decision.variable, context.decisionLevel)
                node = node.copy(retainedReduction = null)
            }
        }
        nodesByLevel.put(context.decisionLevel, node)
        return ComponentResult.Consistent
    }

    private fun markChangedIntVar(variable: Int, decisionLevel: Int) {
        partialLinear.markChangedIntVar(variable, decisionLevel)
        rowIndex.markChangedIntVar(variable)
    }

    private fun installSource(): Boolean {
        if (sourceInstalled) return true
        return system.install().also { sourceInstalled = it }
    }

    private fun assertSource(context: SearchContext): Boolean {
        val previousVisits = sourceRowVisits
        return try {
            assertSourceWithin(context)
        } finally {
            if (completeTraversalObserved && incrementalSourceRows) {
                smtStats?.observeCompleteSearchStage("INCREMENTAL_SOURCE_ROW", sourceRowVisits - previousVisits)
            }
        }
    }

    private fun assertSourceWithin(context: SearchContext): Boolean {
        if (!installSource()) return false
        val currentDepth = lp.state?.depth ?: return false
        if (currentDepth > context.decisionLevel && !lp.atLevel(context.decisionLevel, lpStop)) return false
        val baseDepth = lp.state?.depth ?: return false
        val rootFixings = if (incrementalSourceRows && context.decisionLevel == 0) {
            sourceRootFixings() ?: return false
        } else {
            null
        }
        val refreshRoot = rootFixings != null && rootFixings != assertedRootFixings
        if (refreshRoot) partialLinear.markAll()
        val selected = if (incrementalSourceRows) {
            rowIndex.sourceRowsToAssert(refreshRoot, node, bools, operationAccounting, lpStop) ?: return false
        } else {
            StaticSourceRowIndex.ALL_SOURCE_ROWS_SENTINEL
        }
        val rowCount = if (selected === StaticSourceRowIndex.ALL_SOURCE_ROWS_SENTINEL) {
            preparedRows.size
        } else {
            selected.size
        }
        val disequalities = ArrayList<PendingDisequality>()
        val baseComparisons = ArrayList<PremisedSmtComparison>()
        val baseIndices = IntArrayList()
        val scopedComparisons = ArrayList<PremisedSmtComparison>()
        val scopedIndices = IntArrayList()
        var maxScopedLevel = baseDepth
        val splitByLevel = baseDepth < context.decisionLevel
        for (position in 0 until rowCount) {
            val index = if (selected === StaticSourceRowIndex.ALL_SOURCE_ROWS_SENTINEL) position else selected[position]
            if (incrementalSourceRows) operationAccounting?.charge(1)
            if (lpStop.poll()) return false
            sourceRowVisits++
            val prepared = preparedRows[index]
            // Resolved source inputs stay fixed until the LP scope containing their assertion is popped.
            // A changed root fixing can simplify an already asserted source expression.
            if (rowIndex.sourceAssertionLevels[index] >= 0 &&
                (context.decisionLevel > 0 || (incrementalSourceRows && !refreshRoot))
            ) {
                continue
            }
            val address = prepared.address
            val boolGuard = rowIndex.boolGuardedByFactor[address.factor]
            val asserted = node.rowAssertions[address]
            if (boolGuard != null) {
                if (index != boolGuard.payloadPreparedIndex || !boolGuard.isActive(bools)) continue
            } else if (prepared.disjunction && asserted == null) {
                continue
            }
            val truth = node.rowTruth(prepared, bools) ?: continue
            val comparison = prepared.form.comparison(truth) { bools[it] == LIRA_TRUE }
            val leaves = prepared.booleans.map { variable ->
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(variable, bools[variable] == LIRA_TRUE)))
            }.toMutableList<SearchAtomPremise>()
            if (boolGuard != null) {
                for (lit in boolGuard.activeLits) {
                    leaves += SearchAtomPremise.Asserted(SearchDecision.Bool(lit))
                }
            }
            if (asserted != null) leaves += SearchAtomPremise.Asserted(SearchDecision.Theory(asserted))
            val premise = SearchAtomPremise.All(leaves)
            if (comparison.op == LinearOp.NE) {
                if (incrementalSourceRows) rowIndex.markPendingDisequality(index)
                disequalities += PendingDisequality(index, address, comparison, premise)
            } else if (!splitByLevel) {
                baseComparisons += PremisedSmtComparison(comparison, premise)
                baseIndices.add(index)
            } else {
                val premiseLevel = sourceRowPremiseLevel(prepared, boolGuard, asserted, context.decisionLevel)
                if (premiseLevel <= baseDepth) {
                    baseComparisons += PremisedSmtComparison(comparison, premise)
                    baseIndices.add(index)
                } else {
                    scopedComparisons += PremisedSmtComparison(comparison, premise)
                    scopedIndices.add(index)
                    if (premiseLevel > maxScopedLevel) maxScopedLevel = premiseLevel
                }
            }
        }
        if (rowIndex.indexGuardedDisjunctions.isNotEmpty() &&
            (rowIndex.changedIntVars.all || rowIndex.changedIntVars.size > 0)
        ) {
            val checkAll = rowIndex.changedIntVars.all
            val varCount = if (checkAll) model.numIntVars else rowIndex.changedIntVars.size
            for (pos in 0 until varCount) {
                val intVar = if (checkAll) pos else rowIndex.changedIntVars[pos]
                val entries = rowIndex.indexGuardedByIntVar[intVar] ?: continue
                val lo = context.intLowerBound(intVar) ?: continue
                val hi = context.intUpperBound(intVar) ?: continue
                if (lo != hi) continue
                val lowerPremise = context.intLowerBoundPremise(intVar)
                val upperPremise = context.intUpperBoundPremise(intVar)
                if (lowerPremise === SearchAtomPremise.Unavailable || upperPremise === SearchAtomPremise.Unavailable) {
                    continue
                }
                for (guarded in entries) {
                    if (guarded.value != lo || rowIndex.sourceAssertionLevels[guarded.preparedIndex] >= 0) continue
                    if (lpStop.poll()) return false
                    val prepared = preparedRows[guarded.preparedIndex]
                    val comparison = prepared.form.comparison(true) { bools[it] == LIRA_TRUE }
                    val item = PremisedSmtComparison(
                        comparison,
                        SearchAtomPremise.All(listOf(lowerPremise, upperPremise)),
                    )
                    if (!splitByLevel) {
                        baseComparisons += item
                        baseIndices.add(guarded.preparedIndex)
                    } else {
                        scopedComparisons += item
                        scopedIndices.add(guarded.preparedIndex)
                        maxScopedLevel = context.decisionLevel
                    }
                }
            }
        }
        if (baseComparisons.isNotEmpty() && !assertComparisonBatch(baseComparisons, baseIndices, baseDepth)) {
            return false
        }
        if (lp.state?.conflict != null) return true
        if (scopedComparisons.isNotEmpty()) {
            if (!lp.atLevel(maxScopedLevel, lpStop)) return false
            if (!assertComparisonBatch(scopedComparisons, scopedIndices, maxScopedLevel)) return false
            if (lp.state?.conflict != null) return true
        }
        if (node.assertedSourceBranchCount < node.sourceBranches.size) {
            if (!lp.atLevel(context.decisionLevel, lpStop)) return false
            for (index in node.assertedSourceBranchCount until node.sourceBranches.size) {
                val atom = node.sourceBranches[index]
                val premise = SearchAtomPremise.Asserted(branchNames[atom] ?: return false)
                if (!system.assertAtom(atom, premise)) return false
                system.sourceTerms(atom)?.let {
                    partialLinear.markComparison(ExactOrderedTerms(it), context.decisionLevel)
                }
                node = node.copy(assertedSourceBranchCount = index + 1)
            }
            if (lp.state?.conflict != null) return true
        }
        if (model.numIntVars > 0) {
            if (!lp.atLevel(context.decisionLevel, lpStop)) return false
            when (assertPublishedBounds(context)) {
                is LpBoundBatchResult.Declined -> return false
                is LpBoundBatchResult.Conflict -> return true
                is LpBoundBatchResult.Applied -> Unit
            }
        }
        if (disequalities.isNotEmpty()) {
            if (!lp.atLevel(context.decisionLevel, lpStop)) return false
            if (!assertDisequalities(disequalities, context.decisionLevel)) return false
        }
        if (incrementalSourceRows) rowIndex.pendingSourceRows.clear()
        rowIndex.changedIntVars.clear()
        // Fixings discovered by this pass must trigger substitution in a later pass.
        if (rootFixings != null) assertedRootFixings = rootFixings
        nodesByLevel.put(context.decisionLevel, node)
        return true
    }

    private fun assertComparisonBatch(
        comparisons: List<PremisedSmtComparison>,
        indices: IntArrayList,
        level: Int,
    ): Boolean = system.assertComparisons(comparisons, lpStop) { index ->
        val source = indices[index]
        rowIndex.recordAsserted(source, level)
        partialLinear.markComparison(comparisons[index].comparison.ordered, level)
    }

    private fun sourceRowPremiseLevel(
        prepared: PreparedSourceRow,
        boolGuard: BoolGuardedDisjunction?,
        asserted: RegisteredTheoryDecision?,
        fallbackLevel: Int,
    ): Int {
        if (asserted != null) return fallbackLevel
        var level = 0
        for (variable in prepared.booleans) {
            val varLevel = boolLevels[variable]
            if (varLevel < 0) return fallbackLevel
            if (varLevel > level) level = varLevel
        }
        if (boolGuard != null) {
            for (lit in boolGuard.activeLits) {
                val varLevel = boolLevels[Lit.variable(lit)]
                if (varLevel < 0) return fallbackLevel
                if (varLevel > level) level = varLevel
            }
        }
        return minOf(level, fallbackLevel)
    }

    private fun sourceRootFixings(): List<BigFraction?>? {
        val state = lp.state ?: return null
        val fixed = ArrayList<BigFraction?>(model.numRealVars + model.numIntVars)
        for (column in 0 until model.numRealVars + model.numIntVars) {
            operationAccounting?.charge(1)
            if (lpStop.poll()) return null
            val lower = state.activeSide(column, false)?.side
            val upper = state.activeSide(column, true)?.side
            fixed += if (lower != null && upper != null && !lower.strict && !upper.strict &&
                lower.number.value == upper.number.value && lower.premises == null && upper.premises == null
            ) {
                lower.number.value
            } else {
                null
            }
        }
        return fixed
    }

    private class PendingDisequality(
        val index: Int,
        val address: RowAddress,
        val comparison: ExactComparison,
        val premise: SearchAtomPremise,
    )

    private fun assertDisequalities(disequalities: List<PendingDisequality>, decisionLevel: Int): Boolean {
        if (disequalities.isEmpty()) return true
        val directions = node.disequalityDirections.toMutableMap()
        val premises = node.directionPremises.toMutableMap()
        var changed = false
        try {
            for (item in disequalities) {
                val address = item.address
                val comparison = item.comparison
                val side = if (comparison.ordered.isEmpty()) {
                    DerivedDisequalitySide(LinearOp.LE, SearchAtomPremise.All(emptyList()))
                } else {
                    directions[address]?.let {
                        DerivedDisequalitySide(it, premises.getValue(address))
                    } ?: system.disequalitySide(comparison) ?: continue
                }
                directions[address] = side.direction
                premises[address] = side.premise
                changed = true
                if (!system.assertComparison(
                        comparison,
                        side.direction,
                        SearchAtomPremise.All(listOf(item.premise, side.premise)),
                    )
                ) {
                    return false
                }
                rowIndex.recordAsserted(item.index, decisionLevel, disequality = true)
                partialLinear.markComparison(comparison.ordered, decisionLevel)
            }
            return true
        } finally {
            // Retain the attempted prefix on interruption without mutating an ancestor's snapshot.
            if (changed) node = node.copy(disequalityDirections = directions, directionPremises = premises)
        }
    }

    private fun assertPublishedBounds(context: SearchContext): LpBoundBatchResult {
        if (model.numIntVars == 0) return lp.assertBounds(emptyList())
        val bounds = ArrayList<LpPremisedBound>()
        for (integer in 0 until model.numIntVars) {
            if (lpStop.poll()) return LpBoundBatchResult.Declined(0)
            val column = model.numRealVars + integer
            context.intLowerBound(integer)?.let { value ->
                bounds += LpPremisedBound(
                    column, false, ExactLpSide(ExactLpNumber.of(value)), context.intLowerBoundPremise(integer),
                )
            }
            context.intUpperBound(integer)?.let { value ->
                bounds += LpPremisedBound(
                    column, true, ExactLpSide(ExactLpNumber.of(value)), context.intUpperBoundPremise(integer),
                )
            }
        }
        return lp.assertBounds(bounds)
    }

    private fun relax(context: SearchContext): ComponentResult {
        beginOperation()
        return try {
            relaxWithin(context)
        } finally {
            endOperation(context)
        }
    }

    private fun beginOperation() {
        operationBudgetExhausted = false
        val controls = checkNotNull(context).executionControls
        controls.beginOperation()
        operationStop = controls.operationAllowance(parentStop)
        operationAccounting = operationStop.accounting
        lpStop.begin()
        pointHints.beginOperation()
    }

    private fun endOperation(context: SearchContext) {
        lpStop.end()
        pointHints.endOperation()
        if (operationStop() && !context.cancelled()) {
            operationBudgetExhausted = true
            context.executionControls.reportStop(SearchStopCause.OperationAllowance)
        }
        operationStop = parentStop
        operationAccounting = parentStop.accounting
    }

    private fun relaxWithin(context: SearchContext): ComponentResult {
        if (operationStop()) return ComponentResult.Indeterminate
        if (!dirty) return ComponentResult.Consistent
        if (systemDelegate.isInitialized()) system.core.clearFloatCandidate()
        pointHints.clearActive()
        // Root publications precede their delivery to components during shared initialization.
        if (context.decisionLevel == 0 && unassignedBooleans > 0 &&
            bools.indices.all { context.boolValue(it) != null }
        ) {
            return ComponentResult.Consistent
        }
        val enforced = enforceDisjunctions(context)
        if (enforced !is ComponentResult.Consistent) return enforced
        // The implied row is not asserted yet; solving now would only be repeated once it is delivered.
        if (impliedDisjunct) return ComponentResult.Consistent
        tryIntegerDifference(context)?.let { return it }
        tryRealDifference(context)?.let { return it }
        if (model.numIntVars > 0 && unassignedBooleans > 0 && rowIndex.indexGuardedDisjunctions.isEmpty() &&
            rowIndex.boolGuardedDisjunctions.isEmpty() &&
            arithmeticRows.none { it.truthUnder(bools) != null }
        ) {
            return ComponentResult.Consistent
        }
        val hasNumericVars = model.numRealVars > 0 || model.numIntVars > 0
        val partialConflictOnly = completeTraversalObserved && unassignedBooleans > 0 &&
            context.decisionLevel > 0 && hasNumericVars &&
            solveContext.certificationPolicy === ProductionLpCertificationPolicy
        if (completeTraversalObserved && acceptsRetainedSourcePoint()) {
            if (!context.consumeCheck()) return ComponentResult.Indeterminate
            candidate = checkNotNull(retainedLpPoint).take(model.numRealVars)
            dirty = false
            observeCompleteStage("LP_SOURCE_POINT_RECHECK")
            if (unassignedBooleans > 0) pointHints.captureExact(checkNotNull(candidate), context, smtStats)
            else captureCompleteWitness(candidate)
            return if (operationStop()) ComponentResult.Indeterminate else ComponentResult.Consistent
        }
        if (partialConflictOnly && acceptsRetainedFloatPoint(context)) {
            if (!context.consumeCheck()) return ComponentResult.Indeterminate
            dirty = false
            observeCompleteStage("LP_SOURCE_POINT_RECHECK")
            pointHints.captureFloat(checkNotNull(retainedFloatPoint), context, smtStats)
            return if (operationStop()) ComponentResult.Indeterminate else ComponentResult.Consistent
        }
        if (operationStop()) return ComponentResult.Indeterminate
        val asserted = assertSource(context)
        if (!asserted || operationStop()) {
            return ComponentResult.Indeterminate
        }
        if (lp.state?.conflict != null) {
            val pending = system.core.solvePendingConflict(
                context,
                sparsePointRecovery = true,
                onQueryComplete = { primaryLpObserver?.observeDualLeavingPricing(lp.lastMetrics) },
                fallbackPremises = { activeSourcePremise(context) },
            )
            if (operationStop()) return ComponentResult.Indeterminate
            if (pending is ComponentResult.Conflict) {
                smtStats?.observeConflict(pending.explanation?.literals?.size)
                outcome = ComponentCheck.Infeasible(pending.explanation)
                LpClaim.CONTRADICTION.consumed(primaryLpObserver)
                return pending
            }
            if (pending is ComponentResult.Indeterminate) return ComponentResult.Indeterminate
        }
        if (partialLinear.enabled && unassignedBooleans > 0) {
            val propagated = partialLinear.derive(
                current = context,
                operationStop = operationStop,
                operationAccounting = operationAccounting,
                lpStop = lpStop,
                completeTraversalObserved = completeTraversalObserved,
                smtStats = smtStats,
                acceptDecision = ::accept,
            )
            if (operationStop()) return ComponentResult.Indeterminate
            propagated?.let { return it }
        }
        // Grounded Boolean rows already expose bound conflicts through the propagator.
        if (model.numRealVars == 0 && model.numIntVars == 0 && unassignedBooleans > 0) {
            return ComponentResult.Consistent
        }
        if (!context.consumeCheck()) return ComponentResult.Indeterminate
        val retained = retainedLpPoint
        if (retained != null &&
            solveContext.certificationPolicy === ProductionLpCertificationPolicy &&
            system.acceptsPoint(retained, lpStop)
        ) {
            candidate = retained.take(model.numRealVars + model.numIntVars)
            dirty = false
            observeCompleteStage("LP_POINT_RECHECK")
            if (unassignedBooleans > 0) pointHints.captureExact(checkNotNull(candidate), context, smtStats)
            else captureCompleteWitness(candidate)
            return if (operationStop()) ComponentResult.Indeterminate else ComponentResult.Consistent
        }
        if (operationStop()) return ComponentResult.Indeterminate
        if (deferPartialNumericalChecks && unassignedBooleans > 0 &&
            (retained != null || retainedFloatPoint != null) &&
            lp.state?.let { it.conflict == null } == true && !partialNumericalCheckDeferred &&
            solveContext.certificationPolicy === ProductionLpCertificationPolicy
        ) {
            partialNumericalCheckDeferred = true
            candidate = null
            // Delivering the last Boolean marks even an unrelated arithmetic state dirty.
            dirty = false
            observeCompleteStage("LP_PARTIAL_QUERY_DEFERRED")
            return ComponentResult.Consistent
        }
        partialNumericalCheckDeferred = false
        val allBooleansAssigned = completeTraversalObserved && unassignedBooleans == 0
        val hasOpenBranch = allBooleansAssigned && hasOpenTheoryBranch(context)
        val complete = allBooleansAssigned && !hasOpenBranch
        val lpPartialConflictOnly = partialConflictOnly || isOpenBranchPartialConflict(context, hasOpenBranch)
        val sourcePolarity = useSourcePolarityAtOpening && firstNumericalQuery && !complete &&
            context.decisionLevel == 0 && solveContext.certificationPolicy === ProductionLpCertificationPolicy
        firstNumericalQuery = false
        if (complete) smtStats?.observeCompleteSearchLinearCheck()
        var projectedWitness: ExactLiraAssignment? = null
        val solved = system.core.solveRelaxation(
            context = context,
            partialConflictOnly = lpPartialConflictOnly,
            sparsePointRecovery = true,
            requirePositiveMargin = system.usesStrictMargin && system.core.activeStrictCount > 0,
            stop = lpStop,
            onQueryComplete = { primaryLpObserver?.observeDualLeavingPricing(lp.lastMetrics) },
            onZeroMarginCandidate = { res ->
                // The auxiliary margin can be zero at a point that satisfies every original strict row.
                if (complete && solveContext.certificationPolicy === ProductionLpCertificationPolicy) {
                    projectedWitness = checkedCompleteWitness(res.exactPrimal?.take(model.numRealVars))
                    projectedWitness != null
                } else {
                    false
                }
            },
            fallbackPremises = { activeSourcePremise(context) },
        )
        val result = when (solved) {
            is RelaxationSolveOutcome.Conflict -> solved.certified
            is RelaxationSolveOutcome.Feasible -> solved.certified
            is RelaxationSolveOutcome.Indeterminate -> solved.certified
        }
        if (complete) {
            val key = if (result == null) {
                "NO_RESULT"
            } else {
                listOf(
                    result.verdict.name,
                    when (result.float?.optimal) {
                        true -> "FLOAT_OPTIMAL"
                        false -> "FLOAT_PARTIAL"
                        null -> "NO_FLOAT"
                    },
                    if (result.exactPrimal == null) "NO_POINT" else "EXACT_POINT",
                    result.reconstruction?.let { "RECONSTRUCTION_${it.decline?.name ?: "NO_DECLINE"}" }
                        ?: "NO_RECONSTRUCTION",
                    result.exactPoint?.let { "RECOVERY_${it.decline?.name ?: "NO_DECLINE"}" } ?: "NO_RECOVERY",
                    result.refinement?.let { "REFINEMENT_${it.decline?.name ?: "NO_DECLINE"}" } ?: "NO_REFINEMENT",
                    result.continuation?.run { "CONTINUATION_${decline?.name ?: "NO_DECLINE"}" } ?: "NO_CONTINUATION",
                ).joinToString("_")
            }
            smtStats?.observeCompleteSearchLinearOutcome(key)
        }
        if (result == null) return ComponentResult.Indeterminate
        if (operationStop()) return ComponentResult.Indeterminate
        dirty = false
        if (projectedWitness != null) {
            assignment = projectedWitness
            outcome = ComponentCheck.Feasible
            observeCompleteStage("PROJECTED_SOURCE_POINT_ACCEPTED")
            smtStats?.observeCompleteSearchLinearPoint()
            LpClaim.FEASIBLE_COMPLETION.consumed(primaryLpObserver)
            return ComponentResult.Consistent
        }
        if (solved is RelaxationSolveOutcome.Conflict) {
            smtStats?.observeConflict(solved.explanation?.literals?.size)
            outcome = ComponentCheck.Infeasible(solved.explanation)
            LpClaim.CONTRADICTION.consumed(primaryLpObserver)
            return ComponentResult.Conflict(solved.explanation)
        }
        candidate = (solved as? RelaxationSolveOutcome.Feasible)
            ?.takeIf { it.marginSatisfied }
            ?.primal
            ?.take(model.numRealVars + model.numIntVars)
        if (candidate != null) {
            retainedLpPoint = system.retainCertifiedPoint(checkNotNull(result.witness))
            retainedFloatPoint = null
            floatSourceCheckedPoint = null
            pointHints.useSourcePolarityForRetainedPoint = sourcePolarity
        }
        unconsumedLpPoint = candidate
        if (complete && candidate != null) smtStats?.observeCompleteSearchLinearPoint()
        if (unassignedBooleans > 0) {
            if (candidate != null) {
                pointHints.captureExact(candidate!!, context, smtStats)
            } else if (partialConflictOnly) {
                retainPartialFloatPoint(result.float, context)?.let { point ->
                    pointHints.captureFloat(point, context, smtStats)
                }
            }
        } else if (candidate == null) {
            system.core.captureFloatCandidate(result.float, lpStop)
        }
        if (operationStop()) return ComponentResult.Indeterminate
        captureCompleteWitness(candidate)
        // Source integer branching requires an independently checked continuous witness.
        return ComponentResult.Consistent
    }

    private fun hasOpenTheoryBranch(context: SearchContext): Boolean =
        finiteIntVars.any { v ->
            val lo = context.intLowerBound(v)
            lo == null || lo != context.intUpperBound(v)
        } || !node.selectsEveryDisjunction(
            model,
            disjunctionAtoms,
            rowIndex.indexGuardedByFactor,
            context::intLowerBound,
            context::intUpperBound,
            rowIndex.boolGuardedByFactor,
            bools,
        ) || node.nextDisequality(
            model,
            disjunctionAtoms,
            bools,
            rowIndex.indexGuardedByFactor,
            context::intLowerBound,
            context::intUpperBound,
            rowIndex.boolGuardedByFactor,
        ) != null

    private fun isOpenBranchPartialConflict(context: SearchContext, hasOpenBranch: Boolean): Boolean =
        completeTraversalObserved && hasOpenBranch && context.decisionLevel > 0 &&
            (model.numRealVars > 0 || model.numIntVars > 0) &&
            solveContext.certificationPolicy === ProductionLpCertificationPolicy

    private fun tryIntegerDifference(context: SearchContext): ComponentResult? {
        val difference = integerDifference ?: return null
        if (node.sourceBranches.any { !difference.covers(it) }) return null
        val partial = unassignedBooleans > 0
        val needsLp = finiteIntVars.isNotEmpty() || publishedIntegerBoundLevel != null
        if (!partial && needsLp) return null
        var implied = false
        val imply: ((Int, SearchExplanation) -> ComponentResult)? = if (partial) {
            { literal, explanation ->
                implied = true
                acceptDifferenceImplication(literal, explanation, context)
            }
        } else null
        val result = difference.propagate(boolTrail, bools, boolLevels, context, lpStop, imply)
        if (result is ComponentResult.Conflict) {
            smtStats?.observeConflict(result.explanation?.literals?.size)
            observeCompleteStage("INTEGER_DIFFERENCE_CONFLICT")
        }
        if (result !is ComponentResult.Consistent || implied) return result
        if (needsLp) return null
        if (partial) {
            dirty = false
            observeCompleteStage("INTEGER_DIFFERENCE_PARTIAL")
            return result
        }
        val witness = checkedCompleteWitness(difference.sourcePoint(model, context, lpStop)) ?: return null
        if (!context.consumeCheck() || operationStop()) return ComponentResult.Indeterminate
        assignment = witness
        outcome = ComponentCheck.Feasible
        dirty = false
        observeCompleteStage("INTEGER_DIFFERENCE_POINT_ACCEPTED")
        return result
    }

    private fun tryRealDifference(context: SearchContext): ComponentResult? {
        val difference = realDifference ?: return null
        if (node.sourceBranches.isNotEmpty() || node.rowAssertions.isNotEmpty()) return null
        val partial = unassignedBooleans > 0
        var implied = false
        val imply: ((Int, SearchExplanation) -> ComponentResult)? = if (partial) {
            { literal, explanation ->
                implied = true
                acceptDifferenceImplication(literal, explanation, context)
            }
        } else null
        val result = difference.propagate(boolTrail, bools, boolLevels, context, lpStop, imply)
        if (result is ComponentResult.Conflict) {
            smtStats?.observeConflict(result.explanation?.literals?.size)
            outcome = ComponentCheck.Infeasible(result.explanation)
            observeCompleteStage("REAL_DIFFERENCE_CONFLICT")
        }
        if (implied) observeCompleteStage("REAL_DIFFERENCE_DEDUCTION")
        if (result !is ComponentResult.Consistent || implied) return result
        if (partial) {
            dirty = false
            observeCompleteStage("REAL_DIFFERENCE_PARTIAL")
            return result
        }
        val point = difference.sourcePoint(
            model.numRealVars,
            lower = { BigFraction.ofDouble(model.realLower[it]) },
            upper = { BigFraction.ofDouble(model.realUpper[it]) },
            lpStop,
        ) ?: return null
        val witness = checkedCompleteWitness(point, allowUndirectedDisequalities = true) ?: return null
        if (!context.consumeCheck() || operationStop()) return ComponentResult.Indeterminate
        candidate = point
        assignment = witness
        outcome = ComponentCheck.Feasible
        dirty = false
        observeCompleteStage("REAL_DIFFERENCE_POINT_ACCEPTED")
        return result
    }

    private fun acceptsRetainedSourcePoint(): Boolean {
        val point = retainedLpPoint ?: return false
        if (model.numIntVars != 0 || solveContext.certificationPolicy !== ProductionLpCertificationPolicy ||
            !system.acceptsPoint(point, lpStop)
        ) return false
        val starts = rowIndex.sourceRowBoolStarts
        // With the checked point unchanged, only rows reading Booleans assigned past the retained trail
        // prefix need a new comparison check. Disequality and disjunction choices can change independently.
        val includeRecurring = node.rowAssertions.isNotEmpty()
        val selected = if (sourceCheckedPoint === point && starts != null) {
            val changed = rowIndex.changedSourceRows(
                sourceCheckedTrailPrefix, boolTrail, starts, operationAccounting, lpStop, includeRecurring,
            ) ?: return false
            operationAccounting?.charge(
                (if (includeRecurring) rowIndex.recurringSourceRows.size.toLong() else 0L) +
                    rowIndex.pendingDisequalityRows.size + 1L,
            )
            if (lpStop.poll()) return false
            changed
        } else {
            null
        }
        var visited = 0L
        var asserted = 0L
        val count = selected?.size ?: preparedRows.size
        for (position in 0 until count) {
            val index = selected?.get(position) ?: position
            visited++
            val prepared = preparedRows[index]
            operationAccounting?.charge(prepared.booleans.size.toLong() + 1L)
            if (lpStop.poll()) return false
            val boolGuard = rowIndex.boolGuardedByFactor[prepared.address.factor]
            if (boolGuard != null) {
                if (index != boolGuard.payloadPreparedIndex || !boolGuard.isActive(bools)) continue
            } else if (prepared.disjunction && prepared.address !in node.rowAssertions) {
                continue
            }
            if (rowIndex.sourceAssertionLevels[index] >= 0) {
                asserted++
                continue
            }
            val truth = node.rowTruth(prepared, bools) ?: continue
            val comparison = prepared.form.comparison(truth) { bools[it] == LIRA_TRUE }
            val direction = node.disequalityDirections[prepared.address]
            if (comparison.op == LinearOp.NE && direction == null) return false
            if (!system.checkedPointSatisfies(comparison, direction, lpStop)) {
                return false
            }
        }
        operationAccounting?.charge(1L)
        if (operationStop()) return false
        sourceCheckedPoint = point
        sourceCheckedTrailPrefix = boolTrail.size
        observeCompleteStage("LP_SOURCE_POINT_ROWS", visited)
        observeCompleteStage("LP_SOURCE_POINT_ASSERTED_REUSE", asserted)
        return true
    }

    private fun retainPartialFloatPoint(floatRes: FloatLpResult?, context: SearchContext): DoubleArray? {
        if (floatRes == null || !floatRes.optimal) return null
        val coordinates = model.numRealVars + model.numIntVars
        if (floatRes.primal.size < coordinates) return null
        if (system.usesStrictMargin && system.core.activeStrictCount > 0) {
            val marginCol = system.marginColumnIndex
            if (marginCol !in floatRes.primal.indices || floatRes.primal[marginCol] <= FLOAT_HINT_MIN_STRICT_MARGIN) {
                return null
            }
        }
        val point = DoubleArray(coordinates) { floatRes.primal[it] }
        if (!point.all { it.isFinite() } ||
            (!system.usesStrictMargin && !validatesPartialFloatPoint(point, context))
        ) return null
        retainedFloatPoint = point
        retainedLpPoint = null
        sourceCheckedPoint = null
        pointHints.useSourcePolarityForRetainedPoint = false
        if (node.sourceBranches.isEmpty() && node.rowAssertions.isEmpty()) {
            floatSourceCheckedPoint = point
            floatSourceCheckedTrailPrefix = boolTrail.size
        } else {
            floatSourceCheckedPoint = null
        }
        return point
    }

    private fun validatesPartialFloatPoint(point: DoubleArray, context: SearchContext): Boolean =
        floatPointMatchesIntegers(point, context) && floatPointSatisfiesSourceRows(point)

    private fun floatPointMatchesIntegers(point: DoubleArray, context: SearchContext): Boolean {
        for (v in 0 until model.numIntVars) {
            val value = point[model.numRealVars + v]
            val withinBounds =
                (context.intLowerBound(v)?.let { value >= it.toDouble() - FLOAT_HINT_INTEGER_TOLERANCE } ?: true) &&
                    (context.intUpperBound(v)?.let { value <= it.toDouble() + FLOAT_HINT_INTEGER_TOLERANCE } ?: true)
            if (abs(value - round(value)) > FLOAT_HINT_INTEGER_TOLERANCE || !withinBounds) return false
        }
        return rowIndex.indexGuardedDisjunctions.all { guarded ->
            if (context.intLowerBound(guarded.intVar) != guarded.value ||
                context.intUpperBound(guarded.intVar) != guarded.value
            ) {
                true
            } else {
                preparedRows[guarded.preparedIndex].form.floatAccepts(true, point, { bools[it] == LIRA_TRUE })
            }
        }
    }

    private fun floatPointSatisfiesSourceRows(point: DoubleArray): Boolean {
        var accepted = true
        for (index in preparedRows.indices) {
            val prepared = preparedRows[index]
            operationAccounting?.charge(prepared.booleans.size.toLong() + 1L)
            if (lpStop.poll()) {
                accepted = false
                break
            }
            val boolGuard = rowIndex.boolGuardedByFactor[prepared.address.factor]
            if (boolGuard != null) {
                if (index != boolGuard.payloadPreparedIndex || !boolGuard.isActive(bools)) continue
            } else if (prepared.disjunction && prepared.address !in node.rowAssertions) {
                continue
            }
            val truth = node.rowTruth(prepared, bools) ?: continue
            val direction = node.disequalityDirections[prepared.address]
            if (!prepared.form.floatAccepts(truth, point, { bools[it] == LIRA_TRUE }, direction)) {
                accepted = false
                break
            }
        }
        return accepted && !operationStop()
    }

    // Partial-node fast path only: skips optional simplex queries when the last float primal still
    // satisfies every asserted row within tolerance; complete leaves always certify exactly.
    private fun acceptsRetainedFloatPoint(context: SearchContext): Boolean {
        val point = retainedFloatPoint ?: return false
        if (node.sourceBranches.isNotEmpty() || node.rowAssertions.isNotEmpty()) return false
        if (model.numIntVars > 0 && !floatPointMatchesIntegers(point, context)) return false
        val starts = rowIndex.sourceRowBoolStarts
        val selected = if (floatSourceCheckedPoint === point && starts != null) {
            rowIndex.changedSourceRows(
                floatSourceCheckedTrailPrefix,
                boolTrail,
                starts,
                operationAccounting,
                lpStop,
                includeRecurring = false,
            ) ?: return false
        } else {
            null
        }
        var visited = 0L
        val count = selected?.size ?: preparedRows.size
        for (position in 0 until count) {
            val index = selected?.get(position) ?: position
            visited++
            val prepared = preparedRows[index]
            operationAccounting?.charge(prepared.booleans.size.toLong() + 1L)
            if (lpStop.poll()) return false
            val boolGuard = rowIndex.boolGuardedByFactor[prepared.address.factor]
            if (boolGuard != null) {
                if (index != boolGuard.payloadPreparedIndex || !boolGuard.isActive(bools)) continue
            } else if (prepared.disjunction && prepared.address !in node.rowAssertions) {
                continue
            }
            val truth = node.rowTruth(prepared, bools) ?: continue
            val direction = node.disequalityDirections[prepared.address]
            if (!prepared.form.floatAccepts(truth, point, { bools[it] == LIRA_TRUE }, direction)) {
                return false
            }
        }
        operationAccounting?.charge(1L)
        if (operationStop()) return false
        floatSourceCheckedPoint = point
        floatSourceCheckedTrailPrefix = boolTrail.size
        observeCompleteStage("LP_SOURCE_POINT_ROWS", visited)
        return true
    }

    private fun observeCompleteStage(stage: String, count: Long = 1L) {
        if (completeTraversalObserved) smtStats?.observeCompleteSearchStage(stage, count)
    }

    private fun branch(context: SearchContext): List<SearchDecision>? {
        observeCompleteStage("BRANCH")
        val finite = finiteIntVars.firstOrNull { variable ->
            context.intLowerBound(variable) == null ||
                context.intLowerBound(variable) != context.intUpperBound(variable)
        }
        if (finite != null) {
            observeCompleteStage("FINITE_PENDING")
            return finitePointBranch(finite, context)
        }
        if (unassignedBooleans > 0 || outcome != null) return null
        observeCompleteStage("FINITE_BOOLEAN_COMPLETE")
        if (operationStop() || !context.consumeCheck()) {
            outcome = ComponentCheck.Indeterminate
            return null
        }
        disjunctionBranch(context)?.let {
            observeCompleteStage("DISJUNCTION_BRANCH")
            return it
        }
        if (outcome != null) return null
        observeCompleteStage("DISJUNCTION_BRANCHER_DONE")
        node.nextDisequality(
            model,
            disjunctionAtoms,
            bools,
            rowIndex.indexGuardedByFactor,
            context::intLowerBound,
            context::intUpperBound,
            rowIndex.boolGuardedByFactor,
        )?.let { address ->
            observeCompleteStage("DISEQUALITY_BRANCH")
            val row = model.factors[address.factor].linearRows[address.row]
            val truth = checkNotNull(node.rowTruth(address, row, bools))
            val comparison = exactForms[address.factor][address.row].comparison(truth) {
                bools[it] == LIRA_TRUE
            }
            if (comparison.ordered.columns.any { it in sourceRealCount until model.numRealVars }) {
                observeCompleteStage("DISEQUALITY_PRIVATE_BRANCH")
                val split = context.registerAtom(
                    NamedPrivateDisequality(disjunctOwner, address, LinearOp.LE),
                    NamedPrivateDisequality(disjunctOwner, address, LinearOp.GE),
                )
                if (split == null) {
                    observeCompleteStage("DISEQUALITY_REGISTER_DECLINED")
                    outcome = ComponentCheck.Indeterminate
                }
                return split?.let {
                    pointHints.disequalityBranches(
                        comparison = comparison,
                        first = it.positive,
                        second = it.negative,
                        mixedPointCompletion = mixedPointCompletion,
                        exact = candidate,
                        numerical = system.core.currentFloatCandidate,
                        core = system.core,
                    ) {
                        outcome = ComponentCheck.Indeterminate
                    }
                }
            }
            observeCompleteStage("DISEQUALITY_SOURCE_BRANCH")
            val split = system.core.disequalitySplitAtom(
                comparison.ordered,
                comparison.bound,
                comparison.hasReals,
                context,
            )
            if (split == null) {
                observeCompleteStage("DISEQUALITY_REGISTER_DECLINED")
                outcome = ComponentCheck.Indeterminate
            }
            return split?.let {
                pointHints.disequalityBranches(
                    comparison = comparison,
                    first = it.negative,
                    second = it.positive,
                    mixedPointCompletion = mixedPointCompletion,
                    exact = candidate,
                    numerical = system.core.currentFloatCandidate,
                    core = system.core,
                ) {
                    outcome = ComponentCheck.Indeterminate
                }
            }
        }
        observeCompleteStage("SOURCE_BRANCHERS_DONE")
        if (candidate == null) {
            if (system.core.hasFloatCandidate) {
                val rows = agreementSourceRows(context)
                if (rows != null) {
                    when (val recovered = system.core.recoverFromFloatCandidate(
                        rows = rows,
                        context = context,
                        stop = lpStop,
                        onStage = { stage -> observeCompleteStage(stage) },
                        fallbackPremises = { activeSourcePremise(context) },
                    )) {
                        is MixedRecoveryOutcome.FoundPoint -> candidate = recovered.point
                        is MixedRecoveryOutcome.Conflict -> {
                            outcome = ComponentCheck.Infeasible(recovered.explanation)
                            smtStats?.observeConflict(recovered.explanation?.literals?.size)
                            observeCompleteStage(recovered.stage)
                            return null
                        }
                        is MixedRecoveryOutcome.Split -> return recovered.alternatives
                        MixedRecoveryOutcome.Unavailable -> Unit
                    }
                } else {
                    system.core.clearFloatCandidate()
                    observeCompleteStage("RECOVERY_ROWS_UNAVAILABLE")
                }
                if (!operationStop()) captureCompleteWitness(candidate)
                if (outcome != null) return null
            } else {
                observeCompleteStage("RECOVERY_NO_FLOAT")
            }
        }
        if (candidate == null || operationStop()) {
            outcome = ComponentCheck.Indeterminate
            return null
        }
        val gmiTrial = when (val prepared = system.core.prepareCompleteGmi(
            context, requireNotNull(candidate), lpStop, ::observeCompleteStage,
        )) {
            is SmtGmiFeasibility.Trial -> prepared
            is SmtGmiFeasibility.Decision -> {
                acceptGmiDecision(prepared)
                null
            }
            null -> null
        }
        if (outcome != null) return null
        val reduced = node.retainedReduction ?: reduction.reduce(
            bools,
            node.withPublishedBounds(model.numIntVars, context::intLowerBound, context::intUpperBound),
            operationStop,
            smtStats,
        )
        if (reduced == ExactLiraReduction.Infeasible) {
            val explanation = explainActiveSourcePremises(context)
            outcome = ComponentCheck.Infeasible(explanation)
            smtStats?.observeConflict(explanation?.literals?.size)
            return null
        }
        if (reduced !is ExactLiraReduction.Bounded) {
            if (!operationStop() && context.executionControls.canCommitDecision()) {
                if (completeWithGmiTrial(gmiTrial, context)) return null
                system.core.sourceIntegerSplit(
                    requireNotNull(candidate), context, finiteIntVars, ::observeCompleteStage,
                )?.let { return it }
            }
            outcome = ComponentCheck.Indeterminate
            return null
        }
        node = node.copy(retainedReduction = reduced)
        nodesByLevel.put(context.decisionLevel, node)
        when (val step = system.core.solveReducedLattice(
            reduced = reduced,
            node = node,
            candidate = candidate,
            context = context,
            stop = operationStop,
            explainInfeasible = { explainActiveSourcePremises(context) },
            beforeSplit = { completeWithGmiTrial(gmiTrial, context) },
        )) {
            is LatticeReductionOutcome.Split -> {
                observeCompleteStage("INTEGER_SPLIT_REDUCED")
                return step.alternatives
            }

            is LatticeReductionOutcome.Infeasible -> {
                outcome = ComponentCheck.Infeasible(step.explanation)
                smtStats?.observeConflict(step.explanation?.literals?.size)
            }

            LatticeReductionOutcome.Unavailable -> {
                if (outcome == null) outcome = ComponentCheck.Indeterminate
            }

            is LatticeReductionOutcome.FoundPoint -> {
                candidate = step.point
                assignment = acceptWitness(step.point)
                outcome = if (assignment != null && !operationStop()) {
                    ComponentCheck.Feasible
                } else {
                    ComponentCheck.Indeterminate
                }
            }
        }
        return null
    }

    private fun completeWithGmiTrial(trial: SmtGmiFeasibility.Trial?, context: SearchContext): Boolean {
        if (trial == null) return false
        if (operationStop() || !context.executionControls.canCommitDecision()) {
            outcome = ComponentCheck.Indeterminate
            return true
        }
        if (system.core.shouldRunGmiTrial()) {
            trial.solve()?.let(::acceptGmiDecision)
            system.core.recordGmiTrialProductive(productive = outcome != null)
        } else {
            observeCompleteStage("GMI_TRIAL_BACKOFF")
        }
        if (outcome == null) {
            observeCompleteStage("GMI_FALLBACK")
            if (operationStop() || !context.executionControls.canCommitDecision()) {
                outcome = ComponentCheck.Indeterminate
            }
        }
        return outcome != null
    }

    private fun acceptGmiDecision(result: SmtGmiFeasibility.Decision) {
        when (result) {
            is SmtGmiFeasibility.Conflict -> {
                outcome = ComponentCheck.Infeasible(result.explanation)
                smtStats?.observeConflict(result.explanation.literals.size)
                observeCompleteStage("GMI_REFUTATION")
            }

            is SmtGmiFeasibility.Point -> {
                captureCompleteWitness(result.values)
                if (outcome == ComponentCheck.Feasible) observeCompleteStage("GMI_WITNESS")
            }
        }
    }

    private fun finitePointBranch(variable: Int, context: SearchContext): List<SearchDecision>? {
        if (dirty || hasSourceDisjunctions ||
            (outcome != null && outcome != ComponentCheck.Feasible)
        ) {
            return null
        }
        val point = candidate ?: return null
        operationAccounting?.charge(model.numIntVars.toLong() + model.numBoolVars + preparedRows.size + 1L)
        if (operationStop() || unassignedBooleans > 0 ||
            node.nextDisequality(
                model,
                disjunctionAtoms,
                bools,
                rowIndex.indexGuardedByFactor,
                context::intLowerBound,
                context::intUpperBound,
                rowIndex.boolGuardedByFactor,
            ) != null || !context.consumeCheck()
        ) {
            return null
        }
        system.core.sourceIntegerSplit(point, context, finiteIntVars, ::observeCompleteStage)?.let { return it }
        val value = point[model.numRealVars + variable]
        val preferred = value.toLongExactOrNull() ?: return null
        val lower = context.intLowerBound(variable) ?: return null
        val upper = context.intUpperBound(variable) ?: return null
        if (preferred !in lower..upper) return null
        return buildList {
            add(SearchDecision.IntEqual(variable, preferred))
            if (preferred > lower) add(SearchDecision.IntAtMost(variable, preferred - 1))
            if (preferred < upper) add(SearchDecision.IntAtLeast(variable, preferred + 1))
        }
    }

    private fun activeSourcePremise(context: SearchContext): SearchAtomPremise {
        val leaves = ArrayList<SearchAtomPremise>()
        val bounded = node.withPublishedBounds(model.numIntVars, context::intLowerBound, context::intUpperBound)
        val published = bounded.branches.associateBy { it.variable }
        for (integer in 0 until model.numIntVars) {
            val branch = published[integer] ?: continue
            val modelLo = model.intBounds.lowerAsBigInteger(integer)
            if (branch.lower != null && (modelLo == null || branch.lower > modelLo)) {
                leaves.add(context.intLowerBoundPremise(integer))
            }
            val modelHi = model.intBounds.upperAsBigInteger(integer)
            if (branch.upper != null && (modelHi == null || branch.upper < modelHi)) {
                leaves.add(context.intUpperBoundPremise(integer))
            }
        }
        val intLo: (Int) -> Long? = { context.intLowerBound(it) }
        val intHi: (Int) -> Long? = { context.intUpperBound(it) }
        for (guarded in rowIndex.indexGuardedDisjunctions) {
            val lo = intLo(guarded.intVar)
            val hi = intHi(guarded.intVar)
            if (lo != null && hi != null && lo == guarded.value && hi == guarded.value) {
                val modelLo = model.intBounds.lowerAsBigInteger(guarded.intVar)
                val modelHi = model.intBounds.upperAsBigInteger(guarded.intVar)
                val valueBig = bigIntOf(guarded.value)
                if (modelLo == null || valueBig > modelLo) leaves.add(context.intLowerBoundPremise(guarded.intVar))
                if (modelHi == null || valueBig < modelHi) leaves.add(context.intUpperBoundPremise(guarded.intVar))
            }
        }
        val complete = bounded.forEachSelectedRow(
            model,
            disjunctionAtoms,
            rowIndex.indexGuardedByFactor,
            intLowerBound = intLo,
            intUpperBound = intHi,
            boolGuarded = rowIndex.boolGuardedByFactor,
            bools = bools,
        ) { factor, index, row ->
            val address = RowAddress(factor, index)
            val truth = bounded.rowTruth(address, row, bools) ?: return@forEachSelectedRow
            for (variable in row.booleanVariables()) {
                leaves.add(
                    SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(variable, bools[variable] == LIRA_TRUE))),
                )
            }
            rowIndex.boolGuardedByFactor[factor]?.let { boolGuard ->
                for (lit in boolGuard.activeLits) {
                    leaves.add(SearchAtomPremise.Asserted(SearchDecision.Bool(lit)))
                }
            }
            bounded.rowAssertions[address]?.let { asserted ->
                leaves.add(SearchAtomPremise.Asserted(SearchDecision.Theory(asserted)))
            }
            val activeOp = if (truth) row.relation else row.relation.complemented()
            if (activeOp == LinearOp.NE && address in bounded.disequalityDirections) {
                leaves.add(bounded.directionPremises[address] ?: SearchAtomPremise.Unavailable)
            }
        }
        if (!complete) return SearchAtomPremise.Unavailable
        for (atom in bounded.sourceBranches) {
            val decision = branchNames[atom] ?: return SearchAtomPremise.Unavailable
            leaves.add(SearchAtomPremise.Asserted(decision))
        }
        return SearchAtomPremise.All(leaves)
    }

    private fun explainActiveSourcePremises(context: SearchContext): SearchExplanation? =
        context.explainAtoms(activeSourcePremise(context))

    private fun captureCompleteWitness(point: List<BigFraction>?) {
        assignment = checkedCompleteWitness(point) ?: return
        outcome = ComponentCheck.Feasible
        if (point === unconsumedLpPoint) {
            unconsumedLpPoint = null
            LpClaim.FEASIBLE_COMPLETION.consumed(primaryLpObserver)
        }
    }

    private fun checkedCompleteWitness(
        point: List<BigFraction>?,
        allowUndirectedDisequalities: Boolean = false,
    ): ExactLiraAssignment? {
        val current = context
        val lo: (Int) -> Long? = { v -> current?.intLowerBound(v) }
        val hi: (Int) -> Long? = { v -> current?.intUpperBound(v) }
        if (point == null || operationStop() || unassignedBooleans > 0 ||
            !node.selectsEveryDisjunction(
                model, disjunctionAtoms, rowIndex.indexGuardedByFactor, lo, hi, rowIndex.boolGuardedByFactor, bools,
            ) ||
            (!allowUndirectedDisequalities && node.nextDisequality(
                model, disjunctionAtoms, bools, rowIndex.indexGuardedByFactor, lo, hi, rowIndex.boolGuardedByFactor,
            ) != null)
        ) {
            return null
        }
        return acceptWitness(point, allowUndirectedDisequalities)
    }

    private fun acceptWitness(
        point: List<BigFraction>,
        allowUndirectedDisequalities: Boolean = false,
    ): ExactLiraAssignment? {
        if (point.size != model.numRealVars + model.numIntVars ||
            (0 until model.numIntVars).any { !point[model.numRealVars + it].isInteger }
        ) {
            return null
        }
        for (variable in 0 until model.numIntVars) {
            val domain = model.intDomainOrNull(variable) ?: continue
            val value = point[model.numRealVars + variable].toLongExactOrNull() ?: return null
            if (value !in domain) return null
        }
        val token = lpStop
        val bounded = context?.let { ctx ->
            node.withPublishedBounds(model.numIntVars, ctx::intLowerBound, ctx::intUpperBound)
        } ?: node
        val rows = reduction.sourceRows(
            bools,
            bounded,
            token,
            pointForDisequalities = if (allowUndirectedDisequalities) point else null,
        ) ?: return null
        if (!point.satisfiesSourceRows(rows, token)) return null
        val strict = rows.any { it.strict }
        val wide = rows.hasWideIntegerData() || point.any { it.num.abs() > WIDE_INTEGER_LIMIT }
        smtStats?.observeWitnessCandidate(strict, wide)
        return ExactLiraAssignment(
            bools.toCompleteValues(),
            Array(model.numIntVars) { point[model.numRealVars + it].num },
            point.take(sourceRealCount),
        ).also {
            smtStats?.observeWitnessAccepted(strict, wide)
        }
    }

    private fun retractSource(decisionLevel: Int) {
        publishedIntegerBoundLevel = publishedIntegerBoundLevel?.takeUnless { it > decisionLevel }
        while (!boolTrail.isEmpty()) {
            val variable = boolTrail.last()
            if (boolLevels[variable] <= decisionLevel) break
            boolTrail.truncateTo(boolTrail.size - 1)
            unassignedBooleans++
            bools[variable] = LIRA_UNASSIGNED
            boolLevels[variable] = -1
            partialLinear.markRetractedBool(variable)
        }
        nodesByLevel.removeKeysAbove(decisionLevel)
        node = nodesByLevel.valueAtMaxKey() ?: root
        val invalidated = rowIndex.retractAssertions(decisionLevel, incrementalSourceRows, node, bools)
        if (completeTraversalObserved && incrementalSourceRows) {
            smtStats?.observeCompleteSearchStage("INCREMENTAL_SOURCE_INVALIDATION", invalidated)
        }
        integerDifference?.retract(decisionLevel, boolTrail.size)
        realDifference?.retract(decisionLevel, boolTrail.size)
        if (sourceCheckedTrailPrefix > boolTrail.size) sourceCheckedTrailPrefix = boolTrail.size
        if (floatSourceCheckedTrailPrefix > boolTrail.size) floatSourceCheckedTrailPrefix = boolTrail.size
        if (rowIndex.indexGuardedDisjunctions.isNotEmpty()) partialLinear.markGuardedAll()
        assignment = null
        outcome = null
        candidate = null
        if (systemDelegate.isInitialized()) {
            system.core.retractStrictLevels(decisionLevel)
            system.core.clearFloatCandidate()
        }
        pointHints.clearActive()
        dirty = true
    }

    /** Owned exact mixed assignment contributed by this component. */
    val assignmentKey = SearchModelKey(ExactLiraAssignment::class)

    /** Owned rational assignment for a source without integer coordinates. */
    val realAssignmentKey = SearchModelKey(ExactLraAssignment::class)

    override fun contributeModel(model: SearchModel, context: SearchContext) {
        if (outcome != ComponentCheck.Feasible || context.cancelled()) return
        assignment?.let { value ->
            model.contribute(assignmentKey, value)
            if (this.model.numIntVars == 0) {
                model.contribute(realAssignmentKey, ExactLraAssignment(value.bools, value.reals))
            }
            modelContribution?.invoke(value, model)
        }
    }
}

internal const val LIRA_UNASSIGNED = -1
private const val FALSE = 0
internal const val LIRA_TRUE = 1

private fun IntArray.toCompleteValues(): BooleanArray = BooleanArray(size) { variable ->
    when (this[variable]) {
        LIRA_TRUE -> true
        FALSE -> false
        else -> error("exact LIRA witness requested before Boolean assignment was complete")
    }
}

internal fun LinearRow.truthUnder(bools: IntArray): Boolean? {
    for (k in 0 until size) {
        val reference = ref(k)
        if (Term.isBool(reference) && bools[Lit.variable(Term.lit(reference))] == LIRA_UNASSIGNED) return null
    }
    return activationUnder(bools)
}

internal fun PreparedSourceRow.truthUnder(bools: IntArray): Boolean? {
    if (booleans.any { bools[it] == LIRA_UNASSIGNED }) return null
    return row.activationUnder(bools)
}

private fun LinearRow.activationUnder(bools: IntArray): Boolean? {
    if (activator == LinearRow.ALWAYS) return true
    return when (bools[activator]) {
        LIRA_TRUE -> true
        FALSE -> false
        else -> null
    }
}

// Source integer values beyond the largest exactly representable double are a useful diagnostic for
// model conversions that would otherwise silently lose an integer unit.
private val WIDE_INTEGER_LIMIT = bigIntOf(MAX_EXACT_INTEGER)

private fun List<ExactRationalInequality>.hasWideIntegerData(): Boolean = any { row ->
    (row.rhs.isInteger && row.rhs.num.abs() > WIDE_INTEGER_LIMIT) ||
        row.coefficients.any { coefficient ->
            coefficient.isInteger && coefficient.num.abs() > WIDE_INTEGER_LIMIT
        }
}
