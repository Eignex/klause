package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.complemented
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.ExactRowTermPool
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.asFraction
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpStructuralColumn
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.exactMixedEchelonHermite
import com.eignex.klause.lp.exactMixedTriangularBounds
import com.eignex.klause.lp.sourceDoubleBoundedSplit
import com.eignex.klause.lp.sourceEqualityRows
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.simplex.exact.ExactDoubleBoundedSplit
import com.eignex.klause.simplex.exact.ExactRationalInequality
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
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.SearchTheoryAtom
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundPredicate
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.times

/**
 * Incremental exact linear integer and real arithmetic component supporting dynamic variable and row
 * addition during a live [com.eignex.klause.solver.search.SearchSession].
 *
 * Unlike [ExactLiraSearchComponent], this component owns its own growing column and row tables rather
 * than a fixed factor model, allowing peer components (congruence closure, strings, quantifiers, or
 * persistent sessions) to introduce fresh real/integer coordinates and linear constraints at any
 * decision level while sharing one exact LP state.
 */
class IncrementalLiraComponent :
    SearchComponent,
    SearchBrancher,
    SearchBranchProposal,
    AutoCloseable {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    private val modelKey = Any()
    private val realColumns = IntArrayList()
    private val intColumns = IntArrayList()
    private val columnToVarId = IntArrayList().apply { add(-1) }
    private val declaredBounds = ArrayList<DeclaredColumnBounds>().apply {
        // Structural column 0 is reserved for the strict-feasibility margin e in [0, 1].
        add(DeclaredColumnBounds(BigFraction.ZERO, BigFraction.ONE, integral = false))
    }

    /** Number of real variables currently registered with this component. */
    val realVarCount: Int get() = realColumns.size

    /** Number of integer variables currently registered with this component. */
    val intVarCount: Int get() = intColumns.size

    private val canonicalTerms = ExactRowTermPool()
    private val slackRowIndexByTerm = HashMap<ExactOrderedTerms, Int>()
    private val unconditionalRows = ArrayList<UnconditionalRow>()
    private val guardedByBoolVar = MutableIntObjectMap<ArrayList<GuardedRow>>()
    private val lateGuardedRows = ArrayList<GuardedRow>()
    private val equalityLiterals = HashMap<EqualityKey, Int>()

    private val assertedStack = ArrayList<AssertedRelation>()
    private var flushedCount = 0
    private val activeDisequalities = ArrayList<ActiveDisequality>()
    private val activeStrictLevels = IntArrayList()
    private val intBranchLevels = IntArrayList()

    private var context: SearchContext? = null
    private var operationStop = ExecutionControl.Never
    private val lpStop = LinearOperationCancellation({ operationStop }) { context?.cancelled() == true }
    private var lpInstalled = false
    private var declined = false
    private var closed = false
    private var dirty = true
    private var pendingLateRecheck = false
    private var latticeInfeasible = false
    private var candidatePoint: List<BigFraction>? = null

    private val lp: LpPropagator = LpPropagator(
        policy = object : LpSearchPolicy {
            override val eagerAssertionScopes: Boolean get() = false
        },
        effort = {
            LpEffortProfile(
                continuation = ExactContinuationLimits(maxRows = Int.MAX_VALUE),
            )
        },
        solveContext = LpSolveContext.Production,
        cancellation = lpStop,
        certificationObserver = object : LpCertificationObserver {
            override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                if (cost is LpCertifierCost.Metered) lpStop.charge(cost.work)
            }

            override fun observeExactInput(accepted: Boolean) = Unit

            override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) {
                lpStop.charge(metrics.workOps)
            }

            override fun observeBasisVerification(metrics: ExactBasisMetrics) {
                lpStop.charge(metrics.work)
            }

            override fun observeContinuation(metrics: ExactContinuationMetrics) {
                lpStop.charge(metrics.work)
            }
        },
        onEdit = { work -> lpStop.charge(work) },
    )

    /**
     * Allocate a new real variable with optional exact rational bounds and return its variable id.
     *
     * Can be called before initialization or mid-search at any decision level; the variable persists
     * across backtracking and restarts.
     */
    fun addRealVariable(lower: BigFraction? = null, upper: BigFraction? = null): Int {
        check(!closed) { "incremental linear component is closed" }
        val realId = realColumns.size
        val column = declaredBounds.size
        realColumns.add(column)
        columnToVarId.add(realId)
        declaredBounds.add(DeclaredColumnBounds(lower, upper, integral = false))
        appendStructuralColumn(lower, upper, integral = false, tag = column)
        dirty = true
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
        check(!closed) { "incremental linear component is closed" }
        val intId = intColumns.size
        val column = declaredBounds.size
        intColumns.add(column)
        columnToVarId.add(intId)
        val lo = lower?.asFraction()
        val hi = upper?.asFraction()
        declaredBounds.add(DeclaredColumnBounds(lo, hi, integral = true))
        appendStructuralColumn(lo, hi, integral = true, tag = column)
        dirty = true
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
        check(!closed) { "incremental linear component is closed" }
        val normalized = normalizeRelation(terms, op, rhs, strict) ?: return false
        unconditionalRows.add(UnconditionalRow(normalized, assertedDepth = -1))
        dirty = true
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
        check(!closed) { "incremental linear component is closed" }
        if (literal < 0) return false
        val normalized = normalizeRelation(terms, op, rhs, strict) ?: return false
        val currentDepth = context?.decisionLevel ?: 0
        val row = GuardedRow(literal, normalized, reified, minSeenDepth = currentDepth)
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
        check(!closed) { "incremental linear component is closed" }
        val normalized = normalizeRelation(terms, LinearOp.EQ, rhs, strict = false) ?: return null
        val key = canonicalEqualityKey(normalized.ordered, normalized.rhs)
        equalityLiterals[key]?.let { return it }
        val variable = context.allocateBoolean() ?: return null
        val literal = variable shl 1
        if (!addGuardedRow(literal, terms, LinearOp.EQ, rhs, strict = false, reified = true)) return null
        equalityLiterals[key] = literal
        return literal
    }

    /**
     * Register an exact rational inequality atom `sum(terms) <= threshold` (or `<` when [strict])
     * paired with its complement in [context].
     */
    fun registerInequality(
        context: SearchContext,
        terms: List<SourceBoundTerm>,
        threshold: BigFraction,
        strict: Boolean = false,
    ): SearchTheoryAtom? {
        check(!closed) { "incremental linear component is closed" }
        if (normalizeRelation(terms, LinearOp.LE, threshold, strict) == null) return null
        return SourceBoundAtom.rationalSplit(context, terms, threshold, strict)
    }

    /** Exact integer value of [variable] in the current feasible candidate, or `null` if unavailable. */
    fun currentIntValue(variable: Int): BigInt? {
        if (variable !in 0 until intColumns.size) return null
        val value = candidatePoint?.getOrNull(intColumns[variable]) ?: return null
        return if (value.isInteger) value.num else null
    }

    /** Exact rational value of [variable] in the current feasible candidate, or `null` if unavailable. */
    fun currentRealValue(variable: Int): BigFraction? {
        if (variable !in 0 until realColumns.size) return null
        return candidatePoint?.getOrNull(realColumns[variable])
    }

    override fun initialize(context: SearchContext): ComponentResult {
        if (closed || context.cancelled()) return ComponentResult.Indeterminate
        this.context = context
        return withinOperation(context) {
            if (lp.initialize(context) !is ComponentResult.Consistent) {
                return@withinOperation ComponentResult.Indeterminate
            }
            if (!ensureLpInstalled()) return@withinOperation ComponentResult.Indeterminate
            dirty = true
            ComponentResult.Consistent
        }
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (closed || declined || context.cancelled()) return ComponentResult.Indeterminate
        this.context = context
        when (decision) {
            is SearchDecision.Bool -> {
                val bucket = guardedByBoolVar[decision.literal ushr 1] ?: return ComponentResult.Consistent
                for (row in bucket) {
                    if (decision.literal == row.literal) {
                        enqueueAssertion(row.relation, SearchAtomPremise.Asserted(decision), context.decisionLevel)
                    } else if (row.reified && decision.literal == (row.literal xor 1)) {
                        enqueueAssertion(
                            row.relation.complemented(),
                            SearchAtomPremise.Asserted(decision),
                            context.decisionLevel,
                        )
                    }
                }
            }

            is SearchDecision.Theory -> {
                val registered = decision.decision as? RegisteredTheoryDecision
                val predicate = (registered?.payload ?: decision.decision) as? SourceBoundPredicate
                    ?: return ComponentResult.Consistent
                val atom = predicate.sourceBound
                val op = if (atom.upper) LinearOp.LE else LinearOp.GE
                val normalized = normalizeRelation(atom.terms, op, atom.threshold, atom.strict)
                    ?: return ComponentResult.Consistent
                val premise = if (registered != null) {
                    SearchAtomPremise.Asserted(decision)
                } else {
                    SearchAtomPremise.Unavailable
                }
                enqueueAssertion(normalized, premise, context.decisionLevel)
                if (normalized.allInteger) intBranchLevels.add(context.decisionLevel)
            }

            is SearchDecision.IntAtMost -> {
                if (decision.variable !in 0 until intColumns.size) return ComponentResult.Consistent
                val rel = normalizeRelation(
                    listOf(SourceBoundTerm(SearchIntValue(decision.variable), BigFraction.ONE)),
                    LinearOp.LE,
                    BigFraction.of(decision.upper, 1L),
                    strict = false,
                ) ?: return ComponentResult.Consistent
                enqueueAssertion(rel, context.intUpperBoundPremise(decision.variable), context.decisionLevel)
            }

            is SearchDecision.IntAtLeast -> {
                if (decision.variable !in 0 until intColumns.size) return ComponentResult.Consistent
                val rel = normalizeRelation(
                    listOf(SourceBoundTerm(SearchIntValue(decision.variable), BigFraction.ONE)),
                    LinearOp.GE,
                    BigFraction.of(decision.lower, 1L),
                    strict = false,
                ) ?: return ComponentResult.Consistent
                enqueueAssertion(rel, context.intLowerBoundPremise(decision.variable), context.decisionLevel)
            }

            is SearchDecision.IntEqual -> {
                if (decision.variable !in 0 until intColumns.size) return ComponentResult.Consistent
                val value = BigFraction.of(decision.value, 1L)
                val terms = listOf(SourceBoundTerm(SearchIntValue(decision.variable), BigFraction.ONE))
                val loRel = normalizeRelation(terms, LinearOp.GE, value, strict = false)
                    ?: return ComponentResult.Consistent
                val hiRel = normalizeRelation(terms, LinearOp.LE, value, strict = false)
                    ?: return ComponentResult.Consistent
                enqueueAssertion(loRel, context.intLowerBoundPremise(decision.variable), context.decisionLevel)
                enqueueAssertion(hiRel, context.intUpperBoundPremise(decision.variable), context.decisionLevel)
            }
        }
        return ComponentResult.Consistent
    }

    override fun retract(decisionLevel: Int) {
        if (closed) return
        while (assertedStack.isNotEmpty() && assertedStack.last().level > decisionLevel) {
            assertedStack.removeAt(assertedStack.lastIndex)
        }
        if (flushedCount > assertedStack.size) flushedCount = assertedStack.size
        while (activeDisequalities.isNotEmpty() && activeDisequalities.last().level > decisionLevel) {
            activeDisequalities.removeAt(activeDisequalities.lastIndex)
        }
        while (activeStrictLevels.size > 0 && activeStrictLevels[activeStrictLevels.size - 1] > decisionLevel) {
            activeStrictLevels.truncateTo(activeStrictLevels.size - 1)
        }
        while (intBranchLevels.size > 0 && intBranchLevels[intBranchLevels.size - 1] > decisionLevel) {
            intBranchLevels.truncateTo(intBranchLevels.size - 1)
        }
        for (row in unconditionalRows) {
            if (row.assertedDepth > decisionLevel) row.assertedDepth = -1
        }
        if (lateGuardedRows.isNotEmpty()) {
            var write = 0
            for (index in lateGuardedRows.indices) {
                val row = lateGuardedRows[index]
                if (row.minSeenDepth > decisionLevel) {
                    row.minSeenDepth = decisionLevel
                    pendingLateRecheck = true
                }
                if (row.minSeenDepth > 0) lateGuardedRows[write++] = row
            }
            while (lateGuardedRows.size > write) lateGuardedRows.removeAt(lateGuardedRows.lastIndex)
        }
        if (lpInstalled && (lp.state?.depth ?: 0) > decisionLevel) {
            if (!lp.atLevel(decisionLevel)) declined = true
        }
        candidatePoint = null
        latticeInfeasible = false
        dirty = true
    }

    override fun propagate(context: SearchContext): ComponentResult {
        if (closed || declined || context.cancelled()) return ComponentResult.Indeterminate
        this.context = context
        return withinOperation(context) {
            if (!ensureLpInstalled()) return@withinOperation ComponentResult.Indeterminate
            if (!lp.atLevel(context.decisionLevel)) return@withinOperation ComponentResult.Indeterminate
            if (pendingLateRecheck) {
                pendingLateRecheck = false
                recheckGuardedAtLevel(context)
            }
            val flushResult = flushPendingToLp(context)
            if (flushResult !is ComponentResult.Consistent) return@withinOperation flushResult
            if (!dirty && candidatePoint != null) return@withinOperation ComponentResult.Consistent
            solveCurrentRelaxation(context)
        }
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        if (closed || declined || context.cancelled()) return null
        this.context = context
        if (latticeInfeasible) return null
        val point = candidatePoint ?: return null
        if (intColumns.isEmpty()) return null
        val fractional = mostFractionalInteger(point)
        if (fractional < 0) return null
        if (intBranchLevels.size >= LATTICE_REDUCTION_THRESHOLD) {
            val reduced = withinOperation(context) { tryLatticeReduction(context) }
            when (reduced) {
                is LatticeOutcome.Infeasible -> {
                    latticeInfeasible = true
                    return null
                }

                is LatticeOutcome.FoundPoint -> {
                    candidatePoint = reduced.point
                    return null
                }

                is LatticeOutcome.Split -> return reduced.alternatives
                LatticeOutcome.Unavailable -> Unit
            }
        }
        val value = point[intColumns[fractional]]
        val atom = SourceBoundAtom.integerSplit(
            context,
            listOf(SourceBoundTerm(SearchIntValue(fractional), BigFraction.ONE)),
            value,
        ) ?: return null
        return atom.alternatives()
    }

    override fun check(context: SearchContext): ComponentCheck {
        if (closed || declined || context.cancelled()) return ComponentCheck.Indeterminate
        this.context = context
        if (latticeInfeasible) {
            return ComponentCheck.Infeasible(explainAllActivePremises(context))
        }
        if (dirty || candidatePoint == null) {
            when (val propagated = propagate(context)) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> return ComponentCheck.Infeasible(propagated.explanation)
                ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
            }
        }
        val point = candidatePoint ?: return ComponentCheck.Indeterminate
        for (index in 0 until intColumns.size) {
            if (!point[intColumns[index]].isInteger) return ComponentCheck.Indeterminate
        }
        for (disequality in activeDisequalities) {
            val lhs = evaluateOrdered(disequality.relation.ordered, point)
            if (lhs == disequality.relation.rhs) {
                return splitViolatedDisequality(disequality, context)
            }
        }
        if (!verifyPointAgainstAllActive(point)) return ComponentCheck.Indeterminate
        return ComponentCheck.Feasible
    }

    override fun onRestart(context: SearchContext) {
        candidatePoint = null
        latticeInfeasible = false
        dirty = true
    }

    override fun contributeModel(model: SearchModel, context: SearchContext) {
        val point = candidatePoint ?: return
        for (realId in 0 until realColumns.size) {
            val column = realColumns[realId]
            if (column < point.size) model.contribute(SearchExactRealValue(SourceRealId(realId)), point[column])
        }
        for (intId in 0 until intColumns.size) {
            val column = intColumns[intId]
            if (column < point.size && point[column].isInteger) {
                model.contribute(SearchExactIntValue(SourceIntId(intId)), point[column].num)
            }
        }
    }

    override fun close() {
        if (closed) return
        closed = true
        lp.close()
    }

    private fun ensureLpInstalled(): Boolean {
        if (lpInstalled) return !declined
        val structural = List(declaredBounds.size) { col ->
            val bounds = declaredBounds[col]
            ExactLpColumn(
                ExactLpBounds(
                    bounds.lower?.let { ExactLpSide(ExactLpNumber.of(it)) },
                    bounds.upper?.let { ExactLpSide(ExactLpNumber.of(it)) },
                ),
                integral = bounds.integral,
                tag = col,
            )
        }
        val model = ExactLpModel(
            matrix = List(structural.size) { emptyList<ExactLpEntry>() },
            rhs = emptyList(),
            columns = structural,
            rows = emptyList(),
            objective = ExactLpObjective(List(structural.size) {
                ExactLpNumber.of(if (it == MARGIN_COLUMN) -1L else 0L)
            }),
        )
        if (!lp.install(modelKey, model)) {
            declined = true
            return false
        }
        lpInstalled = true
        return true
    }

    private fun appendStructuralColumn(
        lower: BigFraction?,
        upper: BigFraction?,
        integral: Boolean,
        tag: Int,
    ) {
        if (!lpInstalled || declined) return
        val column = ExactLpColumn(
            ExactLpBounds(
                lower?.let { ExactLpSide(ExactLpNumber.of(it)) },
                upper?.let { ExactLpSide(ExactLpNumber.of(it)) },
            ),
            integral = integral,
            tag = tag,
        )
        val appendAction = {
            if (!lp.append(listOf(LpStructuralColumn(column)), emptyList(), scoped = false)) {
                declined = true
            }
        }
        val activeContext = context
        if (activeContext != null) withinOperation(activeContext, appendAction) else appendAction()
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

    private fun enqueueAssertion(relation: NormalizedRelation, premise: SearchAtomPremise, level: Int) {
        assertedStack.add(AssertedRelation(relation, premise, level))
        dirty = true
    }

    private fun activateGuardedIfAssigned(row: GuardedRow, context: SearchContext) {
        val value = context.boolValue(row.literal ushr 1) ?: return
        val positive = (row.literal and 1) == 0
        if (value == positive) {
            enqueueAssertion(
                row.relation,
                SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal)),
                context.decisionLevel,
            )
            context.requestPropagation()
        } else if (row.reified) {
            enqueueAssertion(
                row.relation.complemented(),
                SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal xor 1)),
                context.decisionLevel,
            )
            context.requestPropagation()
        }
    }

    private fun recheckGuardedAtLevel(context: SearchContext) {
        // Re-assert any late guarded rows whose activation literal is still active after backtracking.
        val activePremises = HashSet<Pair<NormalizedRelation, Int>>()
        for (entry in assertedStack) {
            val lit = (entry.premise as? SearchAtomPremise.Asserted)?.decision as? SearchDecision.Bool
            if (lit != null) activePremises.add(entry.relation to lit.literal)
        }
        guardedByBoolVar.forEach { _, bucket ->
            for (row in bucket) {
                val value = context.boolValue(row.literal ushr 1) ?: continue
                val positive = (row.literal and 1) == 0
                if (value == positive) {
                    if (activePremises.add(row.relation to row.literal)) {
                        enqueueAssertion(
                            row.relation,
                            SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal)),
                            context.decisionLevel,
                        )
                    }
                } else if (row.reified) {
                    val comp = row.relation.complemented()
                    if (activePremises.add(comp to (row.literal xor 1))) {
                        enqueueAssertion(
                            comp,
                            SearchAtomPremise.Asserted(SearchDecision.Bool(row.literal xor 1)),
                            context.decisionLevel,
                        )
                    }
                }
            }
        }
    }

    private fun flushPendingToLp(context: SearchContext): ComponentResult {
        val level = context.decisionLevel
        for (row in unconditionalRows) {
            if (row.assertedDepth >= 0) continue
            val result = applyRelationToLp(row.relation, SearchAtomPremise.All(emptyList()), level, context)
            if (result !is ComponentResult.Consistent) return result
            row.assertedDepth = level
            dirty = true
        }
        while (flushedCount < assertedStack.size) {
            val entry = assertedStack[flushedCount]
            val result = applyRelationToLp(entry.relation, entry.premise, entry.level, context)
            if (result !is ComponentResult.Consistent) return result
            flushedCount++
            dirty = true
        }
        return ComponentResult.Consistent
    }

    private fun applyRelationToLp(
        relation: NormalizedRelation,
        premise: SearchAtomPremise,
        level: Int,
        context: SearchContext,
    ): ComponentResult {
        if (relation.ordered.isEmpty()) {
            val holds = when (relation.op) {
                LinearOp.LE -> if (relation.strict) BigFraction.ZERO < relation.rhs else BigFraction.ZERO <=
                    relation.rhs
                LinearOp.GE -> if (relation.strict) BigFraction.ZERO > relation.rhs else BigFraction.ZERO >=
                    relation.rhs
                LinearOp.EQ -> BigFraction.ZERO == relation.rhs
                LinearOp.NE -> BigFraction.ZERO != relation.rhs
            }
            return if (holds) ComponentResult.Consistent else ComponentResult.Conflict(context.explainAtoms(premise))
        }
        if (relation.allInteger) {
            return applyPureIntegerRelation(relation, premise, level, context)
        }
        return when (relation.op) {
            LinearOp.LE ->
                assertLinearSide(relation.ordered, upper = true, relation.rhs, relation.strict, premise, level)
            LinearOp.GE ->
                assertLinearSide(relation.ordered, upper = false, relation.rhs, relation.strict, premise, level)
            LinearOp.EQ -> {
                val first =
                    assertLinearSide(relation.ordered, upper = true, relation.rhs, strict = false, premise, level)
                if (first !is ComponentResult.Consistent) return first
                assertLinearSide(relation.ordered, upper = false, relation.rhs, strict = false, premise, level)
            }
            LinearOp.NE -> {
                activeDisequalities.add(ActiveDisequality(relation, premise, level))
                ComponentResult.Consistent
            }
        }
    }

    private fun applyPureIntegerRelation(
        relation: NormalizedRelation,
        premise: SearchAtomPremise,
        level: Int,
        context: SearchContext,
    ): ComponentResult {
        val ordered = relation.ordered
        var lcmDen = BIG_ONE
        for (i in 0 until ordered.size) {
            val den = ordered.coefficientAt(i).den
            if (den != BIG_ONE) {
                val g = lcmDen.gcd(den)
                lcmDen = (lcmDen / g) * den
            }
        }
        val intCoeffs = Array<BigInt>(ordered.size) { i ->
            val coeff = ordered.coefficientAt(i)
            coeff.num * (lcmDen / coeff.den)
        }
        var content = intCoeffs[0].abs()
        for (i in 1 until intCoeffs.size) {
            content = content.gcd(intCoeffs[i].abs())
        }
        val reducedCoeffs = List(intCoeffs.size) { (intCoeffs[it] / content).asFraction() }
        val reducedOrdered = ExactOrderedTerms(ordered.columns, reducedCoeffs)
        val scaledRhs = relation.rhs * BigFraction.of(lcmDen, content)
        return when (relation.op) {
            LinearOp.EQ -> {
                if (!scaledRhs.isInteger) {
                    return ComponentResult.Conflict(context.explainAtoms(premise))
                }
                val first = assertLinearSide(reducedOrdered, upper = true, scaledRhs, strict = false, premise, level)
                if (first !is ComponentResult.Consistent) return first
                assertLinearSide(reducedOrdered, upper = false, scaledRhs, strict = false, premise, level)
            }

            LinearOp.NE -> {
                if (!scaledRhs.isInteger) return ComponentResult.Consistent
                val reducedRel =
                    NormalizedRelation(reducedOrdered, LinearOp.NE, scaledRhs, strict = false, allInteger = true)
                activeDisequalities.add(ActiveDisequality(reducedRel, premise, level))
                ComponentResult.Consistent
            }

            LinearOp.LE -> {
                val tight = if (relation.strict) scaledRhs.ceil() - BigFraction.ONE else scaledRhs.floor()
                assertLinearSide(reducedOrdered, upper = true, tight, strict = false, premise, level)
            }

            LinearOp.GE -> {
                val tight = if (relation.strict) scaledRhs.floor() + BigFraction.ONE else scaledRhs.ceil()
                assertLinearSide(reducedOrdered, upper = false, tight, strict = false, premise, level)
            }
        }
    }

    private fun assertLinearSide(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        rhs: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
        level: Int,
    ): ComponentResult {
        if (!assertSingleTermBound(ordered, upper, rhs, strict, premise)) return ComponentResult.Indeterminate
        if (strict) {
            activeStrictLevels.add(level)
            val interior = withMarginTerm(ordered, if (upper) BigFraction.ONE else BigFraction.MINUS_ONE)
            if (!assertSingleTermBound(interior, upper, rhs, strict = false, premise)) {
                return ComponentResult.Indeterminate
            }
        }
        return ComponentResult.Consistent
    }

    private fun assertSingleTermBound(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        rhs: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
    ): Boolean {
        val normalized = normalizeSmtTerm(ordered)
        val canonical = canonicalTerms.intern(normalized.ordered)
        val lpColumn = resolveLpColumn(canonical) ?: return false
        val effectiveUpper = if (normalized.scale.signum() < 0) !upper else upper
        val effectiveBound = normalized.bound(rhs)
        return lp.assertBound(
            lpColumn,
            effectiveUpper,
            ExactLpSide(ExactLpNumber.of(effectiveBound), strict),
            premise,
        )
    }

    private fun resolveLpColumn(canonical: ExactOrderedTerms): Int? {
        if (canonical.size == 1) return canonical.columnAt(0)
        val state = lp.state ?: return null
        val existing = slackRowIndexByTerm[canonical]
        if (existing != null) return state.model.n + existing
        val id = state.rows.lastId + 1L
        val rowIndex = state.model.m
        val rowTerms = ExactLpRowTerms.Builder()
        canonical.forEach { column, coefficient ->
            rowTerms.add(column, ExactLpNumber.of(coefficient.negated()))
        }
        val appended = lp.append(
            LpScopedRow(
                id,
                rowTerms.build(),
                ExactLpNumber.of(0L),
                ExactLpColumn(ExactLpBounds(), integral = false),
            ),
            scoped = false,
        )
        if (!appended) return null
        slackRowIndexByTerm[canonical] = rowIndex
        val updated = lp.state ?: return null
        return updated.model.n + rowIndex
    }

    private fun solveCurrentRelaxation(context: SearchContext): ComponentResult {
        val state = lp.state ?: return ComponentResult.Indeterminate
        if (state.conflict != null) {
            val certified = lp.solve(claim = LpClaim.CONTRADICTION) ?: return ComponentResult.Indeterminate
            if (certified.verdict == LpVerdict.INFEASIBLE) {
                return ComponentResult.Conflict(lp.explainConflict(certified.conflictSupport, context))
            }
        }
        if (!context.consumeCheck()) return ComponentResult.Indeterminate
        val hasStrict = activeStrictLevels.size > 0
        var result = lp.solve(claim = LpClaim.FEASIBLE_COMPLETION) ?: return ComponentResult.Indeterminate
        if (result.verdict == LpVerdict.INFEASIBLE) {
            return ComponentResult.Conflict(lp.explainConflict(result.conflictSupport, context))
        }
        val structuralCount = declaredBounds.size
        var primal = result.exactPrimal?.take(structuralCount)
        if (hasStrict && (primal == null || primal[MARGIN_COLUMN] <= BigFraction.ZERO)) {
            if (primal == null || !satisfiesActiveStrict(primal)) {
                val boundResult = lp.solve(claim = LpClaim.BOUND) ?: return ComponentResult.Indeterminate
                if (boundResult.verdict == LpVerdict.INFEASIBLE) {
                    return ComponentResult.Conflict(lp.explainConflict(boundResult.conflictSupport, context))
                }
                if (boundResult.lowerBound?.let { it >= BigFraction.ZERO } == true) {
                    return ComponentResult.Conflict(lp.explainConflict(boundResult.bound?.support, context))
                }
                val boundPrimal = boundResult.exactPrimal?.take(structuralCount)
                if (boundPrimal != null &&
                    (boundPrimal[MARGIN_COLUMN] > BigFraction.ZERO || satisfiesActiveStrict(boundPrimal))
                ) {
                    primal = boundPrimal
                } else {
                    return ComponentResult.Indeterminate
                }
            }
        }
        if (primal == null) return ComponentResult.Indeterminate
        candidatePoint = primal
        dirty = false
        return ComponentResult.Consistent
    }

    private fun splitViolatedDisequality(disequality: ActiveDisequality, context: SearchContext): ComponentCheck {
        val rel = disequality.relation
        val sourceTerms = orderedToSourceTerms(rel.ordered) ?: return ComponentCheck.Indeterminate
        val lowerAtom: SearchTheoryAtom
        val upperAtom: SearchTheoryAtom
        if (rel.allInteger && rel.rhs.isInteger) {
            lowerAtom = SourceBoundAtom.integerSplit(context, sourceTerms, rel.rhs - BigFraction.ONE)
                ?: return ComponentCheck.Indeterminate
            upperAtom = SourceBoundAtom.integerSplit(context, sourceTerms, rel.rhs)
                ?: return ComponentCheck.Indeterminate
        } else {
            lowerAtom = SourceBoundAtom.rationalSplit(context, sourceTerms, rel.rhs, strict = true)
                ?: return ComponentCheck.Indeterminate
            upperAtom = SourceBoundAtom.rationalSplit(context, sourceTerms, rel.rhs, strict = false)
                ?: return ComponentCheck.Indeterminate
        }
        val ltLit = lowerAtom.positive.literal
        val gtLit = upperAtom.negative.literal
        val premiseClause = context.explainAtoms(disequality.premise)
            ?: return ComponentCheck.Indeterminate
        val lemma = IntArray(premiseClause.literals.size + 2)
        premiseClause.literals.copyInto(lemma)
        lemma[premiseClause.literals.size] = ltLit
        lemma[premiseClause.literals.size + 1] = gtLit
        return when (val added = context.addLemma(SearchExplanation(lemma))) {
            ComponentResult.Consistent -> ComponentCheck.Feasible
            is ComponentResult.Conflict -> ComponentCheck.Infeasible(added.explanation)
            ComponentResult.Indeterminate -> ComponentCheck.Indeterminate
        }
    }

    private fun mostFractionalInteger(point: List<BigFraction>): Int {
        var best = -1
        var bestDistance = BigFraction.ONE
        val half = BigFraction.of(1L, 2L)
        for (intId in 0 until intColumns.size) {
            val value = point[intColumns[intId]]
            if (value.isInteger) continue
            val frac = value - value.floor()
            val distance = if (frac >= half) frac - half else half - frac
            if (best < 0 || distance < bestDistance) {
                best = intId
                bestDistance = distance
            }
        }
        return best
    }

    private sealed interface LatticeOutcome {
        data object Infeasible : LatticeOutcome
        data class FoundPoint(val point: List<BigFraction>) : LatticeOutcome
        data class Split(val alternatives: List<SearchDecision>) : LatticeOutcome
        data object Unavailable : LatticeOutcome
    }

    private fun tryLatticeReduction(context: SearchContext): LatticeOutcome {
        val totalReals = realColumns.size
        val totalInts = intColumns.size
        val totalCols = totalReals + totalInts
        if (totalInts == 0 || totalCols > MAX_LATTICE_COLUMNS) return LatticeOutcome.Unavailable
        val colToCompact = IntArray(declaredBounds.size) { -1 }
        for (r in 0 until totalReals) colToCompact[realColumns[r]] = r
        for (i in 0 until totalInts) colToCompact[intColumns[i]] = totalReals + i
        val rows = collectActiveInequalities(colToCompact) ?: return LatticeOutcome.Unavailable
        if (rows.isEmpty() || rows.size > MAX_LATTICE_ROWS) return LatticeOutcome.Unavailable
        val budget = SourceLpBudget(
            solveContext = { LpSolveContext.Production },
            onWork = { stats -> lpStop.charge(stats.preparationWork + stats.floatWork + stats.continuationWork) },
        )
        val reduction = reduceInequalities(rows, totalReals, totalInts, budget, lpStop)
        return when (reduction) {
            ExactLiraReduction.Infeasible -> LatticeOutcome.Infeasible
            ExactLiraReduction.Interrupted -> LatticeOutcome.Unavailable
            is ExactLiraReduction.Bounded -> try {
                when (val solved = reduction.solver.solve(SearchNode(), emptyList(), lpStop)) {
                    ExactReducedSearchResult.Infeasible -> LatticeOutcome.Infeasible
                    ExactReducedSearchResult.Interrupted -> LatticeOutcome.Unavailable
                    is ExactReducedSearchResult.Found -> {
                        val structural = MutableList(declaredBounds.size) { BigFraction.ZERO }
                        structural[MARGIN_COLUMN] = BigFraction.ONE
                        for (r in 0 until totalReals) structural[realColumns[r]] = solved.sourceValues[r]
                        for (i in 0 until totalInts) structural[intColumns[i]] = solved.sourceValues[totalReals + i]
                        if (verifyPointAgainstAllActive(structural)) {
                            LatticeOutcome.FoundPoint(structural)
                        } else {
                            LatticeOutcome.Unavailable
                        }
                    }

                    is ExactReducedSearchResult.Split -> {
                        val transformedRow = reduction.system.transformedIntegerCoefficients(solved.integer)
                        val terms = ArrayList<SourceBoundTerm>(transformedRow.index.size)
                        for (entry in 0 until transformedRow.index.size) {
                            terms.add(
                                SourceBoundTerm(
                                    SearchIntValue(transformedRow.index[entry]),
                                    transformedRow.value[entry].asFraction(),
                                ),
                            )
                        }
                        val atom = SourceBoundAtom.integerSplit(context, terms, solved.floor.asFraction())
                            ?: return LatticeOutcome.Unavailable
                        LatticeOutcome.Split(atom.alternatives())
                    }
                }
            } finally {
                reduction.close()
            }
        }
    }

    private fun reduceInequalities(
        rows: List<ExactRationalInequality>,
        realCols: Int,
        intCols: Int,
        budget: SourceLpBudget,
        stop: ExecutionControl,
    ): ExactLiraReduction {
        val total = realCols + intCols
        val primary = reduceInequalitySubset(rows, realCols, intCols, budget, stop)
        if (primary != ExactLiraReduction.Interrupted) return primary
        val equalities = budget.run(rows, total, stop) { token ->
            sourceEqualityRows(rows, total, budget, token)
        }
        if (equalities != null && equalities.isNotEmpty() && equalities.size < rows.size) {
            val subset = reduceInequalitySubset(equalities, realCols, intCols, budget, stop)
            if (subset == ExactLiraReduction.Infeasible) return subset
            (subset as? ExactLiraReduction.Bounded)?.close()
        }
        return ExactLiraReduction.Interrupted
    }

    private fun reduceInequalitySubset(
        rows: List<ExactRationalInequality>,
        realCols: Int,
        intCols: Int,
        budget: SourceLpBudget,
        stop: ExecutionControl,
    ): ExactLiraReduction = budget.run(rows, realCols + intCols, stop) { token ->
        when (val split = sourceDoubleBoundedSplit(rows, realCols + intCols, budget, token)) {
            ExactDoubleBoundedSplit.Infeasible -> ExactLiraReduction.Infeasible
            ExactDoubleBoundedSplit.Unknown -> ExactLiraReduction.Interrupted
            is ExactDoubleBoundedSplit.Split -> {
                val transformed = exactMixedEchelonHermite(split.bounded, realCols, intCols, token)
                    ?: return@run ExactLiraReduction.Interrupted
                val bounds = exactMixedTriangularBounds(transformed)
                if (bounds.inconsistent) {
                    ExactLiraReduction.Infeasible
                } else {
                    ExactLiraReduction.Bounded(
                        transformed,
                        bounds,
                        split.unbounded.map(rows::get),
                        rows,
                        budget,
                    )
                }
            }
        }
    } ?: ExactLiraReduction.Interrupted

    private fun collectActiveInequalities(colToCompact: IntArray): List<ExactRationalInequality>? {
        val rows = ArrayList<ExactRationalInequality>()
        for (col in 1 until declaredBounds.size) {
            val compact = colToCompact[col]
            if (compact < 0) continue
            val bounds = declaredBounds[col]
            bounds.lower?.let { lo ->
                rows.add(ExactRationalInequality(intArrayOf(compact), listOf(BigFraction.MINUS_ONE), lo.negated()))
            }
            bounds.upper?.let { hi ->
                rows.add(ExactRationalInequality(intArrayOf(compact), listOf(BigFraction.ONE), hi))
            }
        }
        fun appendRelation(rel: NormalizedRelation) {
            if (rel.op == LinearOp.NE || rel.ordered.isEmpty()) return
            val ordered = rel.ordered
            val compactCols = IntArray(ordered.size)
            val coeffs = ArrayList<BigFraction>(ordered.size)
            for (i in 0 until ordered.size) {
                compactCols[i] = colToCompact[ordered.columnAt(i)]
                coeffs.add(ordered.coefficientAt(i))
            }
            val pairs = compactCols.indices.map { compactCols[it] to coeffs[it] }.sortedBy { it.first }
            val sortedCols = IntArray(pairs.size) { pairs[it].first }
            val sortedCoeffs = List(pairs.size) { pairs[it].second }
            when (rel.op) {
                LinearOp.LE -> rows.add(ExactRationalInequality(sortedCols, sortedCoeffs, rel.rhs, rel.strict))
                LinearOp.GE -> rows.add(
                    ExactRationalInequality(
                        sortedCols,
                        sortedCoeffs.map { it.negated() },
                        rel.rhs.negated(),
                        rel.strict,
                    ),
                )
                LinearOp.EQ -> {
                    rows.add(ExactRationalInequality(sortedCols, sortedCoeffs, rel.rhs, strict = false))
                    rows.add(
                        ExactRationalInequality(
                            sortedCols,
                            sortedCoeffs.map { it.negated() },
                            rel.rhs.negated(),
                            strict = false,
                        ),
                    )
                }
                LinearOp.NE -> Unit
            }
        }
        for (row in unconditionalRows) appendRelation(row.relation)
        for (entry in assertedStack) appendRelation(entry.relation)
        return rows
    }

    private fun explainAllActivePremises(context: SearchContext): SearchExplanation? {
        val leaves = ArrayList<SearchAtomPremise>(assertedStack.size)
        for (entry in assertedStack) leaves.add(entry.premise)
        return context.explainAtoms(SearchAtomPremise.All(leaves))
    }

    private fun satisfiesActiveStrict(point: List<BigFraction>): Boolean {
        for (row in unconditionalRows) {
            if (row.relation.strict && !relationSatisfied(row.relation, point)) return false
        }
        for (entry in assertedStack) {
            if (entry.relation.strict && !relationSatisfied(entry.relation, point)) return false
        }
        return true
    }

    private fun verifyPointAgainstAllActive(point: List<BigFraction>): Boolean {
        for (col in 1 until declaredBounds.size) {
            val value = point[col]
            val bounds = declaredBounds[col]
            if (bounds.integral && !value.isInteger) return false
            if (bounds.lower != null && value < bounds.lower) return false
            if (bounds.upper != null && value > bounds.upper) return false
        }
        for (row in unconditionalRows) {
            if (!relationSatisfied(row.relation, point)) return false
        }
        for (entry in assertedStack) {
            if (!relationSatisfied(entry.relation, point)) return false
        }
        return true
    }

    private fun relationSatisfied(relation: NormalizedRelation, point: List<BigFraction>): Boolean {
        val value = evaluateOrdered(relation.ordered, point)
        return when (relation.op) {
            LinearOp.LE -> if (relation.strict) value < relation.rhs else value <= relation.rhs
            LinearOp.GE -> if (relation.strict) value > relation.rhs else value >= relation.rhs
            LinearOp.EQ -> value == relation.rhs
            LinearOp.NE -> value != relation.rhs
        }
    }

    private fun evaluateOrdered(ordered: ExactOrderedTerms, point: List<BigFraction>): BigFraction {
        var sum = BigFraction.ZERO
        for (i in 0 until ordered.size) {
            sum += ordered.coefficientAt(i) * point[ordered.columnAt(i)]
        }
        return sum
    }

    private fun normalizeRelation(
        terms: List<SourceBoundTerm>,
        op: LinearOp,
        rhs: BigFraction,
        strict: Boolean,
    ): NormalizedRelation? {
        val effectiveStrict = if (op == LinearOp.EQ || op == LinearOp.NE) false else strict
        val combined = HashMap<Int, BigFraction>(terms.size * 2 + 1)
        for (term in terms) {
            if (term.coefficient.isZero) continue
            val column = when (val key = term.source) {
                is SearchRealValue -> {
                    if (key.variable !in 0 until realColumns.size) return null
                    realColumns[key.variable]
                }
                is SearchIntValue -> {
                    if (key.variable !in 0 until intColumns.size) return null
                    intColumns[key.variable]
                }
                else -> return null
            }
            val next = (combined[column] ?: BigFraction.ZERO) + term.coefficient
            if (next.isZero) combined.remove(column) else combined[column] = next
        }
        if (combined.isEmpty()) {
            return NormalizedRelation(ExactOrderedTerms.EMPTY, op, rhs, effectiveStrict, allInteger = false)
        }
        val ordered = ExactOrderedTerms(combined)
        var allInt = true
        for (i in 0 until ordered.size) {
            if (!declaredBounds[ordered.columnAt(i)].integral) {
                allInt = false
                break
            }
        }
        return NormalizedRelation(ordered, op, rhs, effectiveStrict, allInt)
    }

    private fun orderedToSourceTerms(ordered: ExactOrderedTerms): List<SourceBoundTerm>? {
        val result = ArrayList<SourceBoundTerm>(ordered.size)
        for (i in 0 until ordered.size) {
            val col = ordered.columnAt(i)
            val key = columnToSourceKey(col) ?: return null
            result.add(SourceBoundTerm(key, ordered.coefficientAt(i)))
        }
        return result
    }

    private fun columnToSourceKey(column: Int): com.eignex.klause.solver.search.SearchValueKey? {
        if (column !in 1 until declaredBounds.size) return null
        val id = columnToVarId[column]
        return if (declaredBounds[column].integral) SearchIntValue(id) else SearchRealValue(id)
    }

    private fun withMarginTerm(ordered: ExactOrderedTerms, marginCoeff: BigFraction): ExactOrderedTerms {
        // Margin column 0 precedes every user structural column (>= 1), keeping ExactOrderedTerms sorted.
        val columns = IntArray(ordered.size + 1)
        val coeffs = ArrayList<BigFraction>(ordered.size + 1)
        columns[0] = MARGIN_COLUMN
        coeffs.add(marginCoeff)
        for (i in 0 until ordered.size) {
            columns[i + 1] = ordered.columnAt(i)
            coeffs.add(ordered.coefficientAt(i))
        }
        return ExactOrderedTerms(columns, coeffs)
    }

    private fun canonicalEqualityKey(ordered: ExactOrderedTerms, rhs: BigFraction): EqualityKey {
        if (ordered.isEmpty()) return EqualityKey(ExactOrderedTerms.EMPTY, rhs)
        val normalized = normalizeSmtTerm(ordered)
        return EqualityKey(canonicalTerms.intern(normalized.ordered), normalized.bound(rhs))
    }

    private data class DeclaredColumnBounds(
        val lower: BigFraction?,
        val upper: BigFraction?,
        val integral: Boolean,
    )

    private data class NormalizedRelation(
        val ordered: ExactOrderedTerms,
        val op: LinearOp,
        val rhs: BigFraction,
        val strict: Boolean,
        val allInteger: Boolean,
    ) {
        fun complemented(): NormalizedRelation = when (op) {
            LinearOp.LE -> copy(op = LinearOp.GE, strict = !strict)
            LinearOp.GE -> copy(op = LinearOp.LE, strict = !strict)
            LinearOp.EQ -> copy(op = LinearOp.NE, strict = false)
            LinearOp.NE -> copy(op = LinearOp.EQ, strict = false)
        }
    }

    private class UnconditionalRow(val relation: NormalizedRelation, var assertedDepth: Int)

    private class GuardedRow(
        val literal: Int,
        val relation: NormalizedRelation,
        val reified: Boolean,
        var minSeenDepth: Int,
    )

    private data class AssertedRelation(
        val relation: NormalizedRelation,
        val premise: SearchAtomPremise,
        val level: Int,
    )

    private data class ActiveDisequality(
        val relation: NormalizedRelation,
        val premise: SearchAtomPremise,
        val level: Int,
    )

    private data class EqualityKey(val ordered: ExactOrderedTerms, val rhs: BigFraction)

    private companion object {
        const val MARGIN_COLUMN = 0
        const val LATTICE_REDUCTION_THRESHOLD = 4
        const val MAX_LATTICE_COLUMNS = 128
        const val MAX_LATTICE_ROWS = 256
    }
}
