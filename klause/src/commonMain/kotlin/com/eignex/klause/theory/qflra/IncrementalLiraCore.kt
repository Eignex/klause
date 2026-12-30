package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.ExactRowForm
import com.eignex.klause.ir.ExactRowTermPool
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.holds
import com.eignex.klause.lp.ExactMixedEchelonHermite
import com.eignex.klause.lp.IntegerRowRounding
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.asFraction
import com.eignex.klause.lp.bounding.LpPremisedBound
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSeparatorGate
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.ExactLpWitness
import com.eignex.klause.lp.engine.ExponentialAttemptBackoff
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpExactSupport
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpStructuralColumn
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.ProductionLpCertificationPolicy
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.lp.engine.support
import com.eignex.klause.lp.exactColumnLower
import com.eignex.klause.lp.exactColumnUpper
import com.eignex.klause.lp.exactRow
import com.eignex.klause.lp.rowsInto
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchTheoryAtom
import com.eignex.klause.solver.search.SearchValueKey
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.stats.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import kotlin.math.abs

internal enum class MarginPosition {
    // Structural column 0 is reserved for the strict-feasibility margin `e in [0, 1]`.
    Leading,

    // Margin column `e in [0, 1]` follows all pre-registered static columns.
    Trailing,

    // No auxiliary margin column; strict bounds use exact LP sides directly.
    None,
}

internal data class DeclaredColumnBounds(
    val lower: BigFraction?,
    val upper: BigFraction?,
    val integral: Boolean,
)

internal data class NormalizedLinearRelation(
    val ordered: ExactOrderedTerms,
    val op: LinearOp,
    val rhs: BigFraction,
    val strict: Boolean,
    val allInteger: Boolean,
    val integerReduced: Boolean = false,
) {
    fun complemented(): NormalizedLinearRelation = when (op) {
        LinearOp.LE -> copy(op = LinearOp.GE, strict = !strict, integerReduced = false)
        LinearOp.GE -> copy(op = LinearOp.LE, strict = !strict, integerReduced = false)
        LinearOp.EQ -> copy(op = LinearOp.NE, strict = false, integerReduced = false)
        LinearOp.NE -> copy(op = LinearOp.EQ, strict = false, integerReduced = false)
    }
}

internal sealed interface ReducedIntegerRelation {
    data class Relation(val relation: NormalizedLinearRelation) : ReducedIntegerRelation
    data object Tautology : ReducedIntegerRelation
    data object Contradiction : ReducedIntegerRelation
}

internal data class ActiveDisequality(
    val relation: NormalizedLinearRelation,
    val premise: SearchAtomPremise,
    val level: Int,
)

internal data class PremisedSmtComparison(val comparison: ExactComparison, val premise: SearchAtomPremise)

internal data class DerivedDisequalitySide(val direction: LinearOp, val premise: SearchAtomPremise)

internal data class EqualityKey(val ordered: ExactOrderedTerms, val rhs: BigFraction)

internal sealed interface RelaxationSolveOutcome {
    data class Conflict(
        val explanation: SearchExplanation?,
        val certified: CertifiedLpResult? = null,
    ) : RelaxationSolveOutcome

    data class Feasible(
        val primal: List<BigFraction>,
        val certified: CertifiedLpResult,
        val marginSatisfied: Boolean,
    ) : RelaxationSolveOutcome

    data class Indeterminate(val certified: CertifiedLpResult? = null) : RelaxationSolveOutcome
}

internal sealed interface LatticeReductionOutcome {
    data class Infeasible(val explanation: SearchExplanation?) : LatticeReductionOutcome
    data class FoundPoint(val point: List<BigFraction>) : LatticeReductionOutcome
    data class Split(val alternatives: List<SearchDecision>) : LatticeReductionOutcome
    data object Unavailable : LatticeReductionOutcome
}

internal sealed interface MixedRecoveryOutcome {
    data class FoundPoint(val point: List<BigFraction>) : MixedRecoveryOutcome
    data class Conflict(val explanation: SearchExplanation?, val stage: String) : MixedRecoveryOutcome
    data class Split(val alternatives: List<SearchDecision>) : MixedRecoveryOutcome
    data object Unavailable : MixedRecoveryOutcome
}

internal sealed interface PointVerificationResult {
    data object Valid : PointVerificationResult
    data object Invalid : PointVerificationResult
    class ViolatedDisequality(val disequality: ActiveDisequality) : PointVerificationResult
}

// Shared exact linear-arithmetic core backing both IncrementalLiraComponent and ExactLiraSearchComponent.
// Owns structural and slack column layout, canonical term interning and fixed-column substitution,
// strict-margin / symbolic-strict bound assertion, batched LP flushing, Farkas conflict explanations,
// active disequality derivation and splitting, retained-point rechecks, trail retraction,
// tableau GMI cuts, mixed-point completion, and double-bounded lattice reduction.
//
// Each normalized multi-column term gets one slack column, so every asserted atom is a bound on a single column;
// Dutertre and de Moura, "A Fast Linear-Arithmetic Solver for DPLL(T)", CAV 2006,
// https://doi.org/10.1007/11817963_11.
internal class IncrementalLiraCore(
    val lp: LpPropagator,
    private val modelKey: Any = Any(),
    private val marginPosition: MarginPosition = MarginPosition.Leading,
    private val solveContext: () -> LpSolveContext = { LpSolveContext.Production },
    lpTuning: LpTuning = LpTuning.DEFAULT,
    onWork: (SourceLpWorkStats) -> Unit = {},
) : AutoCloseable {
    private val realColumns = IntArrayList()
    private val intColumns = IntArrayList()
    private val columnToVarId = IntArrayList()
    private val declaredBounds = ArrayList<DeclaredColumnBounds>()
    private val declaredFixed = HashMap<Int, FixedSmtColumn>()

    var marginColumnIndex: Int = -1
        private set

    val usesStrictMargin: Boolean get() = marginColumnIndex >= 0
    val realVarCount: Int get() = realColumns.size
    val intVarCount: Int get() = intColumns.size
    val structuralCount: Int get() = declaredBounds.size
    val hasDeclaredFixed: Boolean get() = declaredFixed.isNotEmpty()
    val activeStrictCount: Int get() = activeStrictLevels.size
    val intBranchDepth: Int get() = intBranchLevels.size
    val activeDisequalities: List<ActiveDisequality> get() = activeDisequalityStack
    val unconditionalRowCount: Int get() = unconditionalRows.size
    val assertedCount: Int get() = assertedStack.size

    var installed: Boolean = false
        private set
    private var installedStructuralCount: Int = 0
    val hasPendingColumns: Boolean get() = installed && installedStructuralCount < declaredBounds.size
    var declined: Boolean = false
    var closed: Boolean = false
        private set
    var dirty: Boolean = true
    var latticeInfeasible: Boolean = false
    var candidatePoint: List<BigFraction>? = null
        set(value) {
            field = value
            gmiAttempted = false
        }

    var mixedPointCompletionEnabled: Boolean = false
        private set
    private var gmiTrialGate: LpSeparatorGate? = null

    // Backs off exact bound reconstruction on a zero margin while the reconstructed dual keeps being rejected;
    // direct bound checks stay active.
    private val strictMarginBoundBackoff = ExponentialAttemptBackoff(
        STRICT_MARGIN_BOUND_BACKOFF_THRESHOLD,
        STRICT_MARGIN_BOUND_BACKOFF_INITIAL,
        STRICT_MARGIN_BOUND_BACKOFF_MAX,
    )
    private var retainedGmiBasis: SmtGmiBasis? = null
    private var gmiAttempted: Boolean = false
    private var floatCandidate: DoubleArray? = null

    val hasFloatCandidate: Boolean get() = floatCandidate != null
    val currentFloatCandidate: DoubleArray? get() = floatCandidate

    private val canonicalTerms = ExactRowTermPool()
    private val normalized = HashMap<ExactOrderedTerms, SmtTermSlot>()
    private val slackRowIndexByTerm = HashMap<ExactOrderedTerms, Int>()
    private val slackTermsByRowIndex = ArrayList<ExactOrderedTerms>()

    // Definitions that the term maps already hold and the LP does not. Every append rebuilds the numerical owner, so
    // they go in together before the bounds that use them.
    private val undefinedRows = ArrayList<LpScopedRow>()

    private val unconditionalRows = ArrayList<UnconditionalRow>()
    private var pendingUnconditionalCount = 0
    private val assertedStack = ArrayList<AssertedRelation>()
    private var flushedCount = 0
    private val activeDisequalityStack = ArrayList<ActiveDisequality>()
    private val activeStrictLevels = IntArrayList()
    private val intBranchLevels = IntArrayList()

    private var checkedPoint: List<BigFraction>? = null
    private val pointChecks = PointChecks()
    private var checkedFloatPoint: DoubleArray? = null
    private val floatPointChecks = PointChecks()
    private var pendingPointProof: PendingPointProof? = null
    private var definitionPoint = HashMap<Int, BigFraction>()
    private var sourcePoint = HashMap<ExactOrderedTerms, BigFraction>()

    private val latticeFunding = LatticeReductionFunding(solveContext, lpTuning.sourceLpWorkQuantum, onWork)
    private val completionBudget = SourceLpBudget(
        Int.MAX_VALUE,
        solveContext = solveContext,
        onWork = onWork,
        lpTuning = lpTuning,
    )

    init {
        if (marginPosition == MarginPosition.Leading) {
            marginColumnIndex = 0
            columnToVarId.add(-1)
            declaredBounds.add(DeclaredColumnBounds(BigFraction.ZERO, BigFraction.ONE, integral = false))
        }
    }

    fun realColumn(variable: Int): Int = realColumns[variable]

    fun intColumn(variable: Int): Int = intColumns[variable]

    fun declaredLower(column: Int): BigFraction? = declaredBounds[column].lower

    fun declaredUpper(column: Int): BigFraction? = declaredBounds[column].upper

    fun isDeclaredFixed(column: Int): Boolean = column in declaredFixed

    fun observeSearchWork(work: Long) {
        latticeFunding.observeSearch(work)
    }

    fun enableMixedPointCompletion() {
        mixedPointCompletionEnabled = true
    }

    fun enableTableauGmi() {
        val ctx = solveContext()
        if (!ctx.numericalDeductions && ctx.certificationPolicy === ProductionLpCertificationPolicy) {
            gmiTrialGate = LpSeparatorGate(count = 1, warmup = 1, window = 1)
        }
    }

    fun captureGmiBasis(floatResult: FloatLpResult?) {
        if (gmiTrialGate != null && floatResult != null) {
            retainedGmiBasis = SmtGmiBasis.capture(floatResult)
        }
    }

    fun clearFloatCandidate() {
        floatCandidate = null
    }

    fun captureFloatCandidate(floatRes: FloatLpResult?, stop: ExecutionControl): Boolean {
        if (!mixedPointCompletionEnabled || floatRes == null || !floatRes.optimal || intVarCount == 0) return false
        if (solveContext().certificationPolicy !== ProductionLpCertificationPolicy) return false
        val coordinates = if (marginPosition == MarginPosition.None) realVarCount + intVarCount else structuralCount
        stop.charge(coordinates.toLong())
        if (stop() || floatRes.primal.size < coordinates) return false
        floatCandidate = floatRes.primal.copyOf(coordinates)
        return true
    }

    fun resetGmiAttempt() {
        gmiAttempted = false
    }

    // Pre-register every real and integer coordinate of a static Problem in source column order.
    fun registerStaticProblemColumns(problem: Problem) {
        check(!installed) { "static columns must be registered before installation" }
        check(marginPosition != MarginPosition.Leading) { "static layout cannot use a leading margin column" }
        for (real in 0 until problem.numRealVars) {
            val lo = problem.realLower[real].takeIf(Double::isFinite)?.asFraction()
            val hi = problem.realUpper[real].takeIf(Double::isFinite)?.asFraction()
            registerColumn(lo, hi, integral = false)
        }
        for (integer in 0 until problem.numIntVars) {
            val lo = problem.intBounds.lowerAsBigInteger(integer)?.asFraction()
            val hi = problem.intBounds.upperAsBigInteger(integer)?.asFraction()
            registerColumn(lo, hi, integral = true)
        }
        if (marginPosition == MarginPosition.Trailing) {
            marginColumnIndex = declaredBounds.size
            columnToVarId.add(-1)
            declaredBounds.add(DeclaredColumnBounds(BigFraction.ZERO, BigFraction.ONE, integral = false))
        }
    }

    // Append a real variable dynamically, returning its zero-based real variable id.
    fun addRealVariable(lower: BigFraction? = null, upper: BigFraction? = null): Int =
        appendVariable(lower, upper, integral = false)

    // Append an integer variable dynamically, returning its zero-based integer variable id.
    fun addIntVariable(lower: BigInt? = null, upper: BigInt? = null): Int =
        appendVariable(lower?.asFraction(), upper?.asFraction(), integral = true)

    private fun appendVariable(lower: BigFraction?, upper: BigFraction?, integral: Boolean): Int {
        check(!closed) { "incremental linear core is closed" }
        check(marginPosition != MarginPosition.Trailing || !installed) {
            "cannot append columns past a trailing margin after installation"
        }
        val variable = registerColumn(lower, upper, integral)
        if (installed && !declined) releasePoint()
        dirty = true
        return variable
    }

    private fun registerColumn(lower: BigFraction?, upper: BigFraction?, integral: Boolean): Int {
        val column = declaredBounds.size
        val columns = if (integral) intColumns else realColumns
        val varId = columns.size
        columns.add(column)
        columnToVarId.add(varId)
        declaredBounds.add(DeclaredColumnBounds(lower, upper, integral))
        if (lower != null && upper != null && lower == upper) {
            declaredFixed[column] = FixedSmtColumn(lower, SearchAtomPremise.All(emptyList()))
        }
        return varId
    }

    private fun declaredColumn(column: Int): ExactLpColumn {
        val bounds = declaredBounds[column]
        return ExactLpColumn(
            ExactLpBounds(
                bounds.lower?.let { ExactLpSide(ExactLpNumber.of(it)) },
                bounds.upper?.let { ExactLpSide(ExactLpNumber.of(it)) },
            ),
            integral = bounds.integral,
            tag = if (column == marginColumnIndex) -1 else column,
        )
    }

    // Flush all deferred structural column declarations to the installed LP in one batch.
    fun flushPendingColumns(stop: ExecutionControl? = null): Boolean {
        if (!installed || declined || closed) return false
        val pendingCount = declaredBounds.size - installedStructuralCount
        if (pendingCount <= 0) return true
        val extraStop = stop ?: ExecutionControl.Never
        if (lp.pollStopped(extraStop)) return false
        val start = installedStructuralCount
        val columns = ArrayList<LpStructuralColumn>(pendingCount)
        for (col in start until declaredBounds.size) {
            if (lp.pollStopped(extraStop)) return false
            columns.add(LpStructuralColumn(declaredColumn(col)))
        }
        val appended = if (stop == null || stop === ExecutionControl.Never) {
            lp.append(columns, emptyList(), scoped = false)
        } else {
            lp.append(columns, emptyList(), scoped = false, token = stop)
        }
        if (!appended) {
            if (lp.state == null || !lp.isStopped(extraStop)) declined = true
            return false
        }
        installedStructuralCount = declaredBounds.size
        return true
    }

    // Adds to [terms] what a source row needs a slack for: its own term and, with a margin column, the one that each
    // strict side of [strictSides] bounds.
    fun preInternRow(form: ExactRowForm, strictSides: List<LinearOp>, terms: MutableSet<ExactOrderedTerms>) {
        val ordered = form.ordered
        if (ordered.isEmpty()) return
        fun include(term: NormalizedSmtTerm) {
            if (term.ordered.size != 1) terms.add(term.ordered)
        }
        include(preInternTerm(ordered))
        for (side in strictSides) {
            val reversed = side == LinearOp.GE
            val oriented = if (reversed) ordered.negated() else ordered
            preInternStrictMarginTerm(oriented, ordered, reversed)?.let(::include)
        }
    }

    // Pre-intern and normalize a term against declared fixed columns for static initial rows.
    fun preInternTerm(ordered: ExactOrderedTerms): NormalizedSmtTerm {
        val slot = normalized.getOrPut(ordered) { SmtTermSlot(intern(ordered, declaredFixed)) }
        return slot.term
    }

    // Pre-intern a strict-margin shifted variant of positive for a trailing margin column.
    fun preInternStrictMarginTerm(
        ordered: ExactOrderedTerms,
        positive: ExactOrderedTerms,
        reversed: Boolean,
    ): NormalizedSmtTerm? {
        val margin = marginColumnIndex
        if (margin < 0 || ordered.isEmpty()) return null
        val interior = withMarginTerm(ordered, BigFraction.ONE)
        val slot = normalized.getOrPut(interior) {
            val baseTerm = if (marginPosition == MarginPosition.Trailing) {
                normalized[positive]?.term?.withMargin(margin, reversed = reversed)
            } else {
                null
            }
            SmtTermSlot(baseTerm?.let(::intern) ?: intern(interior, declaredFixed))
        }
        return slot.term
    }

    // Install the initial ExactLpModel with all registered columns and optional initial slack rows.
    fun install(
        initialTerms: List<ExactOrderedTerms> = emptyList(),
        stop: ExecutionControl? = null,
    ): Boolean {
        if (installed) return !declined
        if (stop?.invoke() == true) return false
        val structural = List(declaredBounds.size, ::declaredColumn)
        val logical = List(initialTerms.size) { ExactLpColumn(ExactLpBounds(), integral = false) }
        val entries = List(structural.size) { ArrayList<ExactLpEntry>() }
        initialTerms.forEachIndexed { row, term ->
            term.forEach { column, coefficient ->
                if (column in entries.indices && !coefficient.isZero) {
                    entries[column] += ExactLpEntry(row, ExactLpNumber.of(coefficient.negated()))
                }
            }
        }
        val model = ExactLpModel(
            matrix = entries,
            rhs = List(initialTerms.size) { ExactLpNumber.of(0L) },
            columns = structural + logical,
            rows = List(initialTerms.size) { ExactLpRow() },
            objective = ExactLpObjective(List(structural.size + initialTerms.size) {
                ExactLpNumber.of(if (it == marginColumnIndex) -1L else 0L)
            }),
        )
        val installedOk = if (stop == null) lp.install(modelKey, model) else lp.install(modelKey, model, stop)
        if (!installedOk) {
            declined = true
            return false
        }
        slackRowIndexByTerm.clear()
        slackTermsByRowIndex.clear()
        for (rowIndex in initialTerms.indices) {
            val term = initialTerms[rowIndex]
            slackRowIndexByTerm[term] = rowIndex
            slackTermsByRowIndex.add(term)
        }
        installedStructuralCount = declaredBounds.size
        installed = true
        return true
    }

    fun atLevel(depth: Int, stop: ExecutionControl? = null): Boolean {
        if (!installed || declined) return false
        val current = lp.state
        if (current != null && current.depth == depth) return true
        val ok = if (stop == null) lp.atLevel(depth) else lp.atLevel(depth, stop)
        if (ok) {
            lp.state?.let(::syncCheckedStatesAfterLevelChange)
        }
        return ok
    }

    // Empty scope pushes keep the exact same model, and pops below a checked state move to an ancestor whose active
    // bounds are a subset of the certified state. Updating the cached state token preserves O(changed)
    // incremental rechecks across scope pushes and backtracks.
    private fun syncCheckedStatesAfterLevelChange(updated: LpExactState) {
        pointChecks.changeLevel(updated)
        floatPointChecks.changeLevel(updated)
        val prevProof = pendingPointProof
        if (prevProof != null && (updated.model === prevProof.state.model || updated.depth < prevProof.state.depth)) {
            pendingPointProof = PendingPointProof(prevProof.point, updated)
        }
    }

    fun addUnconditionalRow(relation: NormalizedLinearRelation) {
        unconditionalRows.add(UnconditionalRow(relation, assertedDepth = -1))
        pendingUnconditionalCount++
        dirty = true
    }

    fun enqueueAssertion(relation: NormalizedLinearRelation, premise: SearchAtomPremise, level: Int) {
        assertedStack.add(AssertedRelation(relation, premise, level))
        dirty = true
    }

    fun recordIntBranch(level: Int) {
        intBranchLevels.add(level)
    }

    fun activeAssertedBoolPairs(): HashSet<Pair<NormalizedLinearRelation, Int>> {
        val active = HashSet<Pair<NormalizedLinearRelation, Int>>()
        for (entry in assertedStack) {
            val lit = (entry.premise as? SearchAtomPremise.Asserted)?.decision as? SearchDecision.Bool
            if (lit != null) active.add(entry.relation to lit.literal)
        }
        return active
    }

    // Retract trail-scoped assertions, active disequalities, strict/branch markers, and LP scopes.
    // Returns true when any linear-arithmetic state changed above decisionLevel.
    fun retract(decisionLevel: Int): Boolean {
        if (closed) return false
        var changed = false
        while (assertedStack.isNotEmpty() && assertedStack.last().level > decisionLevel) {
            assertedStack.removeAt(assertedStack.lastIndex)
            changed = true
        }
        if (flushedCount > assertedStack.size) flushedCount = assertedStack.size
        while (activeDisequalityStack.isNotEmpty() && activeDisequalityStack.last().level > decisionLevel) {
            activeDisequalityStack.removeAt(activeDisequalityStack.lastIndex)
            changed = true
        }
        if (retractStrictLevels(decisionLevel)) changed = true
        if (intBranchLevels.dropAbove(decisionLevel)) changed = true
        for (row in unconditionalRows) {
            if (row.assertedDepth > decisionLevel) {
                row.assertedDepth = -1
                pendingUnconditionalCount++
                changed = true
            }
        }
        // Unconditional scope retraction must finish even after a query work/time limit triggered popTo(0).
        if (installed && (lp.state?.depth ?: 0) > decisionLevel) {
            changed = true
            if (!lp.atLevel(decisionLevel, ExecutionControl.Never)) {
                declined = true
            } else {
                lp.state?.let(::syncCheckedStatesAfterLevelChange)
            }
        } else if (installed) {
            lp.state?.let(::syncCheckedStatesAfterLevelChange)
        }
        pointChecks.retract(decisionLevel)
        floatPointChecks.retract(decisionLevel)
        latticeInfeasible = false
        if (!changed) return false
        onRestart()
        return true
    }

    fun retractStrictLevels(decisionLevel: Int): Boolean = activeStrictLevels.dropAbove(decisionLevel)

    fun onRestart() {
        candidatePoint = null
        floatCandidate = null
        gmiAttempted = false
        latticeInfeasible = false
        dirty = true
    }

    fun releasePoint() {
        retainedGmiBasis = null
        floatCandidate = null
        checkedPoint = null
        pointChecks.accept(null)
        checkedFloatPoint = null
        floatPointChecks.accept(null)
        pendingPointProof = null
        definitionPoint = HashMap()
        sourcePoint = HashMap()
    }

    override fun close() {
        if (closed) return
        closed = true
        releasePoint()
        lp.close()
    }

    fun currentIntValue(variable: Int): BigInt? {
        if (variable !in 0 until intColumns.size) return null
        val value = candidatePoint?.getOrNull(intColumns[variable]) ?: return null
        return if (value.isInteger) value.num else null
    }

    fun currentRealValue(variable: Int): BigFraction? {
        if (variable !in 0 until realColumns.size) return null
        return candidatePoint?.getOrNull(realColumns[variable])
    }

    // Flush queued unconditional and trail-scoped relations into the LP.
    fun flushPending(context: SearchContext, gcdTightening: Boolean = true): ComponentResult = try {
        flushRelations(context, gcdTightening)
    } finally {
        forgetUndefinedRows()
    }

    private fun flushRelations(context: SearchContext, gcdTightening: Boolean): ComponentResult {
        if (hasPendingColumns && !flushPendingColumns()) return ComponentResult.Indeterminate
        val level = context.decisionLevel
        val hasPendingUnconditional = pendingUnconditionalCount > 0
        if (!hasPendingUnconditional && flushedCount >= assertedStack.size) return ComponentResult.Consistent
        val initialDepth = lp.state?.depth ?: return ComponentResult.Indeterminate
        if (initialDepth > level && !atLevel(level)) return ComponentResult.Indeterminate
        var currentDepth = lp.state?.depth ?: return ComponentResult.Indeterminate
        val batch = PremisedBoundBatch()
        val pendingUnconditionals = ArrayList<UnconditionalRow>()
        val pendingStrictLevels = IntArrayList()
        var pendingFlushed = flushedCount
        var committedDiseqSize = activeDisequalityStack.size
        fun rollbackPending() {
            while (activeDisequalityStack.size > committedDiseqSize) {
                activeDisequalityStack.removeAt(activeDisequalityStack.lastIndex)
            }
        }
        fun flushBatch(): Boolean {
            if (!defineRows()) {
                rollbackPending()
                return false
            }
            if (batch.bounds.isNotEmpty()) {
                val result = lp.assertBounds(batch.bounds)
                batch.clear()
                if (result is LpBoundBatchResult.Declined) {
                    rollbackPending()
                    return false
                }
            }
            for (i in pendingUnconditionals.indices) pendingUnconditionals[i].assertedDepth = currentDepth
            pendingUnconditionalCount -= pendingUnconditionals.size
            pendingUnconditionals.clear()
            for (i in 0 until pendingStrictLevels.size) activeStrictLevels.add(pendingStrictLevels[i])
            pendingStrictLevels.clear()
            flushedCount = pendingFlushed
            committedDiseqSize = activeDisequalityStack.size
            dirty = true
            return true
        }
        fun collect(relation: NormalizedLinearRelation, premise: SearchAtomPremise, at: Int): ComponentResult? =
            collectRelationBounds(
                relation, premise, at, context, gcdTightening, batch, pendingStrictLevels, ::flushBatch,
            )?.also { rollbackPending() }
        if (hasPendingUnconditional) {
            for (row in unconditionalRows) {
                if (row.assertedDepth >= 0) continue
                collect(row.relation, SearchAtomPremise.All(emptyList()), currentDepth)?.let { return it }
                pendingUnconditionals.add(row)
            }
        }
        while (pendingFlushed < assertedStack.size) {
            val entry = assertedStack[pendingFlushed]
            val targetDepth = maxOf(entry.level, currentDepth)
            if (targetDepth > currentDepth) {
                if (!flushBatch()) return ComponentResult.Indeterminate
                if (lp.state?.conflict != null) return ComponentResult.Consistent
                if (!atLevel(targetDepth)) return ComponentResult.Indeterminate
                currentDepth = targetDepth
            }
            collect(entry.relation, entry.premise, currentDepth)?.let { return it }
            pendingFlushed++
        }
        if (!flushBatch()) return ComponentResult.Indeterminate
        if (lp.state?.conflict == null && currentDepth < level && !atLevel(level)) return ComponentResult.Indeterminate
        return ComponentResult.Consistent
    }

    private fun collectRelationBounds(
        relation: NormalizedLinearRelation,
        premise: SearchAtomPremise,
        level: Int,
        context: SearchContext,
        gcdTightening: Boolean,
        out: PremisedBoundBatch,
        strictLevels: IntArrayList,
        flush: () -> Boolean,
    ): ComponentResult? {
        if (relation.ordered.isEmpty()) {
            val holds = relation.op.holds(-relation.rhs.signum(), relation.strict)
            return if (holds) null else ComponentResult.Conflict(context.explainAtoms(premise))
        }
        val effective = if (gcdTightening && relation.allInteger && !relation.integerReduced) {
            when (val reduced = reducePureInteger(relation)) {
                is ReducedIntegerRelation.Relation -> reduced.relation
                ReducedIntegerRelation.Tautology -> return null
                ReducedIntegerRelation.Contradiction -> return ComponentResult.Conflict(context.explainAtoms(premise))
            }
        } else {
            relation
        }
        // At root depth 0, direct structural bounds can expose fixings to later multi-term relations.
        if (lp.state?.depth == 0 && effective.ordered.size > 1 && out.hasBoundsBelow(structuralCount) && !flush()) {
            return ComponentResult.Indeterminate
        }
        if (effective.op == LinearOp.NE) {
            activeDisequalityStack.add(ActiveDisequality(effective, premise, level))
            return null
        }
        val strict = effective.strict && effective.op != LinearOp.EQ
        val bounds = ArrayList<LpPremisedBound>(2)
        if (effective.op != LinearOp.GE) {
            bounds += prepareBounds(effective.ordered, upper = true, effective.rhs, strict, premise)
                ?: return ComponentResult.Indeterminate
        }
        if (effective.op != LinearOp.LE) {
            bounds += prepareBounds(effective.ordered, upper = false, effective.rhs, strict, premise)
                ?: return ComponentResult.Indeterminate
        }
        bounds.forEach(out::add)
        if (strict && usesStrictMargin) strictLevels.add(level)
        return null
    }

    fun reducePureInteger(relation: NormalizedLinearRelation): ReducedIntegerRelation {
        if (!relation.allInteger || relation.ordered.isEmpty() || relation.integerReduced) {
            return ReducedIntegerRelation.Relation(relation)
        }
        val rounding = IntegerRowRounding(relation.ordered)
        val reducedOrdered = canonicalTerms.intern(rounding.terms)
        val scaledRhs = relation.rhs * rounding.scale
        val tight = when (relation.op) {
            LinearOp.EQ -> if (scaledRhs.isInteger) scaledRhs else return ReducedIntegerRelation.Contradiction
            LinearOp.NE -> if (scaledRhs.isInteger) scaledRhs else return ReducedIntegerRelation.Tautology
            LinearOp.LE -> if (relation.strict) scaledRhs.ceil() - BigFraction.ONE else scaledRhs.floor()
            LinearOp.GE -> if (relation.strict) scaledRhs.floor() + BigFraction.ONE else scaledRhs.ceil()
        }
        return ReducedIntegerRelation.Relation(
            NormalizedLinearRelation(
                reducedOrdered, relation.op, tight, strict = false, allInteger = true, integerReduced = true,
            ),
        )
    }

    fun assertRow(row: ExactRationalInequality, premise: SearchAtomPremise): Boolean = assertTerms(
        ExactOrderedTerms(row.columns, row.coefficients),
        upper = true,
        threshold = row.rhs,
        strict = row.strict,
        premise = premise,
    )

    fun assertComparison(comparison: ExactComparison, direction: LinearOp?, premise: SearchAtomPremise): Boolean {
        val rows = ArrayList<ExactRationalInequality>(2)
        comparison.integerTightened().rowsInto(rows, direction)
        for ((index, row) in rows.withIndex()) {
            val negated = comparison.op == LinearOp.GE ||
                (comparison.op == LinearOp.NE && direction == LinearOp.GE) ||
                (comparison.op == LinearOp.EQ && index == 1)
            val ordered = if (negated) comparison.ordered.negated() else comparison.ordered
            if (!assertTerms(ordered, upper = true, row.rhs, row.strict, premise)) return false
        }
        return true
    }

    fun assertComparisons(
        comparisons: List<PremisedSmtComparison>,
        stop: ExecutionControl,
        committed: (Int) -> Unit,
    ): Boolean = try {
        assertEach(comparisons, stop, committed)
    } finally {
        forgetUndefinedRows()
    }

    private fun assertEach(
        comparisons: List<PremisedSmtComparison>,
        stop: ExecutionControl,
        committed: (Int) -> Unit,
    ): Boolean {
        if (stop() || (hasPendingColumns && !flushPendingColumns(stop)) || lp.state == null) return false
        val batch = CoreSourceBoundBatch(lp, { defineRows(stop) }) { index, strict ->
            if (strict && usesStrictMargin) activeStrictLevels.add(lp.state?.depth ?: 0)
            committed(index)
        }
        for ((index, input) in comparisons.withIndex()) {
            if (stop.pollStop()) return false
            if (lp.state?.conflict != null) return true
            require(input.comparison.op != LinearOp.NE)
            // Direct source bounds can expose root fixings to the next comparison's normalization.
            if (lp.state?.depth == 0 && batch.hasBoundsBelow(structuralCount) && !batch.flush()) return batch.conflict
            val comparison = input.comparison
            val rows = ArrayList<ExactRationalInequality>(2)
            comparison.integerTightened().rowsInto(rows)
            var hasStrictRow = false
            for ((side, row) in rows.withIndex()) {
                if (stop.pollStop()) return false
                if (row.strict) hasStrictRow = true
                val negated = comparison.op == LinearOp.GE || (comparison.op == LinearOp.EQ && side == 1)
                val ordered = if (negated) comparison.ordered.negated() else comparison.ordered
                val bounds = prepareBounds(ordered, upper = true, row.rhs, row.strict, input.premise) ?: return false
                val consistent = bounds.all(batch::add)
                if (!consistent) {
                    if (side == rows.lastIndex) batch.complete(index, hasStrictRow)
                    return !stop() && (batch.flush() || batch.conflict)
                }
            }
            batch.complete(index, hasStrictRow)
        }
        return !stop() && (batch.flush() || batch.conflict)
    }

    fun assertAtom(atom: SourceBoundAtom, premise: SearchAtomPremise): Boolean {
        val terms = atom.terms
        if (marginPosition == MarginPosition.Leading) {
            val combined = combine(terms) ?: return false
            return assertTerms(ExactOrderedTerms(combined), atom.upper, atom.threshold, atom.strict, premise)
        }
        // Canonical source terms sort each typed segment; static LP columns place real coordinates first.
        val columns = IntArray(terms.size)
        val coefficients = MutableList(terms.size) { BigFraction.ZERO }
        var real = 0
        var integer = terms.count { it.source is SearchRealValue }
        for (term in terms) {
            val column = columnOf(term.source)
            if (column < 0) return false
            val index = if (term.source is SearchIntValue) integer++ else real++
            columns[index] = column
            coefficients[index] = term.coefficient
        }
        return assertTerms(
            ExactOrderedTerms(columns, coefficients), atom.upper, atom.threshold, atom.strict, premise,
        )
    }

    // The structural column of a registered variable, or -1.
    private fun columnOf(source: SearchValueKey): Int = when (source) {
        is SearchIntValue -> if (source.variable in 0 until intColumns.size) intColumns[source.variable] else -1
        is SearchRealValue -> if (source.variable in 0 until realColumns.size) realColumns[source.variable] else -1
        else -> -1
    }

    private fun combine(terms: List<SourceBoundTerm>): Map<Int, BigFraction>? {
        val combined = HashMap<Int, BigFraction>(terms.size * 2 + 1)
        for (term in terms) {
            if (term.coefficient.isZero) continue
            val column = columnOf(term.source)
            if (column < 0) return null
            val next = (combined[column] ?: BigFraction.ZERO) + term.coefficient
            if (next.isZero) combined.remove(column) else combined[column] = next
        }
        return combined
    }

    fun sourceTerms(atom: SourceBoundAtom): Map<Int, BigFraction>? {
        val expression = LinkedHashMap<Int, BigFraction>()
        for (term in atom.terms) {
            val column = columnOf(term.source)
            if (column < 0) return null
            expression[column] = term.coefficient
        }
        return expression
    }

    fun normalizeRelation(
        terms: List<SourceBoundTerm>,
        op: LinearOp,
        rhs: BigFraction,
        strict: Boolean,
    ): NormalizedLinearRelation? {
        val effectiveStrict = if (op == LinearOp.EQ || op == LinearOp.NE) false else strict
        val combined = combine(terms) ?: return null
        if (combined.isEmpty()) {
            return NormalizedLinearRelation(ExactOrderedTerms.EMPTY, op, rhs, effectiveStrict, allInteger = false)
        }
        val ordered = ExactOrderedTerms(combined)
        val allInt = ordered.columns.all { declaredBounds[it].integral }
        return NormalizedLinearRelation(ordered, op, rhs, effectiveStrict, allInt)
    }

    fun orderedToSourceTerms(ordered: ExactOrderedTerms): List<SourceBoundTerm>? {
        val result = ArrayList<SourceBoundTerm>(ordered.size)
        for (i in 0 until ordered.size) {
            val col = ordered.columnAt(i)
            val key = columnToSourceKey(col) ?: return null
            result.add(SourceBoundTerm(key, ordered.coefficientAt(i)))
        }
        return result
    }

    fun columnToSourceKey(column: Int): SearchValueKey? {
        if (column !in 0 until declaredBounds.size || column == marginColumnIndex) return null
        val id = columnToVarId[column]
        if (id < 0) return null
        return if (declaredBounds[column].integral) SearchIntValue(id) else SearchRealValue(id)
    }

    fun canonicalEqualityKey(ordered: ExactOrderedTerms, rhs: BigFraction): EqualityKey {
        if (ordered.isEmpty()) return EqualityKey(ExactOrderedTerms.EMPTY, rhs)
        val normalizedTerm = normalizeSmtTerm(ordered)
        return EqualityKey(canonicalTerms.intern(normalizedTerm.ordered), normalizedTerm.bound(rhs))
    }

    fun withMarginTerm(ordered: ExactOrderedTerms, marginCoeff: BigFraction): ExactOrderedTerms {
        val margin = marginColumnIndex
        check(margin >= 0) { "margin column is not configured" }
        if (marginPosition == MarginPosition.Trailing) {
            return ordered.withAppended(margin, marginCoeff)
        }
        val columns = IntArray(ordered.size + 1)
        val coeffs = ArrayList<BigFraction>(ordered.size + 1)
        columns[0] = margin
        coeffs.add(marginCoeff)
        for (i in 0 until ordered.size) {
            columns[i + 1] = ordered.columnAt(i)
            coeffs.add(ordered.coefficientAt(i))
        }
        return ExactOrderedTerms(columns, coeffs)
    }

    fun hasPositiveMargin(point: List<BigFraction>?): Boolean = if (usesStrictMargin && activeStrictCount > 0) {
        point?.getOrNull(marginColumnIndex)?.signum()?.let { it > 0 } == true
    } else {
        point != null
    }

    // Explain an LP conflict using its exact Farkas support when present, falling back to direct
    // contradictory bound support or the caller's complete active premises only when the LP produced
    // no support object (preserving null when a cited support bound has an unavailable premise).
    fun explainLpConflict(
        support: LpExactSupport?,
        context: SearchContext,
        fallbackPremises: (() -> SearchAtomPremise?)? = null,
    ): SearchExplanation? {
        if (support != null) {
            return lp.explainConflict(support, context)
        }
        if (context.cancelled()) return null
        val current = lp.state
        val directConflict = current?.conflict
        if (directConflict != null) return lp.explainConflict(directConflict.support(current), context)
        return fallbackPremises?.invoke()?.let(context::explainAtoms)
    }

    fun allActivePremise(): SearchAtomPremise {
        val leaves = ArrayList<SearchAtomPremise>(assertedStack.size)
        for (entry in assertedStack) leaves.add(entry.premise)
        return SearchAtomPremise.All(leaves)
    }

    fun explainAllActivePremises(context: SearchContext): SearchExplanation? =
        context.explainAtoms(allActivePremise())

    // If the LP already holds an immediate bound conflict, certify and explain it.
    fun solvePendingConflict(
        context: SearchContext,
        sparsePointRecovery: Boolean = false,
        onQueryComplete: (() -> Unit)? = null,
        fallbackPremises: (() -> SearchAtomPremise?)? = null,
    ): ComponentResult? {
        if (hasPendingColumns && !flushPendingColumns()) return ComponentResult.Indeterminate
        val state = lp.state ?: return ComponentResult.Indeterminate
        if (state.conflict == null) return null
        val certified = lp.solve(
            sparsePointRecovery = sparsePointRecovery,
            claim = LpClaim.CONTRADICTION,
            boundTarget = BigFraction.ZERO.takeIf { usesStrictMargin },
        )
        onQueryComplete?.invoke()
        if (certified == null) return ComponentResult.Indeterminate
        if (certified.verdict == LpVerdict.INFEASIBLE) {
            return ComponentResult.Conflict(explainLpConflict(certified.conflictSupport, context, fallbackPremises))
        }
        return null
    }

    // Solve the current LP relaxation with unified strict-margin escalation and Farkas conflict certification.
    fun solveRelaxation(
        context: SearchContext,
        partialConflictOnly: Boolean = false,
        sparsePointRecovery: Boolean = false,
        requirePositiveMargin: Boolean = usesStrictMargin,
        stop: ExecutionControl = ExecutionControl.Never,
        onQueryComplete: (() -> Unit)? = null,
        onZeroMarginCandidate: ((CertifiedLpResult) -> Boolean)? = null,
        fallbackPremises: (() -> SearchAtomPremise?)? = null,
    ): RelaxationSolveOutcome {
        if (hasPendingColumns && !flushPendingColumns(stop)) return RelaxationSolveOutcome.Indeterminate()
        val enforceMargin = usesStrictMargin && requirePositiveMargin && activeStrictCount > 0
        val marginCol = if (enforceMargin) marginColumnIndex else -1
        val allowBoundReconstruction = enforceMargin && strictMarginBoundBackoff.shouldAttempt()
        var result = if (partialConflictOnly) {
            lp.solvePartialConflict(
                strictMarginColumn = marginCol,
                allowBoundReconstruction = allowBoundReconstruction,
            )
        } else {
            lp.solve(
                sparsePointRecovery = sparsePointRecovery,
                claim = LpClaim.FEASIBLE_COMPLETION,
                boundTarget = BigFraction.ZERO.takeIf { enforceMargin },
                strictMarginColumn = marginCol,
                allowBoundReconstruction = allowBoundReconstruction,
            )
        }
        onQueryComplete?.invoke()
        if (result == null || stop()) return RelaxationSolveOutcome.Indeterminate(result)
        val attemptedFullMarginBound = observeInitialMarginBound(result, enforceMargin, allowBoundReconstruction)
        // If single-solve bound escalation did not prove margin <= 0 (e.g. a tiny positive margin within float
        // tolerance), run one exact feasibility completion without bound escalation to recover the interior point.
        if (!partialConflictOnly && enforceMargin && result.verdict != LpVerdict.INFEASIBLE &&
            result.exactPrimal == null && result.lowerBound?.let { it >= BigFraction.ZERO } != true &&
            !repeatsDeclinedRefutation(result) && !stop()
        ) {
            val recovered = lp.solve(
                sparsePointRecovery = sparsePointRecovery,
                claim = LpClaim.FEASIBLE_COMPLETION,
                boundTarget = BigFraction.ZERO,
                strictMarginColumn = -1,
            )
            onQueryComplete?.invoke()
            if (recovered != null) result = recovered
        }
        if (stop()) return RelaxationSolveOutcome.Indeterminate(result)
        var marginAccepted = hasPositiveMargin(result.exactPrimal)
        if (!partialConflictOnly && result.verdict != LpVerdict.INFEASIBLE &&
            enforceMargin && !marginAccepted &&
            result.lowerBound?.let { it >= BigFraction.ZERO } != true &&
            !repeatsDeclinedRefutation(result) && !stop()
        ) {
            if (onZeroMarginCandidate?.invoke(result) == true) {
                marginAccepted = true
            } else if (!attemptedFullMarginBound && (allowBoundReconstruction || result.exactPrimal != null)) {
                val escalated = lp.solve(
                    sparsePointRecovery = sparsePointRecovery,
                    claim = LpClaim.BOUND,
                    boundTarget = BigFraction.ZERO,
                )
                onQueryComplete?.invoke()
                if (escalated != null) {
                    if (escalated.reconstruction != null) {
                        recordMarginReconstruction(escalated)
                    }
                    result = escalated
                    marginAccepted = hasPositiveMargin(result.exactPrimal)
                }
            }
        }
        if (stop()) return RelaxationSolveOutcome.Indeterminate(result)
        captureGmiBasis(result.float)
        val marginConflict = enforceMargin &&
            result.lowerBound?.let { it >= BigFraction.ZERO } == true
        if (result.verdict == LpVerdict.INFEASIBLE || marginConflict) {
            val support = if (marginConflict) result.bound?.support else result.conflictSupport
            val explanation = explainLpConflict(support, context, fallbackPremises)
            return RelaxationSolveOutcome.Conflict(explanation, result)
        }
        val primal = result.exactPrimal?.take(structuralCount)
            ?: return RelaxationSolveOutcome.Indeterminate(result)
        return RelaxationSolveOutcome.Feasible(primal, result, marginAccepted)
    }

    private fun observeInitialMarginBound(
        result: CertifiedLpResult,
        enforceMargin: Boolean,
        allowBoundReconstruction: Boolean,
    ): Boolean {
        if (!enforceMargin || result.verdict == LpVerdict.INFEASIBLE) return false
        val certifiedConflict = result.lowerBound?.let { it >= BigFraction.ZERO } == true
        if (!isZeroFloatMargin(result)) return certifiedConflict
        if (!allowBoundReconstruction) {
            if (!certifiedConflict) strictMarginBoundBackoff.recordSkipped()
            return false
        }
        if (result.reconstruction != null) {
            recordMarginReconstruction(result)
            return true
        }
        return certifiedConflict || result.exactPrimal == null
    }

    private fun recordMarginReconstruction(result: CertifiedLpResult) {
        if (result.lowerBound?.let { it >= BigFraction.ZERO } == true) {
            strictMarginBoundBackoff.recordAccepted()
        } else if (result.bound == null && result.reconstruction?.dualRejection != null) {
            strictMarginBoundBackoff.recordDeclined()
        }
    }

    private fun isZeroFloatMargin(result: CertifiedLpResult): Boolean {
        val floatRes = result.float ?: return false
        if (!floatRes.optimal || marginColumnIndex !in floatRes.primal.indices) return false
        return floatRes.primal[marginColumnIndex] <= lpIntegralityTolerance(solveContext().feasibilityTolerance)
    }

    // A bound query over the same rows ends on the same float ray, which the feasibility query could not certify.
    private fun repeatsDeclinedRefutation(result: CertifiedLpResult): Boolean =
        result.float == null && result.exactPrimal == null &&
            lp.floatTermination == LpFloatTermination.INFEASIBLE_CANDIDATE

    fun retainCertifiedPoint(witness: ExactLpWitness): List<BigFraction> {
        val point = witness.primal.take(structuralCount)
        val state = lp.state
        pendingPointProof = if (state != null && witness.primal.size == structuralCount &&
            witness.certifiesBounds(state, Int.MAX_VALUE)
        ) PendingPointProof(point, state) else null
        return point
    }

    fun acceptsPoint(
        point: List<BigFraction>,
        stop: ExecutionControl,
        immutable: Boolean = false,
    ): Boolean {
        if (hasPendingColumns && !flushPendingColumns(stop)) return false
        val state = lp.state ?: return false
        if (point.size != structuralCount || !hasPositiveMargin(point) || state.conflict != null || stop()) return false
        val samePoint = if (immutable) point === checkedPoint else point == checkedPoint
        if (samePoint && pointChecks.stillRejectedIn(state)) return false
        val arithmetic = MixedPointArithmetic(stop)
        stop.charge(point.size.toLong())
        if (!samePoint) {
            if (!point.all(arithmetic::admitted)) return false
            checkedPoint = if (immutable) point else point.toList()
            pointChecks.accept(null)
            definitionPoint.clear()
            sourcePoint.clear()
        }
        val proof = pendingPointProof?.takeIf { it.point === point }
        val previousState = proof?.state ?: pointChecks.state
        fun accept(): Boolean {
            if (stop()) return false
            pointChecks.accept(state)
            if (proof != null) pendingPointProof = null
            return true
        }
        if (state.model === previousState?.model) return accept()
        val previous = previousState?.model
        val baseStructural = state.model.n
        fun holds(column: Int, value: BigFraction): Boolean {
            stop.charge(2L)
            if (stop.pollStop()) return false
            val metadata = state.model.column(column)
            if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
            val bounds = metadata.bounds
            if (bounds.lower?.let { !arithmetic.admitted(it.number.value) } == true ||
                bounds.upper?.let { !arithmetic.admitted(it.number.value) } == true
            ) return false
            return bounds.lower?.let { side ->
                value > side.number.value || (value == side.number.value && !side.strict)
            } != false && bounds.upper?.let { side ->
                value < side.number.value || (value == side.number.value && !side.strict)
            } != false
        }

        var failedColumn = -1

        // Every auxiliary column is defined by its source affine term; retraction changes only its bounds.
        fun acceptsColumn(column: Int): Boolean {
            val ok = if (column < baseStructural) {
                holds(column, point[column])
            } else {
                stop.charge(2L)
                if (stop.pollStop()) return false
                val metadata = state.model.column(column)
                if (metadata.bounds.lower == null && metadata.bounds.upper == null) return true
                if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
                val rowIndex = column - baseStructural
                val term = slackTermsByRowIndex.getOrNull(rowIndex) ?: return false
                val value = definitionPoint[rowIndex]
                    ?: term.valueAt(point, arithmetic)?.also { definitionPoint[rowIndex] = it } ?: return false
                holds(column, value)
            }
            if (!ok) failedColumn = column
            return ok
        }
        if (holdsAtColumns(state, previousState, pointChecks.failedColumn, ::acceptsColumn)) return accept()
        if (!stop()) pointChecks.reject(state, failedColumn)
        return false
    }

    // An accepted predecessor for the same point covers unchanged sides, including reusable affine definitions.
    // Only an incompatible layout transition needs a full column scan, [failedHint] first because it rejected this
    // point last.
    private fun holdsAtColumns(
        state: LpExactState,
        previous: LpExactState?,
        failedHint: Int,
        accepts: (Int) -> Boolean,
    ): Boolean {
        previous?.let { state.checkChangedBounds(it, accepts) }?.let { return it }
        val firstSlack = state.model.n
        if (failedHint in 0 until firstSlack + slackTermsByRowIndex.size && !accepts(failedHint)) return false
        return (0 until structuralCount).all(accepts) &&
            slackTermsByRowIndex.indices.all { accepts(firstSlack + it) }
    }

    // Partial-node fast path: checks whether a retained float LP primal still satisfies all active LP bounds.
    fun acceptsFloatPoint(point: DoubleArray, stop: ExecutionControl): Boolean {
        if (hasPendingColumns && !flushPendingColumns(stop)) return false
        val state = lp.state ?: return false
        if (point.size != structuralCount || state.conflict != null || stop()) return false
        if (usesStrictMargin && activeStrictCount > 0) {
            val margin = point[marginColumnIndex]
            if (!margin.isFinite() || margin <= FLOAT_HINT_MIN_STRICT_MARGIN) return false
        }
        if (point === checkedFloatPoint && floatPointChecks.stillRejectedIn(state)) return false
        stop.charge(point.size.toLong())
        if (point !== checkedFloatPoint) {
            for (v in point) if (!v.isFinite()) return false
            checkedFloatPoint = point
            floatPointChecks.accept(null)
        }
        val previousState = floatPointChecks.state
        if (state.model === previousState?.model) {
            if (stop()) return false
            floatPointChecks.accept(state)
            return true
        }
        val previous = previousState?.model
        val baseStructural = state.model.n
        fun holds(column: Int, value: Double, absSum: Double): Boolean {
            stop.charge(1L)
            if (stop.pollStop() || !value.isFinite()) return false
            val metadata = state.model.column(column)
            if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
            val bounds = metadata.bounds
            bounds.lower?.let { side ->
                val lo = side.number.value.toDouble()
                if (!lo.isFinite()) return false
                val scale = 1.0 + absSum + abs(lo)
                val ok = if (side.strict) {
                    value > lo + FLOAT_HINT_MIN_STRICT_MARGIN * scale
                } else {
                    value >= lo - FLOAT_HINT_INTEGER_TOLERANCE * scale
                }
                if (!ok) return false
            }
            bounds.upper?.let { side ->
                val hi = side.number.value.toDouble()
                if (!hi.isFinite()) return false
                val scale = 1.0 + absSum + abs(hi)
                val ok = if (side.strict) {
                    value < hi - FLOAT_HINT_MIN_STRICT_MARGIN * scale
                } else {
                    value <= hi + FLOAT_HINT_INTEGER_TOLERANCE * scale
                }
                if (!ok) return false
            }
            return true
        }
        var failedColumn = -1
        fun acceptsColumn(column: Int): Boolean {
            val ok = if (column < baseStructural) {
                holds(column, point[column], abs(point[column]))
            } else {
                stop.charge(1L)
                if (stop.pollStop()) return false
                val metadata = state.model.column(column)
                if (metadata.bounds.lower == null && metadata.bounds.upper == null) return true
                if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
                val rowIndex = column - baseStructural
                val term = slackTermsByRowIndex.getOrNull(rowIndex) ?: return false
                var sum = 0.0
                var absSum = 0.0
                for (i in 0 until term.size) {
                    val prod = term.coefficientAt(i).toDouble() * point[term.columnAt(i)]
                    if (!prod.isFinite()) return false
                    sum += prod
                    absSum += abs(prod)
                }
                if (!sum.isFinite() || !absSum.isFinite()) return false
                holds(column, sum, absSum)
            }
            if (!ok) failedColumn = column
            return ok
        }
        val satisfied = holdsAtColumns(state, previousState, floatPointChecks.failedColumn, ::acceptsColumn)
        if (stop()) return false
        if (satisfied) floatPointChecks.accept(state) else floatPointChecks.reject(state, failedColumn)
        return satisfied
    }

    fun checkedPointSatisfies(
        comparison: ExactComparison,
        direction: LinearOp?,
        stop: ExecutionControl,
    ): Boolean {
        val point = checkedPoint ?: return false
        val ordered = comparison.ordered
        val arithmetic = MixedPointArithmetic(stop)
        if (!arithmetic.admitted(comparison.bound)) return false
        val value = sourcePoint[ordered] ?: ordered.valueAt(point, arithmetic)?.also { sourcePoint[ordered] = it }
            ?: return false
        val order = value.compareTo(comparison.bound)
        val side = direction.takeIf { comparison.op == LinearOp.NE }
        return if (side == LinearOp.LE || side == LinearOp.GE) side.holds(order, strict = true)
        else comparison.op.holds(order, comparison.strict)
    }

    fun affineInputSides(comparison: ExactComparison, stop: ExecutionControl): List<PartialLinearSide?>? {
        stop.charge(comparison.ordered.size.toLong() + 1L)
        if (stop.pollStop()) return null
        if (hasPendingColumns && !flushPendingColumns(stop)) return null
        val state = lp.state ?: return null
        val slot = preparedAffineSlot(comparison.ordered)
        val column = slot?.let { affineColumn(it, state) }
        if (column == null) return EMPTY_AFFINE_INPUTS
        val lower = state.activeSide(column, false)
        val upper = state.activeSide(column, true)
        val retained = slot.inputSides
        if (retained != null && lower === slot.inputLower && upper === slot.inputUpper) return retained
        val sides = listOf(lower, upper).mapIndexed { index, active ->
            if (active == null) return@mapIndexed null
            val premise = lp.activeBoundPremise(column, index == 1) ?: return null
            if (premise === SearchAtomPremise.Unavailable) return null
            PartialLinearSide(active.side.number.value, active.side.strict)
        }
        slot.inputLower = lower
        slot.inputUpper = upper
        slot.inputSides = sides
        return sides
    }

    fun affineImplication(comparison: ExactComparison, stop: ExecutionControl): PartialLinearImplication? {
        if (stop.stoppedAfter(comparison.ordered.size.toLong() + 1L)) return null
        if (hasPendingColumns && !flushPendingColumns(stop)) return null
        val state = lp.state ?: return null
        val slot = preparedAffineSlot(comparison.ordered) ?: return null
        val term = slot.term
        if (term.ordered.size < 2) return null
        if (stop.stoppedAfter(term.ordered.size.toLong() + 1L)) return null
        val column = affineColumn(slot, state) ?: return null
        val arithmetic = PartialImplicationArithmetic(stop)
        if (!arithmetic.admit(comparison.bound)) return null
        return partialLinearActivityImplication(comparison, { upper ->
            val columnUpper = if (term.scale.signum() > 0) upper else !upper
            val active = state.activeSide(column, columnUpper) ?: return@partialLinearActivityImplication null
            val value = arithmetic.affineValue(active.side.number.value, term.scale, term.offset)
                ?: return@partialLinearActivityImplication null
            val premise = lp.activeBoundPremise(column, columnUpper)
                ?: return@partialLinearActivityImplication null
            if (premise === SearchAtomPremise.Unavailable) return@partialLinearActivityImplication null
            ExplainedLinearBound(value, active.side.strict, term.premise(premise))
        }, stop)
    }

    fun disequalitySide(comparison: ExactComparison): DerivedDisequalitySide? {
        if (hasPendingColumns && !flushPendingColumns()) return null
        val state = lp.state ?: return null
        val ordered = comparison.ordered
        val fixed = rootFixedColumns(ordered.columns)
        val slot = if (fixed.isEmpty()) {
            normalized[ordered] ?: run {
                val term = intern(ordered, declaredFixed)
                val resolvedRow = if (term.ordered.size == 1) -1 else slackRowIndexByTerm[term.ordered] ?: return null
                SmtTermSlot(term).also {
                    it.slackRowIndex = resolvedRow
                    normalized[ordered] = it
                }
            }
        } else {
            SmtTermSlot(intern(ordered, declaredFixed + fixed))
        }
        val term = slot.term
        if (term.ordered.isEmpty()) {
            val direction = if (term.offset > comparison.bound) LinearOp.GE else LinearOp.LE
            return DerivedDisequalitySide(direction, term.premise(SearchAtomPremise.All(emptyList())))
        }
        val column = resolveExistingColumn(slot, state) ?: return null
        val threshold = term.bound(comparison.bound)
        for (sourceUpper in listOf(true, false)) {
            val upper = if (term.scale.signum() < 0) !sourceUpper else sourceUpper
            val active = state.activeSide(column, upper) ?: continue
            val bound = active.side.number.value
            if (if (upper) bound > threshold else bound < threshold) continue
            val premise = lp.activeBoundPremise(column, upper) ?: return null
            return DerivedDisequalitySide(if (sourceUpper) LinearOp.LE else LinearOp.GE, term.premise(premise))
        }
        return null
    }

    // The premise of a live bound at least as strong as row, or null when the asserted state does not hold one.
    fun entailingPremise(row: ExactRationalInequality): SearchAtomPremise? {
        if (hasPendingColumns && !flushPendingColumns()) return null
        val state = lp.state ?: return null
        val ordered = ExactOrderedTerms(row.columns, row.coefficients)
        fun premise(term: NormalizedSmtTerm, column: Int?): SearchAtomPremise? {
            val threshold = term.bound(row.rhs)
            if (term.ordered.isEmpty()) {
                val holds = if (row.strict) threshold > BigFraction.ZERO else threshold >= BigFraction.ZERO
                return if (holds) term.premise(SearchAtomPremise.All(emptyList())) else null
            }
            val target = column ?: return null
            val upper = term.scale.signum() > 0
            val side = state.activeSide(target, upper)?.side ?: return null
            val value = side.number.value
            val holds = if (value == threshold) side.strict || !row.strict else (value < threshold) == upper
            return if (holds) lp.activeBoundPremise(target, upper)?.let(term::premise) else null
        }
        fun column(term: NormalizedSmtTerm): Int? =
            term.ordered.takeIf { it.size == 1 }?.columnAt(0)
                ?: slackRowIndexByTerm[term.ordered]?.let { state.model.n + it }
        val declared = normalized[ordered]?.term ?: intern(ordered, declaredFixed)
        premise(declared, column(declared))?.let { return it }
        // Root assertions substitute the columns fixed at the time, which can leave them on a shorter definition.
        val fixed = fixedColumns(ordered.columns, state)
        if (fixed.isEmpty()) return null
        val substituted = normalizeSmtTerm(ordered, declaredFixed + fixed)
        return premise(substituted, column(substituted))
    }

    // Emit a disequality splitting lemma: premise => (lhs < rhs) \/ (lhs > rhs).
    fun splitDisequalityLemma(disequality: ActiveDisequality, context: SearchContext): ComponentCheck {
        val rel = disequality.relation
        val integral = rel.allInteger && rel.rhs.isInteger
        val lowerAtom = disequalitySplitAtom(rel.ordered, rel.rhs, hasReals = !integral, context)
            ?: return ComponentCheck.Indeterminate
        val sourceTerms = orderedToSourceTerms(rel.ordered) ?: return ComponentCheck.Indeterminate
        val upperAtom = (if (integral) SourceBoundAtom.integerSplit(context, sourceTerms, rel.rhs)
        else SourceBoundAtom.rationalSplit(context, sourceTerms, rel.rhs, strict = false))
            ?: return ComponentCheck.Indeterminate
        val ltLit = lowerAtom.positive.literal
        val gtLit = upperAtom.negative.literal
        val premiseClause = context.explainAtoms(disequality.premise)
            ?: return ComponentCheck.Indeterminate
        return context.addLemma(SearchExplanation(premiseClause.literals + intArrayOf(ltLit, gtLit))).toCheck()
    }

    // Register the canonical binary split atom for a source disequality ordered != bound.
    fun disequalitySplitAtom(
        ordered: ExactOrderedTerms,
        bound: BigFraction,
        hasReals: Boolean,
        context: SearchContext,
    ): SearchTheoryAtom? {
        val terms = orderedToSourceTerms(ordered) ?: return null
        return if (hasReals) {
            SourceBoundAtom.rationalSplit(context, terms, bound, strict = true)
        } else {
            SourceBoundAtom.integerSplit(context, terms, bound - BigFraction.ONE)
        }
    }

    fun mostFractionalInteger(point: List<BigFraction>): Int {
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

    fun registeredReducedSplit(
        system: ExactMixedEchelonHermite,
        integer: Int,
        value: BigFraction,
        context: SearchContext,
    ): List<SearchDecision>? {
        val coefficients = system.transformedIntegerCoefficients(integer)
        val terms = ArrayList<SourceBoundTerm>(coefficients.index.size)
        for (entry in 0 until coefficients.index.size) {
            terms.add(
                SourceBoundTerm(
                    SearchIntValue(coefficients.index[entry]),
                    coefficients.value[entry].asFraction(),
                ),
            )
        }
        return SourceBoundAtom.integerSplit(context, terms, value)?.alternatives()
    }

    fun sourceIntegerSplit(
        point: List<BigFraction>,
        context: SearchContext,
        finiteIntVars: IntArray = IntArray(0),
        onStage: ((String) -> Unit)? = null,
    ): List<SearchDecision>? {
        val requiredSize = if (marginPosition == MarginPosition.Leading) structuralCount else realVarCount + intVarCount
        if (point.size < requiredSize) return null
        for (integer in 0 until intColumns.size) {
            val value = point[intColumns[integer]]
            if (value.isInteger) continue
            if (finiteIntVars.isNotEmpty() && integer in finiteIntVars) {
                val threshold = value.floorLongOrNull()?.takeIf { it < Long.MAX_VALUE } ?: return null
                val lower = context.intLowerBound(integer) ?: return null
                val upper = context.intUpperBound(integer) ?: return null
                if (threshold < lower || threshold >= upper) return null
                onStage?.invoke("INTEGER_SPLIT_FINITE")
                return listOf(
                    SearchDecision.IntAtMost(integer, threshold),
                    SearchDecision.IntAtLeast(integer, threshold + 1),
                )
            }
            return splitInteger(integer, value, context)?.also { onStage?.invoke("INTEGER_SPLIT_SOURCE") }
        }
        return null
    }

    fun splitInteger(variable: Int, value: BigFraction, context: SearchContext): List<SearchDecision>? =
        SourceBoundAtom.integerSplit(context, integerTerm(variable), value)?.alternatives()

    fun prepareCompleteGmi(
        context: SearchContext,
        point: List<BigFraction>,
        stop: ExecutionControl,
        onStage: (String, Long) -> Unit = { _, _ -> },
    ): SmtGmiFeasibility? {
        val basis = retainedGmiBasis ?: return null
        if (gmiTrialGate == null || gmiAttempted || intColumns.isEmpty()) return null
        gmiAttempted = true
        stop.charge(intColumns.size.toLong())
        var hasFractional = false
        for (i in 0 until intColumns.size) {
            val col = intColumns[i]
            if (col < point.size && !point[col].isInteger) {
                hasFractional = true
                break
            }
        }
        if (!hasFractional) return null
        val result = prepareSmtGmi(lp, basis, point, context, solveContext(), stop.shorten(0.25), onStage)
        if (result == null) onStage("GMI_FALLBACK", 1L)
        return result
    }

    fun runGmiTrial(
        trial: SmtGmiFeasibility.Trial,
        context: SearchContext,
        stop: ExecutionControl,
        onStage: (String, Long) -> Unit = { _, _ -> },
    ): SmtGmiFeasibility.Decision? {
        val gate = gmiTrialGate ?: return null
        if (stop() || !context.executionControls.canCommitDecision()) return null
        if (!gate.shouldRun(0)) {
            onStage("GMI_TRIAL_BACKOFF", 1L)
            return null
        }
        val decision = trial.solve()
        gate.record(0, productive = decision != null)
        return decision
    }

    fun recordGmiTrialProductive(productive: Boolean) {
        gmiTrialGate?.record(0, productive = productive)
    }

    fun shouldRunGmiTrial(): Boolean = gmiTrialGate?.shouldRun(0) == true

    // One-shot tableau GMI separation and gated trial for incremental callers.
    fun tryTableauGmi(
        context: SearchContext,
        point: List<BigFraction>,
        stop: ExecutionControl,
        onStage: (String, Long) -> Unit = { _, _ -> },
    ): SmtGmiFeasibility.Decision? = when (val prepared = prepareCompleteGmi(context, point, stop, onStage)) {
        is SmtGmiFeasibility.Decision -> prepared
        is SmtGmiFeasibility.Trial -> runGmiTrial(prepared, context, stop, onStage)
        null -> null
    }

    fun completeReals(
        columns: Int,
        rows: List<ExactRationalInequality>,
        stop: ExecutionControl,
        onStage: (String) -> Unit = {},
    ): List<BigFraction>? = completeMixedRealComponents(columns, rows, completionBudget, stop, onStage)

    // Recover an exact mixed witness, relaxation point, explained conflict, or integer split from
    // the retained optimal float LP primal when exact LP reconstruction declined.
    fun recoverFromFloatCandidate(
        rows: List<ExactRationalInequality>,
        context: SearchContext,
        stop: ExecutionControl,
        onStage: (String) -> Unit = {},
        fallbackPremises: (() -> SearchAtomPremise?)? = null,
    ): MixedRecoveryOutcome {
        val retained = floatCandidate ?: return MixedRecoveryOutcome.Unavailable
        floatCandidate = null
        val compactPrimal = structuralFloatToCompact(retained)
        var refuted: RefutedIntegerGuess? = null
        val completed = completeMixedPoint(
            realVarCount,
            intVarCount,
            compactPrimal,
            rows,
            stop,
            onStage = onStage,
            realCompletion = { cols, residual, token -> completeReals(cols, residual, token, onStage) },
            onRefuted = { refuted = it },
        )
        if (completed != null) {
            return MixedRecoveryOutcome.FoundPoint(compactToStructural(completed))
        }
        refuted?.let { guess ->
            refutedLeaf(guess, rows, context, stop, fallbackPremises)?.let { conflict ->
                return MixedRecoveryOutcome.Conflict(conflict.explanation, "INTEGER_GUESS_CONFLICT")
            }
        }
        if (!stop()) {
            var contradiction: RefutedIntegerGuess? = null
            val relaxed = recoverRelaxationPoint(
                realVarCount + intVarCount,
                compactPrimal,
                rows,
                stop,
                onStage,
            ) { contradiction = it }
            contradiction?.let { guess ->
                refutedLeaf(guess, rows, context, stop, fallbackPremises)?.let { conflict ->
                    return MixedRecoveryOutcome.Conflict(conflict.explanation, "RELAXATION_CONFLICT")
                }
            }
            if (relaxed != null) {
                return MixedRecoveryOutcome.FoundPoint(compactToStructural(relaxed))
            }
        }
        val activeRefuted = refuted
        if (activeRefuted != null && !stop()) {
            excludeGuess(activeRefuted, context, onStage)?.let { split ->
                return MixedRecoveryOutcome.Split(split)
            }
        }
        return MixedRecoveryOutcome.Unavailable
    }

    // The guessed integers are not premises. The leaf is refuted only when its live integer bounds alone keep the
    // consequence false; when a cited source row lacks a matching slack premise, fall back to the active leaf premises.
    private fun refutedLeaf(
        refuted: RefutedIntegerGuess,
        rows: List<ExactRationalInequality>,
        context: SearchContext,
        stop: ExecutionControl,
        fallbackPremises: (() -> SearchAtomPremise?)? = null,
    ): ComponentCheck.Infeasible? {
        val state = lp.state ?: return null
        val arithmetic = MixedPointArithmetic(stop)
        val row = refuted.consequence
        val premises = ArrayList<SearchAtomPremise>(row.columns.size + refuted.sourceRows.size)
        var slack = row.rhs
        var boundPremiseMissing = false
        for (index in row.columns.indices) {
            val coefficient = row.coefficients[index]
            val upper = coefficient < BigFraction.ZERO
            val lpColumn = compactToStructuralColumn(row.columns[index])
            val value = state.activeSide(lpColumn, upper)?.side?.number?.value ?: return null
            slack = arithmetic.subtractProduct(slack, coefficient, value) ?: return null
            val premise = lp.activeBoundPremise(lpColumn, upper)
            if (premise == null || premise === SearchAtomPremise.Unavailable) {
                boundPremiseMissing = true
            } else {
                premises += premise
            }
        }
        if (if (row.strict) slack > BigFraction.ZERO else slack >= BigFraction.ZERO) return null
        var rowPremiseMissing = false
        for (source in refuted.sourceRows) {
            val premise = entailingPremise(compactRowToStructural(rows[source]))
            if (premise == null || premise === SearchAtomPremise.Unavailable) {
                rowPremiseMissing = true
            } else {
                premises += premise
            }
        }
        if (stop()) return null
        val direct = if (!boundPremiseMissing && !rowPremiseMissing) {
            context.explainAtoms(SearchAtomPremise.All(premises))
        } else {
            null
        }
        val explanation = direct ?: fallbackPremises?.invoke()?.let(context::explainAtoms)
        return ComponentCheck.Infeasible(explanation)
    }

    // Splitting beside a guessed coordinate is exhaustive for any value. Each split seats one bound of the consequence
    // at the guess, so a guess repeated down the branch reaches refutedLeaf after its cited coordinates run out.
    private fun excludeGuess(
        refuted: RefutedIntegerGuess,
        context: SearchContext,
        onStage: (String) -> Unit,
    ): List<SearchDecision>? {
        val state = lp.state ?: return null
        if (!context.executionControls.canCommitDecision()) return null
        val row = refuted.consequence
        for (index in row.columns.indices) {
            val compactColumn = row.columns[index]
            val intVar = compactColumn - realVarCount
            val lpColumn = intColumns[intVar]
            val value = refuted.guess[intVar]
            val lower = state.activeSide(lpColumn, false)?.side?.number?.value
            val upper = state.activeSide(lpColumn, true)?.side?.number?.value
            val decreasing = row.coefficients[index] > BigFraction.ZERO
            val threshold = if (decreasing) value - BigFraction.ONE else value
            if ((lower != null && threshold < lower) || (upper != null && threshold >= upper)) continue
            val split = splitInteger(intVar, threshold, context) ?: return null
            onStage("INTEGER_GUESS_SPLIT")
            return if (decreasing) split else split.reversed()
        }
        return null
    }

    // The declared bounds and active relations over reals first and then integers.
    fun collectActiveCompactInequalities(): List<ExactRationalInequality> {
        val compactColumns = compactColumns()
        val rows = ArrayList<ExactRationalInequality>()
        appendDeclaredBounds(compactColumns, rows)
        fun appendRelation(relation: NormalizedLinearRelation) {
            if (relation.op == LinearOp.NE || relation.ordered.isEmpty()) return
            relation.compacted(compactColumns).rowsInto(rows)
        }
        for (row in unconditionalRows) appendRelation(row.relation)
        for (entry in assertedStack) appendRelation(entry.relation)
        return rows
    }

    // The candidate point with the bounds and relations that hold in every model, over reals first and then integers.
    // Integer branches and other theory decisions stay out, since a model does not depend on them.
    fun modelCell(): LiraModelCell? {
        val structural = candidatePoint ?: return null
        if (structural.size < declaredBounds.size) return null
        val compactColumns = compactColumns()
        val point = MutableList(realVarCount + intVarCount) { BigFraction.ZERO }
        for (column in 0 until declaredBounds.size) {
            if (compactColumns[column] >= 0) point[compactColumns[column]] = structural[column]
        }
        val rows = ArrayList<ExactRationalInequality>()
        appendDeclaredBounds(compactColumns, rows)
        val cell = LiraModelCell(realVarCount, point, rows)
        for (row in unconditionalRows) cell.add(row.relation.compacted(compactColumns))
        return cell
    }

    // The cell of the candidate within the current leaf, where every relation the search asserts holds and every
    // integer keeps its value.
    fun leafCell(): LiraModelCell? {
        val cell = modelCell() ?: return null
        settle(cell, assertedStack.map { it.relation })
        for (integer in 0 until intVarCount) cell.fix(cell.column(integer, isReal = false))
        return cell
    }

    // A point of [cell] over the structural columns.
    fun pointWithin(cell: LiraModelCell, stop: ExecutionControl): List<BigFraction>? =
        completeReals(cell.columns, cell.constraints, stop)?.let(::compactToStructural)

    // Adds relations a model has settled to a cell of its point.
    fun settle(cell: LiraModelCell, relations: List<NormalizedLinearRelation>) {
        val compactColumns = compactColumns()
        for (relation in relations) cell.add(relation.compacted(compactColumns))
    }

    private fun compactColumns(): IntArray {
        val compactColumns = IntArray(declaredBounds.size) { -1 }
        for (r in 0 until realVarCount) compactColumns[realColumns[r]] = r
        for (i in 0 until intVarCount) compactColumns[intColumns[i]] = realVarCount + i
        return compactColumns
    }

    private fun appendDeclaredBounds(compactColumns: IntArray, rows: MutableList<ExactRationalInequality>) {
        for (col in 0 until declaredBounds.size) {
            val compact = compactColumns[col]
            if (compact < 0) continue
            val bounds = declaredBounds[col]
            bounds.lower?.let { rows.add(exactColumnLower(compact, it)) }
            bounds.upper?.let { rows.add(exactColumnUpper(compact, it)) }
        }
    }

    // Only a relation reduced to integral terms may tighten a disequality by one.
    private fun NormalizedLinearRelation.compacted(compactColumns: IntArray): ExactComparison =
        ExactComparison(ordered.remap(compactColumns), rhs, op, strict, hasReals = !(allInteger && integerReduced))

    // Grouping reals before integers can change the order of mixed rows. A monotone remap
    // keeps every coefficient in its original position.
    private fun ExactOrderedTerms.remap(compactColumns: IntArray): ExactOrderedTerms {
        val mapped = IntArray(size)
        for (i in columns.indices) {
            val column = compactColumns[columns[i]]
            if ((i > 0 && column <= mapped[i - 1]) || coefficients[i].isZero) {
                val terms = HashMap<Int, BigFraction>()
                forEach { source, coefficient -> terms[compactColumns[source]] = coefficient }
                return ExactOrderedTerms(terms)
            }
            mapped[i] = column
        }
        return ExactOrderedTerms(mapped, coefficients)
    }

    private fun compactToStructuralColumn(compact: Int): Int =
        if (compact < realVarCount) realColumns[compact] else intColumns[compact - realVarCount]

    private fun compactRowToStructural(row: ExactRationalInequality): ExactRationalInequality {
        if (marginPosition != MarginPosition.Leading) return row
        val terms = row.columns.indices.associate { compactToStructuralColumn(row.columns[it]) to row.coefficients[it] }
        return exactRow(terms, row.rhs, row.strict)
    }

    private fun structuralFloatToCompact(primal: DoubleArray): DoubleArray {
        if (marginPosition != MarginPosition.Leading) {
            val total = realVarCount + intVarCount
            return if (primal.size == total) primal else primal.copyOf(total)
        }
        val compact = DoubleArray(realVarCount + intVarCount)
        for (r in 0 until realVarCount) compact[r] = primal[realColumns[r]]
        for (i in 0 until intVarCount) compact[realVarCount + i] = primal[intColumns[i]]
        return compact
    }

    private fun compactToStructural(compact: List<BigFraction>): List<BigFraction> {
        if (marginPosition == MarginPosition.None) return compact
        val structural = MutableList(declaredBounds.size) { BigFraction.ZERO }
        if (usesStrictMargin) structural[marginColumnIndex] = BigFraction.ONE
        for (r in 0 until realVarCount) structural[realColumns[r]] = compact[r]
        for (i in 0 until intVarCount) structural[intColumns[i]] = compact[realVarCount + i]
        return structural
    }

    // Run double-bounded lattice reduction over all active inequalities in this core. Without [splits], a reduction
    // that neither refutes them nor finds a point registers no split.
    fun tryLatticeReduction(context: SearchContext, splits: Boolean, stop: ExecutionControl): LatticeReductionOutcome {
        if (intVarCount == 0) return LatticeReductionOutcome.Unavailable
        val rows = collectActiveCompactInequalities()
        if (rows.isEmpty()) return LatticeReductionOutcome.Unavailable
        return when (val reduction = reduceToBounded(rows, realVarCount, intVarCount, latticeFunding, stop)) {
            ExactLiraReduction.Infeasible -> LatticeReductionOutcome.Infeasible(explainAllActivePremises(context))
            ExactLiraReduction.Interrupted -> LatticeReductionOutcome.Unavailable
            is ExactLiraReduction.Bounded -> try {
                val solved = reduction.solver.solve(SearchNode(), stop)
                val outcome = if (solved is ExactReducedSearchResult.Split && !splits) {
                    LatticeReductionOutcome.Unavailable
                } else {
                    latticeOutcome(solved, reduction.system, context) { explainAllActivePremises(context) }
                }
                if (outcome is LatticeReductionOutcome.FoundPoint) {
                    val structural = compactToStructural(outcome.point)
                    if (verifyPointAgainstAllActive(structural)) LatticeReductionOutcome.FoundPoint(structural)
                    else LatticeReductionOutcome.Unavailable
                } else {
                    outcome
                }
            } finally {
                reduction.close()
            }
        }
    }

    private fun latticeOutcome(
        solved: ExactReducedSearchResult,
        system: ExactMixedEchelonHermite,
        context: SearchContext,
        explainInfeasible: () -> SearchExplanation?,
    ): LatticeReductionOutcome = when (solved) {
        ExactReducedSearchResult.Infeasible -> LatticeReductionOutcome.Infeasible(explainInfeasible())
        ExactReducedSearchResult.Interrupted -> LatticeReductionOutcome.Unavailable
        is ExactReducedSearchResult.Found -> LatticeReductionOutcome.FoundPoint(solved.sourceValues)
        is ExactReducedSearchResult.Split ->
            registeredReducedSplit(system, solved.integer, solved.floor.asFraction(), context)
                ?.let { LatticeReductionOutcome.Split(it) } ?: LatticeReductionOutcome.Unavailable
    }

    // Advance a cached bounded reduction artefact against node and optional candidate,
    // producing a split, feasible point, or explained conflict.
    fun solveReducedLattice(
        reduced: ExactLiraReduction.Bounded,
        node: SearchNode,
        candidate: List<BigFraction>?,
        context: SearchContext,
        stop: ExecutionControl,
        explainInfeasible: () -> SearchExplanation?,
        beforeSplit: () -> Boolean = { false },
    ): LatticeReductionOutcome {
        if (candidate != null) {
            for (integer in 0 until reduced.system.integerColumns) {
                if (!reduced.system.boundedColumn(reduced.system.realColumns + integer)) continue
                val coefficients = reduced.system.transformedIntegerCoefficients(integer)
                var value = BigFraction.ZERO
                for (entry in coefficients.index.indices) {
                    value += coefficients.value[entry].asFraction() *
                        candidate[intColumns[coefficients.index[entry]]]
                }
                if (!value.isInteger) {
                    if (beforeSplit()) return LatticeReductionOutcome.Unavailable
                    val split = registeredReducedSplit(reduced.system, integer, value, context)
                        ?: return LatticeReductionOutcome.Unavailable
                    return LatticeReductionOutcome.Split(split)
                }
            }
        }
        val extension = (0 until reduced.system.realColumns + reduced.system.integerColumns)
            .any { !reduced.system.boundedColumn(it) }
        if (!extension) return LatticeReductionOutcome.Unavailable
        val bounded = reduced.solver.solve(node, stop)
        if (bounded is ExactReducedSearchResult.Split && beforeSplit()) return LatticeReductionOutcome.Unavailable
        return latticeOutcome(bounded, reduced.system, context, explainInfeasible)
    }

    fun satisfiesActiveStrict(point: List<BigFraction>): Boolean {
        for (row in unconditionalRows) {
            if (row.relation.strict && !relationSatisfied(row.relation, point)) return false
        }
        for (entry in assertedStack) {
            if (entry.relation.strict && !relationSatisfied(entry.relation, point)) return false
        }
        return true
    }

    fun verifyPointAgainstAllActive(point: List<BigFraction>): Boolean =
        verifyPointOrViolatedDisequality(point) is PointVerificationResult.Valid

    fun verifyPointOrViolatedDisequality(point: List<BigFraction>): PointVerificationResult {
        if (point.size < declaredBounds.size) return PointVerificationResult.Invalid
        for (col in 0 until declaredBounds.size) {
            if (col == marginColumnIndex) continue
            val value = point[col]
            val bounds = declaredBounds[col]
            if (bounds.integral && !value.isInteger) return PointVerificationResult.Invalid
            if (bounds.lower != null && value < bounds.lower) return PointVerificationResult.Invalid
            if (bounds.upper != null && value > bounds.upper) return PointVerificationResult.Invalid
        }
        var violatedDisequality: ActiveDisequality? = null
        for (row in unconditionalRows) {
            val rel = row.relation
            if (!relationSatisfied(rel, point)) {
                if (rel.op == LinearOp.NE) {
                    if (violatedDisequality == null) {
                        violatedDisequality = ActiveDisequality(rel, SearchAtomPremise.All(emptyList()), level = 0)
                    }
                } else {
                    return PointVerificationResult.Invalid
                }
            }
        }
        for (entry in assertedStack) {
            val rel = entry.relation
            if (!relationSatisfied(rel, point)) {
                if (rel.op == LinearOp.NE) {
                    if (violatedDisequality == null) {
                        violatedDisequality = ActiveDisequality(rel, entry.premise, entry.level)
                    }
                } else {
                    return PointVerificationResult.Invalid
                }
            }
        }
        return violatedDisequality?.let(PointVerificationResult::ViolatedDisequality) ?: PointVerificationResult.Valid
    }

    fun relationSatisfied(relation: NormalizedLinearRelation, point: List<BigFraction>): Boolean =
        relation.op.holds(evaluateOrdered(relation.ordered, point).compareTo(relation.rhs), relation.strict)

    fun evaluateOrdered(ordered: ExactOrderedTerms, point: List<BigFraction>): BigFraction {
        var sum = BigFraction.ZERO
        for (i in 0 until ordered.size) {
            sum += ordered.coefficientAt(i) * point[ordered.columnAt(i)]
        }
        return sum
    }

    private fun assertTerms(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
    ): Boolean {
        if (hasPendingColumns && !flushPendingColumns()) return false
        val bounds = prepareBounds(ordered, upper, threshold, strict, premise)
        if (bounds == null || !defineRows()) {
            forgetUndefinedRows()
            return false
        }
        if (lp.assertBounds(bounds) is LpBoundBatchResult.Declined) return false
        if (strict && usesStrictMargin) activeStrictLevels.add(lp.state?.depth ?: 0)
        return true
    }

    private fun prepareBound(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
    ): LpPremisedBound? {
        val fixed = rootFixedColumns(ordered.columns)
        val slot = if (fixed.isEmpty()) {
            normalized.getOrPut(ordered) { SmtTermSlot(intern(ordered, declaredFixed)) }
        } else {
            SmtTermSlot(intern(ordered, declaredFixed + fixed))
        }
        val term = slot.term
        val column = resolveOrDefineColumn(slot) ?: return null
        return LpPremisedBound(
            column,
            if (term.scale.signum() < 0) !upper else upper,
            ExactLpSide(ExactLpNumber.of(term.bound(threshold)), strict),
            term.premise(premise),
        )
    }

    private fun prepareBounds(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
    ): List<LpPremisedBound>? {
        val original = prepareBound(ordered, upper, threshold, strict, premise) ?: return null
        if (!usesStrictMargin || !strict) return listOf(original)
        val interior = withMarginTerm(ordered, if (upper) BigFraction.ONE else BigFraction.MINUS_ONE)
        val interiorBound = prepareBound(interior, upper, threshold, strict = false, premise) ?: return null
        return listOf(original, interiorBound)
    }

    private fun resolveExistingColumn(slot: SmtTermSlot, state: LpExactState): Int? {
        val ordered = slot.term.ordered
        if (ordered.size == 1) return ordered.columnAt(0)
        val cachedRow = slot.slackRowIndex
        if (cachedRow >= 0) return state.model.n + cachedRow
        val row = slackRowIndexByTerm[ordered] ?: return null
        slot.slackRowIndex = row
        return state.model.n + row
    }

    // The column of a term, which [defineRows] still has to add when the term is new.
    private fun resolveOrDefineColumn(slot: SmtTermSlot): Int? {
        val ordered = slot.term.ordered
        if (ordered.size == 1) return ordered.columnAt(0)
        val state = lp.state ?: return null
        val cachedRow = slot.slackRowIndex
        if (cachedRow >= 0) return state.model.n + cachedRow
        val existing = slackRowIndexByTerm[ordered]
        if (existing != null) {
            if (existing < state.model.m) slot.slackRowIndex = existing
            return state.model.n + existing
        }
        val rowIndex = state.model.m + undefinedRows.size
        val rowTerms = ExactLpRowTerms.Builder()
        ordered.forEach { column, coefficient ->
            rowTerms.add(column, ExactLpNumber.of(coefficient.negated()))
        }
        undefinedRows += LpScopedRow(
            state.rows.lastId + 1L + undefinedRows.size,
            rowTerms.build(),
            ExactLpNumber.of(0L),
            ExactLpColumn(ExactLpBounds(), integral = false),
        )
        slackRowIndexByTerm[ordered] = rowIndex
        slackTermsByRowIndex.add(ordered)
        return state.model.n + rowIndex
    }

    private fun defineRows(stop: ExecutionControl? = null): Boolean {
        if (undefinedRows.isEmpty()) return true
        val rows = undefinedRows.toList()
        val appended = if (stop == null) lp.append(emptyList(), rows) else lp.append(emptyList(), rows, token = stop)
        if (appended) undefinedRows.clear()
        return appended
    }

    private fun forgetUndefinedRows() {
        repeat(undefinedRows.size) {
            slackRowIndexByTerm.remove(slackTermsByRowIndex.removeAt(slackTermsByRowIndex.lastIndex))
        }
        undefinedRows.clear()
    }

    private fun preparedAffineSlot(ordered: ExactOrderedTerms): SmtTermSlot? {
        normalized[ordered]?.let { return it }
        if (slackRowIndexByTerm.isEmpty() || ordered.size < 2) return null
        val term = intern(ordered, declaredFixed)
        val row = slackRowIndexByTerm[term.ordered] ?: return null
        return SmtTermSlot(term).also {
            it.slackRowIndex = row
            normalized[ordered] = it
        }
    }

    private fun affineColumn(slot: SmtTermSlot, state: LpExactState): Int? {
        val row = slot.slackRowIndex.takeIf { it >= 0 }
            ?: slackRowIndexByTerm[slot.term.ordered]?.also { slot.slackRowIndex = it }
            ?: return null
        return state.model.n + row
    }

    private fun intern(ordered: ExactOrderedTerms, fixed: Map<Int, FixedSmtColumn>): NormalizedSmtTerm =
        intern(normalizeSmtTerm(ordered, fixed))

    private fun intern(term: NormalizedSmtTerm): NormalizedSmtTerm =
        term.copy(ordered = canonicalTerms.intern(term.ordered))

    private fun rootFixedColumns(columns: IntArray): Map<Int, FixedSmtColumn> {
        val state = lp.state ?: return emptyMap()
        return if (state.depth == 0) fixedColumns(columns, state) else emptyMap()
    }

    private fun fixedColumns(columns: IntArray, state: LpExactState): Map<Int, FixedSmtColumn> {
        val fixed = columns.filter { column ->
            column !in declaredFixed && state.isRootFixed(column)
        }
        if (fixed.isEmpty()) return emptyMap()
        // Capture both immutable witnesses before asserting a bound that can depend on them.
        return fixed.associateWith { column ->
            FixedSmtColumn(
                checkNotNull(state.activeSide(column, false)).side.number.value,
                SearchAtomPremise.All(
                    listOf(
                        lp.activeBoundPremise(column, false) ?: SearchAtomPremise.Unavailable,
                        lp.activeBoundPremise(column, true) ?: SearchAtomPremise.Unavailable,
                    ),
                ),
            )
        }
    }

    private class PendingPointProof(val point: List<BigFraction>, val state: LpExactState)

    // The state one candidate point was last accepted in, and the depth and column that last rejected it.
    private class PointChecks {
        var state: LpExactState? = null
            private set
        var failedColumn: Int = -1
            private set
        private var failedDepth: Int = -1

        // Bounds only tighten at equal or deeper scopes, so a rejected point cannot become feasible again until
        // retraction pops below the depth that rejected it.
        fun stillRejectedIn(state: LpExactState): Boolean = failedDepth >= 0 && state.depth >= failedDepth

        fun accept(state: LpExactState?) {
            this.state = state
            failedDepth = -1
            failedColumn = -1
        }

        fun reject(state: LpExactState, column: Int) {
            failedDepth = state.depth
            if (column >= 0) failedColumn = column
        }

        fun changeLevel(updated: LpExactState) {
            val previous = state
            if (previous != null && (updated.model === previous.model || updated.depth < previous.depth)) {
                state = updated
            }
            retract(updated.depth)
        }

        fun retract(decisionLevel: Int) {
            if (failedDepth > decisionLevel) failedDepth = -1
        }
    }

    private class UnconditionalRow(val relation: NormalizedLinearRelation, var assertedDepth: Int)

    private data class AssertedRelation(
        val relation: NormalizedLinearRelation,
        val premise: SearchAtomPremise,
        val level: Int,
    )

    private class SmtTermSlot(val term: NormalizedSmtTerm) {
        var slackRowIndex: Int = -1
        var inputLower: LpBoundAssertion? = null
        var inputUpper: LpBoundAssertion? = null
        var inputSides: List<PartialLinearSide?>? = null
    }
}

private class PremisedBoundBatch {
    val bounds = ArrayList<LpPremisedBound>()
    private var leastColumn = Int.MAX_VALUE

    fun hasBoundsBelow(columns: Int): Boolean = leastColumn < columns

    fun add(bound: LpPremisedBound) {
        bounds += bound
        leastColumn = minOf(leastColumn, bound.column)
    }

    fun clear() {
        bounds.clear()
        leastColumn = Int.MAX_VALUE
    }
}

private class CoreSourceBoundBatch(
    private val lp: LpPropagator,
    private val defineRows: () -> Boolean,
    private val committed: (Int, Boolean) -> Unit,
) {
    private val pending = PremisedBoundBatch()
    private val completedComparisons = IntArrayList()
    private val completedBoundEnds = IntArrayList()
    private val completedStrict = IntArrayList()
    private val lower = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    private val upper = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    var conflict = false
        private set

    fun hasBoundsBelow(columns: Int): Boolean = pending.hasBoundsBelow(columns)

    private fun activeSide(column: Int, upperSide: Boolean): ExactLpSide? =
        (if (upperSide) upper[column] else lower[column])
            ?: if (hasColumn(column)) lp.state?.activeSide(column, upperSide)?.side else null

    private fun hasColumn(column: Int): Boolean = lp.state.let { it != null && column < it.model.numVars }

    fun add(bound: LpPremisedBound): Boolean {
        val column = bound.column
        val previous = activeSide(column, bound.upper)
        if (previous != null && !bound.side.strongerThan(previous, bound.upper)) return true
        pending.add(bound)
        val sides = if (bound.upper) upper else lower
        sides.put(column, bound.side)
        return ExactLpBounds(activeSide(column, false), activeSide(column, true)).consistent
    }

    fun complete(index: Int, strict: Boolean) {
        completedComparisons.add(index)
        completedBoundEnds.add(pending.bounds.size)
        completedStrict.add(if (strict) 1 else 0)
    }

    fun flush(): Boolean {
        // Refused definitions leave the bounds that come before the first of them in force.
        val defined = defineRows()
        val bounds = if (defined) pending.bounds else pending.bounds.takeWhile { hasColumn(it.column) }
        val result = lp.assertBounds(bounds)
        if (result is LpBoundBatchResult.Declined) return false
        // Counts address strengthened sides, including both sides of an equality, rather than source rows.
        for (index in 0 until completedComparisons.size) {
            if (completedBoundEnds[index] > result.count) break
            committed(completedComparisons[index], completedStrict[index] != 0)
        }
        pending.clear()
        completedComparisons.clear()
        completedBoundEnds.clear()
        completedStrict.clear()
        lower.clear()
        upper.clear()
        conflict = result is LpBoundBatchResult.Conflict
        return defined && !conflict
    }
}

internal fun integerTerm(variable: Int): List<SourceBoundTerm> =
    listOf(SourceBoundTerm(SearchIntValue(variable), BigFraction.ONE))

// Whether bounds without premises leave the column one value.
internal fun LpExactState.isRootFixed(column: Int): Boolean {
    val lower = activeSide(column, false)?.side ?: return false
    val upper = activeSide(column, true)?.side ?: return false
    return !lower.strict && !upper.strict && lower.number.value == upper.number.value &&
        lower.premises == null && upper.premises == null
}

private fun IntArrayList.dropAbove(level: Int): Boolean {
    val before = size
    while (size > 0 && this[size - 1] > level) truncateTo(size - 1)
    return size < before
}

private fun ExactOrderedTerms.valueAt(point: List<BigFraction>, arithmetic: MixedPointArithmetic): BigFraction? {
    var negative = BigFraction.ZERO
    for (index in 0 until size) {
        negative = arithmetic.subtractProduct(negative, coefficientAt(index), point[columnAt(index)]) ?: return null
    }
    return negative.negated()
}

private val EMPTY_AFFINE_INPUTS: List<PartialLinearSide?> = listOf(null, null)
