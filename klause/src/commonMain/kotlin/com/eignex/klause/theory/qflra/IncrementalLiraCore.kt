package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.holds
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.ExactMixedEchelonHermite
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.ExactRowTermPool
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
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactCitedSide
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
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.times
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

// Shared exact linear-arithmetic core backing both IncrementalLiraComponent and ExactLiraSearchComponent.
// Owns structural and slack column layout, canonical term interning and fixed-column substitution,
// strict-margin / symbolic-strict bound assertion, batched LP flushing, Farkas conflict explanations,
// active disequality derivation and splitting, retained-point rechecks, trail retraction,
// tableau GMI cuts, mixed-point completion, and double-bounded lattice reduction.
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
    private val strictMarginBoundBackoff = StrictMarginBoundBackoff()
    private var retainedGmiBasis: SmtGmiBasis? = null
    private var gmiAttempted: Boolean = false
    private var floatCandidate: DoubleArray? = null

    val hasFloatCandidate: Boolean get() = floatCandidate != null
    val currentFloatCandidate: DoubleArray? get() = floatCandidate
    val gmiEnabled: Boolean get() = gmiTrialGate != null

    private val canonicalTerms = ExactRowTermPool()
    private val normalized = HashMap<ExactOrderedTerms, SmtTermSlot>()
    private val slackRowIndexByTerm = HashMap<ExactOrderedTerms, Int>()
    private val slackTermsByRowIndex = ArrayList<ExactOrderedTerms>()

    private val unconditionalRows = ArrayList<UnconditionalRow>()
    private var pendingUnconditionalCount = 0
    private val assertedStack = ArrayList<AssertedRelation>()
    private var flushedCount = 0
    private val activeDisequalityStack = ArrayList<ActiveDisequality>()
    private val activeStrictLevels = IntArrayList()
    private val intBranchLevels = IntArrayList()

    private var checkedPoint: List<BigFraction>? = null
    private var checkedState: LpExactState? = null
    private var exactPointFailedDepth: Int = -1
    private var exactPointFailedColumn: Int = -1
    private var checkedFloatPoint: DoubleArray? = null
    private var checkedFloatState: LpExactState? = null
    private var floatPointFailedDepth: Int = -1
    private var floatPointFailedColumn: Int = -1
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
    fun addRealVariable(
        lower: BigFraction? = null,
        upper: BigFraction? = null,
    ): Int {
        check(!closed) { "incremental linear core is closed" }
        check(marginPosition != MarginPosition.Trailing || !installed) {
            "cannot append columns past a trailing margin after installation"
        }
        val (varId, _) = registerColumn(lower, upper, integral = false)
        onColumnAppended()
        dirty = true
        return varId
    }

    // Append an integer variable dynamically, returning its zero-based integer variable id.
    fun addIntVariable(
        lower: BigInt? = null,
        upper: BigInt? = null,
    ): Int {
        check(!closed) { "incremental linear core is closed" }
        check(marginPosition != MarginPosition.Trailing || !installed) {
            "cannot append columns past a trailing margin after installation"
        }
        val lo = lower?.asFraction()
        val hi = upper?.asFraction()
        val (varId, _) = registerColumn(lo, hi, integral = true)
        onColumnAppended()
        dirty = true
        return varId
    }

    private fun registerColumn(lower: BigFraction?, upper: BigFraction?, integral: Boolean): Pair<Int, Int> {
        val column = declaredBounds.size
        val varId = if (integral) {
            intColumns.size.also { intColumns.add(column) }
        } else {
            realColumns.size.also { realColumns.add(column) }
        }
        columnToVarId.add(varId)
        declaredBounds.add(DeclaredColumnBounds(lower, upper, integral))
        if (lower != null && upper != null && lower == upper) {
            declaredFixed[column] = FixedSmtColumn(lower, SearchAtomPremise.All(emptyList()))
        }
        return varId to column
    }

    private fun onColumnAppended() {
        if (!installed || declined) return
        releasePoint()
        retainedGmiBasis = null
        floatCandidate = null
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
            val bounds = declaredBounds[col]
            columns.add(
                LpStructuralColumn(
                    ExactLpColumn(
                        ExactLpBounds(
                            bounds.lower?.let { ExactLpSide(ExactLpNumber.of(it)) },
                            bounds.upper?.let { ExactLpSide(ExactLpNumber.of(it)) },
                        ),
                        integral = bounds.integral,
                        tag = col,
                    ),
                ),
            )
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
        val structural = List(declaredBounds.size) { col ->
            val bounds = declaredBounds[col]
            ExactLpColumn(
                ExactLpBounds(
                    bounds.lower?.let { ExactLpSide(ExactLpNumber.of(it)) },
                    bounds.upper?.let { ExactLpSide(ExactLpNumber.of(it)) },
                ),
                integral = bounds.integral,
                tag = if (col == marginColumnIndex) -1 else col,
            )
        }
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
        val prevExact = checkedState
        if (prevExact != null && (updated.model === prevExact.model || updated.depth < prevExact.depth)) {
            checkedState = updated
        }
        val prevFloat = checkedFloatState
        if (prevFloat != null && (updated.model === prevFloat.model || updated.depth < prevFloat.depth)) {
            checkedFloatState = updated
        }
        val prevProof = pendingPointProof
        if (prevProof != null && (updated.model === prevProof.state.model || updated.depth < prevProof.state.depth)) {
            pendingPointProof = PendingPointProof(prevProof.point, updated)
        }
        if (exactPointFailedDepth > updated.depth) exactPointFailedDepth = -1
        if (floatPointFailedDepth > updated.depth) floatPointFailedDepth = -1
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
        while (activeStrictLevels.size > 0 && activeStrictLevels[activeStrictLevels.size - 1] > decisionLevel) {
            activeStrictLevels.truncateTo(activeStrictLevels.size - 1)
            changed = true
        }
        while (intBranchLevels.size > 0 && intBranchLevels[intBranchLevels.size - 1] > decisionLevel) {
            intBranchLevels.truncateTo(intBranchLevels.size - 1)
            changed = true
        }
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
        if (exactPointFailedDepth > decisionLevel) exactPointFailedDepth = -1
        if (floatPointFailedDepth > decisionLevel) floatPointFailedDepth = -1
        latticeInfeasible = false
        if (!changed) return false
        candidatePoint = null
        floatCandidate = null
        gmiAttempted = false
        dirty = true
        return true
    }

    fun retractStrictLevels(decisionLevel: Int) {
        while (activeStrictLevels.size > 0 && activeStrictLevels[activeStrictLevels.size - 1] > decisionLevel) {
            activeStrictLevels.truncateTo(activeStrictLevels.size - 1)
        }
    }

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
        checkedState = null
        exactPointFailedDepth = -1
        exactPointFailedColumn = -1
        checkedFloatPoint = null
        checkedFloatState = null
        floatPointFailedDepth = -1
        floatPointFailedColumn = -1
        pendingPointProof = null
        definitionPoint = HashMap()
        sourcePoint = HashMap()
    }

    override fun close() {
        if (closed) return
        closed = true
        retainedGmiBasis = null
        floatCandidate = null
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
    fun flushPending(context: SearchContext, gcdTightening: Boolean = true): ComponentResult {
        if (hasPendingColumns && !flushPendingColumns()) return ComponentResult.Indeterminate
        val level = context.decisionLevel
        val hasPendingUnconditional = pendingUnconditionalCount > 0
        if (!hasPendingUnconditional && flushedCount >= assertedStack.size) return ComponentResult.Consistent
        if (!atLevel(level)) return ComponentResult.Indeterminate
        val batch = ArrayList<LpPremisedBound>()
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
            if (batch.isNotEmpty()) {
                val result = lp.assertBounds(batch)
                batch.clear()
                if (result is LpBoundBatchResult.Declined) {
                    rollbackPending()
                    return false
                }
            }
            for (i in pendingUnconditionals.indices) pendingUnconditionals[i].assertedDepth = level
            pendingUnconditionalCount -= pendingUnconditionals.size
            pendingUnconditionals.clear()
            for (i in 0 until pendingStrictLevels.size) activeStrictLevels.add(pendingStrictLevels[i])
            pendingStrictLevels.clear()
            flushedCount = pendingFlushed
            committedDiseqSize = activeDisequalityStack.size
            dirty = true
            return true
        }
        if (hasPendingUnconditional) {
            for (row in unconditionalRows) {
                if (row.assertedDepth >= 0) continue
                val res = collectRelationBounds(
                    row.relation,
                    SearchAtomPremise.All(emptyList()),
                    level,
                    context,
                    gcdTightening,
                    batch,
                    pendingStrictLevels,
                    beforeDefinition = ::flushBatch,
                )
                if (res != null) {
                    rollbackPending()
                    return res
                }
                pendingUnconditionals.add(row)
            }
        }
        while (pendingFlushed < assertedStack.size) {
            val entry = assertedStack[pendingFlushed]
            val res = collectRelationBounds(
                entry.relation,
                entry.premise,
                entry.level,
                context,
                gcdTightening,
                batch,
                pendingStrictLevels,
                beforeDefinition = ::flushBatch,
            )
            if (res != null) {
                rollbackPending()
                return res
            }
            pendingFlushed++
        }
        if (!flushBatch()) return ComponentResult.Indeterminate
        return ComponentResult.Consistent
    }

    private fun collectRelationBounds(
        relation: NormalizedLinearRelation,
        premise: SearchAtomPremise,
        level: Int,
        context: SearchContext,
        gcdTightening: Boolean,
        out: ArrayList<LpPremisedBound>,
        strictLevels: IntArrayList,
        beforeDefinition: () -> Boolean,
    ): ComponentResult? {
        if (relation.ordered.isEmpty()) {
            val holds = when (relation.op) {
                LinearOp.LE -> if (relation.strict) BigFraction.ZERO < relation.rhs else BigFraction.ZERO <=
                    relation.rhs
                LinearOp.GE -> if (relation.strict) BigFraction.ZERO > relation.rhs else BigFraction.ZERO >=
                    relation.rhs
                LinearOp.EQ -> BigFraction.ZERO == relation.rhs
                LinearOp.NE -> BigFraction.ZERO != relation.rhs
            }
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
        if (lp.state?.depth == 0 && out.isNotEmpty() && effective.ordered.size > 1 && !beforeDefinition()) {
            return ComponentResult.Indeterminate
        }
        return when (effective.op) {
            LinearOp.LE -> {
                val bounds = prepareBounds(
                    effective.ordered, upper = true, effective.rhs, effective.strict, premise, beforeDefinition,
                ) ?: return ComponentResult.Indeterminate
                out.addAll(bounds)
                if (effective.strict && usesStrictMargin) strictLevels.add(level)
                null
            }

            LinearOp.GE -> {
                val bounds = prepareBounds(
                    effective.ordered, upper = false, effective.rhs, effective.strict, premise, beforeDefinition,
                ) ?: return ComponentResult.Indeterminate
                out.addAll(bounds)
                if (effective.strict && usesStrictMargin) strictLevels.add(level)
                null
            }

            LinearOp.EQ -> {
                val upperBounds = prepareBounds(
                    effective.ordered, upper = true, effective.rhs, strict = false, premise, beforeDefinition,
                ) ?: return ComponentResult.Indeterminate
                val lowerBounds = prepareBounds(
                    effective.ordered, upper = false, effective.rhs, strict = false, premise, beforeDefinition,
                ) ?: return ComponentResult.Indeterminate
                out.addAll(upperBounds)
                out.addAll(lowerBounds)
                null
            }

            LinearOp.NE -> {
                activeDisequalityStack.add(ActiveDisequality(effective, premise, level))
                null
            }
        }
    }

    fun reducePureInteger(relation: NormalizedLinearRelation): ReducedIntegerRelation {
        if (!relation.allInteger || relation.ordered.isEmpty() || relation.integerReduced) {
            return ReducedIntegerRelation.Relation(relation)
        }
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
        val reducedOrdered = canonicalTerms.intern(ExactOrderedTerms(ordered.columns, reducedCoeffs))
        val scaledRhs = relation.rhs * BigFraction.of(lcmDen, content)
        return when (relation.op) {
            LinearOp.EQ -> if (!scaledRhs.isInteger) {
                ReducedIntegerRelation.Contradiction
            } else {
                ReducedIntegerRelation.Relation(
                    NormalizedLinearRelation(
                        reducedOrdered, LinearOp.EQ, scaledRhs, strict = false, allInteger = true,
                        integerReduced = true,
                    ),
                )
            }

            LinearOp.NE -> if (!scaledRhs.isInteger) {
                ReducedIntegerRelation.Tautology
            } else {
                ReducedIntegerRelation.Relation(
                    NormalizedLinearRelation(
                        reducedOrdered, LinearOp.NE, scaledRhs, strict = false, allInteger = true,
                        integerReduced = true,
                    ),
                )
            }

            LinearOp.LE -> {
                val tight = if (relation.strict) scaledRhs.ceil() - BigFraction.ONE else scaledRhs.floor()
                ReducedIntegerRelation.Relation(
                    NormalizedLinearRelation(
                        reducedOrdered, LinearOp.LE, tight, strict = false, allInteger = true, integerReduced = true,
                    ),
                )
            }

            LinearOp.GE -> {
                val tight = if (relation.strict) scaledRhs.floor() + BigFraction.ONE else scaledRhs.ceil()
                ReducedIntegerRelation.Relation(
                    NormalizedLinearRelation(
                        reducedOrdered, LinearOp.GE, tight, strict = false, allInteger = true, integerReduced = true,
                    ),
                )
            }
        }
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
    ): Boolean {
        if (stop() || (hasPendingColumns && !flushPendingColumns(stop)) || lp.state == null) return false
        val batch = CoreSourceBoundBatch(lp, { index, strict ->
            if (strict && usesStrictMargin) activeStrictLevels.add(lp.state?.depth ?: 0)
            committed(index)
        })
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
                val bounds = prepareBounds(ordered, upper = true, row.rhs, row.strict, input.premise) {
                    !stop() && batch.flush()
                } ?: return batch.conflict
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
        val columns = IntArray(terms.size)
        val coefficients = MutableList(terms.size) { BigFraction.ZERO }
        if (marginPosition != MarginPosition.Leading) {
            // Canonical source terms sort each typed segment; static LP columns place real coordinates first.
            var real = 0
            var integer = terms.count { it.source is SearchRealValue }
            for (term in terms) {
                val index: Int
                val column = when (val key = term.source) {
                    is SearchIntValue -> {
                        if (key.variable !in 0 until intColumns.size) return false
                        index = integer++
                        intColumns[key.variable]
                    }

                    is SearchRealValue -> {
                        if (key.variable !in 0 until realColumns.size) return false
                        index = real++
                        realColumns[key.variable]
                    }

                    else -> return false
                }
                columns[index] = column
                coefficients[index] = term.coefficient
            }
            return assertTerms(
                ExactOrderedTerms(columns, coefficients),
                atom.upper,
                atom.threshold,
                atom.strict,
                premise,
            )
        }
        val combined = HashMap<Int, BigFraction>(terms.size * 2 + 1)
        for (term in terms) {
            val column = when (val key = term.source) {
                is SearchIntValue -> {
                    if (key.variable !in 0 until intColumns.size) return false
                    intColumns[key.variable]
                }

                is SearchRealValue -> {
                    if (key.variable !in 0 until realColumns.size) return false
                    realColumns[key.variable]
                }

                else -> return false
            }
            val next = (combined[column] ?: BigFraction.ZERO) + term.coefficient
            if (next.isZero) combined.remove(column) else combined[column] = next
        }
        return assertTerms(ExactOrderedTerms(combined), atom.upper, atom.threshold, atom.strict, premise)
    }

    fun sourceTerms(atom: SourceBoundAtom): Map<Int, BigFraction>? {
        val expression = LinkedHashMap<Int, BigFraction>()
        for (term in atom.terms) {
            val column = when (val key = term.source) {
                is SearchIntValue -> if (key.variable in 0 until intColumns.size) intColumns[key.variable] else {
                    return null
                }

                is SearchRealValue -> if (key.variable in 0 until realColumns.size) realColumns[key.variable] else {
                    return null
                }

                else -> return null
            }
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
            return NormalizedLinearRelation(ExactOrderedTerms.EMPTY, op, rhs, effectiveStrict, allInteger = false)
        }
        val ordered = ExactOrderedTerms(combined)
        var allInt = true
        for (i in 0 until ordered.size) {
            if (!declaredBounds[ordered.columnAt(i)].integral) {
                allInt = false
                break
            }
        }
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
        if (directConflict != null) {
            val row = directConflict.column - current.model.n
            val directSupport = LpExactSupport(
                current,
                if (row >= 0) listOf(row to current.model.row(row)) else emptyList(),
                listOf(directConflict.lower, directConflict.upper).map {
                    LpExactCitedSide(it.column, it.upper, it.side, it.witness)
                },
            )
            return lp.explainConflict(directSupport, context)
        }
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
        val allowBoundReconstruction = enforceMargin && strictMarginBoundBackoff.shouldReconstruct()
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
                        strictMarginBoundBackoff.recordReconstructionResult(escalated)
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
            strictMarginBoundBackoff.recordReconstructionResult(result)
            return true
        }
        return certifiedConflict || result.exactPrimal == null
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
        // Bounds only tighten at equal or deeper scopes, so a point violated at exactPointFailedDepth cannot become
        // feasible again until retraction pops below that depth.
        if (samePoint && exactPointFailedDepth >= 0 && state.depth >= exactPointFailedDepth) return false
        val arithmetic = MixedPointArithmetic(stop)
        stop.charge(point.size.toLong())
        if (!samePoint) {
            if (!point.all(arithmetic::admitted)) return false
            checkedPoint = if (immutable) point else point.toList()
            checkedState = null
            exactPointFailedDepth = -1
            exactPointFailedColumn = -1
            definitionPoint.clear()
            sourcePoint.clear()
        }
        val proof = pendingPointProof?.takeIf { it.point === point }
        val previousState = proof?.state ?: checkedState
        fun accept(): Boolean {
            if (stop()) return false
            checkedState = state
            exactPointFailedDepth = -1
            exactPointFailedColumn = -1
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
                val value = definitionPoint[rowIndex] ?: run {
                    var negative = BigFraction.ZERO
                    for (index in 0 until term.size) {
                        negative = arithmetic.subtractProduct(
                            negative,
                            term.coefficientAt(index),
                            point[term.columnAt(index)],
                        ) ?: return false
                    }
                    negative.negated().also { definitionPoint[rowIndex] = it }
                }
                holds(column, value)
            }
            if (!ok) failedColumn = column
            return ok
        }
        fun recordFailure(): Boolean {
            if (!stop()) {
                exactPointFailedDepth = state.depth
                if (failedColumn >= 0) exactPointFailedColumn = failedColumn
            }
            return false
        }
        // A certified predecessor for this point covers unchanged sides, including reusable
        // affine definitions. Only incompatible layout transitions need a full column scan.
        val changed = previousState?.let { state.checkChangedBounds(it, ::acceptsColumn) }
        if (changed == false) return recordFailure()
        if (changed == null) {
            val totalColumns = baseStructural + slackTermsByRowIndex.size
            val hint = exactPointFailedColumn
            if (hint in 0 until totalColumns && !acceptsColumn(hint)) return recordFailure()
            for (column in point.indices) if (!acceptsColumn(column)) return recordFailure()
            for (rowIndex in slackTermsByRowIndex.indices) {
                if (!acceptsColumn(baseStructural + rowIndex)) return recordFailure()
            }
        }
        return accept()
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
        if (point === checkedFloatPoint && floatPointFailedDepth >= 0 && state.depth >= floatPointFailedDepth) {
            return false
        }
        stop.charge(point.size.toLong())
        if (point !== checkedFloatPoint) {
            for (v in point) if (!v.isFinite()) return false
            checkedFloatPoint = point
            checkedFloatState = null
            floatPointFailedDepth = -1
            floatPointFailedColumn = -1
        }
        val previousState = checkedFloatState
        if (state.model === previousState?.model) {
            if (stop()) return false
            checkedFloatState = state
            floatPointFailedDepth = -1
            floatPointFailedColumn = -1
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
        fun recordFailure(): Boolean {
            if (!stop()) {
                floatPointFailedDepth = state.depth
                if (failedColumn >= 0) floatPointFailedColumn = failedColumn
            }
            return false
        }
        val changed = previousState?.let { state.checkChangedBounds(it, ::acceptsColumn) }
        if (changed == false) return recordFailure()
        if (changed == null) {
            val totalColumns = baseStructural + slackTermsByRowIndex.size
            val hint = floatPointFailedColumn
            if (hint in 0 until totalColumns && !acceptsColumn(hint)) return recordFailure()
            for (column in point.indices) if (!acceptsColumn(column)) return recordFailure()
            for (rowIndex in slackTermsByRowIndex.indices) {
                if (!acceptsColumn(baseStructural + rowIndex)) return recordFailure()
            }
        }
        if (stop()) return false
        checkedFloatState = state
        floatPointFailedDepth = -1
        floatPointFailedColumn = -1
        return true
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
            return SourceBoundAtom.integerSplit(
                context,
                listOf(SourceBoundTerm(SearchIntValue(integer), BigFraction.ONE)),
                value,
            )?.alternatives()?.also { onStage?.invoke("INTEGER_SPLIT_SOURCE") }
        }
        return null
    }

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
            val split = SourceBoundAtom.integerSplit(
                context,
                listOf(SourceBoundTerm(SearchIntValue(intVar), BigFraction.ONE)),
                threshold,
            ) ?: return null
            onStage("INTEGER_GUESS_SPLIT")
            return if (decreasing) split.alternatives() else split.alternatives().reversed()
        }
        return null
    }

    fun collectActiveCompactInequalities(): List<ExactRationalInequality> {
        val totalReals = realColumns.size
        val totalInts = intColumns.size
        val colToCompact = IntArray(declaredBounds.size) { -1 }
        for (r in 0 until totalReals) colToCompact[realColumns[r]] = r
        for (i in 0 until totalInts) colToCompact[intColumns[i]] = totalReals + i
        return collectActiveInequalities(colToCompact)
    }

    private fun compactToStructuralColumn(compact: Int): Int =
        if (compact < realVarCount) realColumns[compact] else intColumns[compact - realVarCount]

    private fun compactRowToStructural(row: ExactRationalInequality): ExactRationalInequality {
        if (marginPosition != MarginPosition.Leading) return row
        val pairs = row.columns.indices
            .map { compactToStructuralColumn(row.columns[it]) to row.coefficients[it] }
            .sortedBy { it.first }
        return ExactRationalInequality(
            IntArray(pairs.size) { pairs[it].first },
            List(pairs.size) { pairs[it].second },
            row.rhs,
            row.strict,
        )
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

    // Run double-bounded lattice reduction over all active inequalities in this core.
    fun tryLatticeReduction(context: SearchContext, stop: ExecutionControl): LatticeReductionOutcome {
        val totalReals = realColumns.size
        val totalInts = intColumns.size
        if (totalInts == 0) return LatticeReductionOutcome.Unavailable
        val colToCompact = IntArray(declaredBounds.size) { -1 }
        for (r in 0 until totalReals) colToCompact[realColumns[r]] = r
        for (i in 0 until totalInts) colToCompact[intColumns[i]] = totalReals + i
        val rows = collectActiveInequalities(colToCompact)
        if (rows.isEmpty()) return LatticeReductionOutcome.Unavailable
        return when (val reduction = reduceToBounded(rows, totalReals, totalInts, latticeFunding, stop)) {
            ExactLiraReduction.Infeasible -> LatticeReductionOutcome.Infeasible(explainAllActivePremises(context))
            ExactLiraReduction.Interrupted -> LatticeReductionOutcome.Unavailable
            is ExactLiraReduction.Bounded -> try {
                when (val solved = reduction.solver.solve(SearchNode(), stop)) {
                    ExactReducedSearchResult.Infeasible ->
                        LatticeReductionOutcome.Infeasible(explainAllActivePremises(context))

                    ExactReducedSearchResult.Interrupted -> LatticeReductionOutcome.Unavailable

                    is ExactReducedSearchResult.Found -> {
                        val structural = MutableList(declaredBounds.size) { BigFraction.ZERO }
                        if (usesStrictMargin) structural[marginColumnIndex] = BigFraction.ONE
                        for (r in 0 until totalReals) structural[realColumns[r]] = solved.sourceValues[r]
                        for (i in 0 until totalInts) structural[intColumns[i]] = solved.sourceValues[totalReals + i]
                        if (verifyPointAgainstAllActive(structural)) {
                            LatticeReductionOutcome.FoundPoint(structural)
                        } else {
                            LatticeReductionOutcome.Unavailable
                        }
                    }

                    is ExactReducedSearchResult.Split -> {
                        val alternatives = registeredReducedSplit(
                            reduction.system,
                            solved.integer,
                            solved.floor.asFraction(),
                            context,
                        ) ?: return LatticeReductionOutcome.Unavailable
                        LatticeReductionOutcome.Split(alternatives)
                    }
                }
            } finally {
                reduction.close()
            }
        }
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
        return when (val bounded = reduced.solver.solve(node, stop)) {
            is ExactReducedSearchResult.Split -> {
                if (beforeSplit()) return LatticeReductionOutcome.Unavailable
                val split = registeredReducedSplit(reduced.system, bounded.integer, bounded.floor.asFraction(), context)
                    ?: return LatticeReductionOutcome.Unavailable
                LatticeReductionOutcome.Split(split)
            }

            ExactReducedSearchResult.Infeasible -> LatticeReductionOutcome.Infeasible(explainInfeasible())

            ExactReducedSearchResult.Interrupted -> LatticeReductionOutcome.Unavailable

            is ExactReducedSearchResult.Found -> LatticeReductionOutcome.FoundPoint(bounded.sourceValues)
        }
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

    fun verifyPointAgainstAllActive(point: List<BigFraction>): Boolean {
        for (col in 0 until declaredBounds.size) {
            if (col == marginColumnIndex) continue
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

    fun relationSatisfied(relation: NormalizedLinearRelation, point: List<BigFraction>): Boolean =
        relation.op.holds(evaluateOrdered(relation.ordered, point).compareTo(relation.rhs), relation.strict)

    fun evaluateOrdered(ordered: ExactOrderedTerms, point: List<BigFraction>): BigFraction {
        var sum = BigFraction.ZERO
        for (i in 0 until ordered.size) {
            sum += ordered.coefficientAt(i) * point[ordered.columnAt(i)]
        }
        return sum
    }

    private fun collectActiveInequalities(colToCompact: IntArray): List<ExactRationalInequality> {
        val rows = ArrayList<ExactRationalInequality>()
        for (col in 0 until declaredBounds.size) {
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
        fun appendRelation(rel: NormalizedLinearRelation) {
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

    private fun assertTerms(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
    ): Boolean {
        if (hasPendingColumns && !flushPendingColumns()) return false
        val bounds = prepareBounds(ordered, upper, threshold, strict, premise) ?: return false
        val result = lp.assertBounds(bounds)
        if (result is LpBoundBatchResult.Declined) return false
        if (strict && usesStrictMargin) activeStrictLevels.add(lp.state?.depth ?: 0)
        return true
    }

    private fun prepareBound(
        ordered: ExactOrderedTerms,
        upper: Boolean,
        threshold: BigFraction,
        strict: Boolean,
        premise: SearchAtomPremise,
        beforeDefinition: () -> Boolean = { true },
    ): LpPremisedBound? {
        val fixed = rootFixedColumns(ordered.columns)
        val slot = if (fixed.isEmpty()) {
            normalized.getOrPut(ordered) { SmtTermSlot(intern(ordered, declaredFixed)) }
        } else {
            SmtTermSlot(intern(ordered, declaredFixed + fixed))
        }
        val term = slot.term
        val column = resolveOrAppendColumn(slot, beforeDefinition) ?: return null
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
        beforeDefinition: () -> Boolean = { true },
    ): List<LpPremisedBound>? {
        val original = prepareBound(ordered, upper, threshold, strict, premise, beforeDefinition) ?: return null
        if (!usesStrictMargin || !strict) return listOf(original)
        val interior = withMarginTerm(ordered, if (upper) BigFraction.ONE else BigFraction.MINUS_ONE)
        val interiorBound = prepareBound(interior, upper, threshold, strict = false, premise, beforeDefinition)
            ?: return null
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

    private fun resolveOrAppendColumn(slot: SmtTermSlot, beforeAppend: () -> Boolean): Int? {
        val ordered = slot.term.ordered
        if (ordered.size == 1) return ordered.columnAt(0)
        val state = lp.state ?: return null
        val cachedRow = slot.slackRowIndex
        if (cachedRow >= 0) return state.model.n + cachedRow
        val existing = slackRowIndexByTerm[ordered]
        if (existing != null) {
            slot.slackRowIndex = existing
            return state.model.n + existing
        }
        if (!beforeAppend()) return null
        val live = lp.state ?: return null
        val id = live.rows.lastId + 1L
        val rowIndex = live.model.m
        val rowTerms = ExactLpRowTerms.Builder()
        ordered.forEach { column, coefficient ->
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
        slackRowIndexByTerm[ordered] = rowIndex
        slackTermsByRowIndex.add(ordered)
        slot.slackRowIndex = rowIndex
        val updated = lp.state ?: return null
        return updated.model.n + rowIndex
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
            if (column in declaredFixed) return@filter false
            val lower = state.activeSide(column, false)?.side ?: return@filter false
            val upper = state.activeSide(column, true)?.side ?: return@filter false
            !lower.strict && !upper.strict && lower.number.value == upper.number.value &&
                lower.premises == null && upper.premises == null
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

    // Tracks repeated MISSING_BOUND_SIDE rejections on zero-margin bound reconstruction and backs off
    // exact reconstruction exponentially with periodic re-probing while keeping direct bound checks active.
    private class StrictMarginBoundBackoff {
        private var consecutiveRejections: Int = 0
        private var skipDelay: Int = 0
        private var skipped: Int = 0

        fun shouldReconstruct(): Boolean = skipDelay == 0 || skipped >= skipDelay

        fun recordSkipped() {
            if (skipDelay > 0 && skipped < Int.MAX_VALUE) skipped++
        }

        fun recordReconstructionResult(result: CertifiedLpResult) {
            if (result.lowerBound?.let { it >= BigFraction.ZERO } == true) {
                consecutiveRejections = 0
                skipDelay = 0
                skipped = 0
            } else if (result.bound == null && result.reconstruction?.dualRejection != null) {
                if (skipDelay > 0) {
                    skipDelay = if (skipDelay >= STRICT_MARGIN_BOUND_BACKOFF_MAX / 2) {
                        STRICT_MARGIN_BOUND_BACKOFF_MAX
                    } else {
                        skipDelay * 2
                    }
                    skipped = 0
                } else {
                    consecutiveRejections++
                    if (consecutiveRejections >= STRICT_MARGIN_BOUND_BACKOFF_THRESHOLD) {
                        skipDelay = STRICT_MARGIN_BOUND_BACKOFF_INITIAL
                        skipped = 0
                    }
                }
            }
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

private class CoreSourceBoundBatch(
    private val lp: LpPropagator,
    private val committed: (Int, Boolean) -> Unit,
) {
    private val bounds = ArrayList<LpPremisedBound>()
    private val completedComparisons = IntArrayList()
    private val completedBoundEnds = IntArrayList()
    private val completedStrict = IntArrayList()
    private val lower = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    private val upper = MutableIntObjectMap<ExactLpSide>(initialCapacity = 2)
    private var leastColumn = Int.MAX_VALUE
    var conflict = false
        private set

    fun hasBoundsBelow(columns: Int): Boolean = leastColumn < columns

    private fun activeSide(column: Int, upperSide: Boolean): ExactLpSide? =
        (if (upperSide) upper[column] else lower[column]) ?: lp.state?.activeSide(column, upperSide)?.side

    fun add(bound: LpPremisedBound): Boolean {
        val column = bound.column
        val previous = activeSide(column, bound.upper)
        if (previous != null && !bound.side.strongerThan(previous, bound.upper)) return true
        bounds += bound
        val sides = if (bound.upper) upper else lower
        sides.put(column, bound.side)
        leastColumn = minOf(leastColumn, column)
        return ExactLpBounds(activeSide(column, false), activeSide(column, true)).consistent
    }

    fun complete(index: Int, strict: Boolean) {
        completedComparisons.add(index)
        completedBoundEnds.add(bounds.size)
        completedStrict.add(if (strict) 1 else 0)
    }

    fun flush(): Boolean {
        val result = lp.assertBounds(bounds)
        if (result is LpBoundBatchResult.Declined) return false
        // Counts address strengthened sides, including both sides of an equality, rather than source rows.
        for (index in 0 until completedComparisons.size) {
            if (completedBoundEnds[index] > result.count) break
            committed(completedComparisons[index], completedStrict[index] != 0)
        }
        bounds.clear()
        completedComparisons.clear()
        completedBoundEnds.clear()
        completedStrict.clear()
        lower.clear()
        upper.clear()
        leastColumn = Int.MAX_VALUE
        conflict = result is LpBoundBatchResult.Conflict
        return !conflict
    }
}

private fun ExactOrderedTerms.valueAt(point: List<BigFraction>, arithmetic: MixedPointArithmetic): BigFraction? {
    var negative = BigFraction.ZERO
    for (index in 0 until size) {
        negative = arithmetic.subtractProduct(negative, coefficientAt(index), point[columnAt(index)]) ?: return null
    }
    return negative.negated()
}

private val EMPTY_AFFINE_INPUTS: List<PartialLinearSide?> = listOf(null, null)
