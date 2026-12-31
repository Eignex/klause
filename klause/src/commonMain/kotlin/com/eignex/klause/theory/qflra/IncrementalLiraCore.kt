package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.linear.ExactComparison
import com.eignex.klause.ir.linear.ExactOrderedTerms
import com.eignex.klause.ir.linear.ExactRowTermPool
import com.eignex.klause.ir.linear.IntegerRowRounding
import com.eignex.klause.ir.linear.asFraction
import com.eignex.klause.ir.linear.exactColumnLower
import com.eignex.klause.ir.linear.exactColumnUpper
import com.eignex.klause.ir.linear.exactRow
import com.eignex.klause.ir.linear.integerLowerBound
import com.eignex.klause.ir.linear.integerUpperBound
import com.eignex.klause.lp.ExactMixedEchelonHermite
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.bounding.LpPremisedBound
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSeparatorGate
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.ExponentialAttemptBackoff
import com.eignex.klause.lp.engine.FloatLpResult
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
import com.eignex.klause.lp.engine.support
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchValueKey
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.stats.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

// Exact linear-arithmetic core of IncrementalLiraComponent.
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
    private val solveContext: () -> LpSolveContext = { LpSolveContext.Production },
    lpTuning: LpTuning = LpTuning.DEFAULT,
    onWork: (SourceLpWorkStats) -> Unit = {},
) : AutoCloseable {
    private val realColumns = IntArrayList()
    private val intColumns = IntArrayList()
    private val columnToVarId = IntArrayList()
    private val declaredBounds = ArrayList<DeclaredColumnBounds>()
    private val declaredFixed = HashMap<Int, FixedSmtColumn>()

    val realVarCount: Int get() = realColumns.size
    val intVarCount: Int get() = intColumns.size
    val structuralCount: Int get() = declaredBounds.size
    val activeStrictCount: Int get() = activeStrictLevels.size
    val intBranchDepth: Int get() = intBranchLevels.size
    val activeDisequalities: List<ActiveDisequality> get() = activeDisequalityStack
    val unconditionalRowCount: Int get() = unconditionalRows.size
    val assertedCount: Int get() = assertedStack.size

    fun assertedRelation(index: Int): NormalizedLinearRelation = assertedStack[index].relation

    fun assertedPremise(index: Int): SearchAtomPremise = assertedStack[index].premise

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

    private val gmiTrialGate = solveContext().takeIf {
        !it.numericalDeductions && it.certificationPolicy === ProductionLpCertificationPolicy
    }?.let { LpSeparatorGate(count = 1, warmup = 1, window = 1) }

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

    val points = LiraPointChecks(this, slackTermsByRowIndex)

    private val latticeFunding = LatticeReductionFunding(solveContext, lpTuning.sourceLpWorkQuantum, onWork)
    private val completionBudget = SourceLpBudget(
        Int.MAX_VALUE,
        solveContext = solveContext,
        onWork = onWork,
        lpTuning = lpTuning,
    )

    init {
        columnToVarId.add(-1)
        declaredBounds.add(DeclaredColumnBounds(BigFraction.ZERO, BigFraction.ONE, integral = false))
    }

    fun realColumn(variable: Int): Int = realColumns[variable]

    fun intColumn(variable: Int): Int = intColumns[variable]

    fun declaredLower(column: Int): BigFraction? = declaredBounds[column].lower

    fun declaredUpper(column: Int): BigFraction? = declaredBounds[column].upper

    fun observeSearchWork(work: Long) {
        latticeFunding.observeSearch(work)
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
        if (floatRes == null || !floatRes.optimal || intVarCount == 0) return false
        if (solveContext().certificationPolicy !== ProductionLpCertificationPolicy) return false
        val coordinates = structuralCount
        if (stop.stoppedAfter(coordinates.toLong()) || floatRes.primal.size < coordinates) return false
        floatCandidate = floatRes.primal.copyOf(coordinates)
        return true
    }

    // Append a real variable dynamically, returning its zero-based real variable id.
    fun addRealVariable(lower: BigFraction? = null, upper: BigFraction? = null): Int =
        appendVariable(lower, upper, integral = false)

    // Append an integer variable dynamically, returning its zero-based integer variable id.
    fun addIntVariable(lower: BigInt? = null, upper: BigInt? = null): Int =
        appendVariable(lower?.asFraction(), upper?.asFraction(), integral = true)

    private fun appendVariable(lower: BigFraction?, upper: BigFraction?, integral: Boolean): Int {
        check(!closed) { "incremental linear core is closed" }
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
            tag = if (column == LIRA_MARGIN_COLUMN) -1 else column,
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

    // Install the LP over the registered columns. Rows follow with the bounds that use them.
    fun install(stop: ExecutionControl? = null): Boolean {
        if (installed) return !declined
        if (stop?.invoke() == true) return false
        val model = ExactLpModel(
            matrix = List(declaredBounds.size) { emptyList() },
            rhs = emptyList(),
            columns = List(declaredBounds.size, ::declaredColumn),
            rows = emptyList(),
            objective = ExactLpObjective(List(declaredBounds.size) {
                ExactLpNumber.of(if (it == LIRA_MARGIN_COLUMN) -1L else 0L)
            }),
        )
        if (!(if (stop == null) lp.install(this, model) else lp.install(this, model, stop))) {
            declined = true
            return false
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
            lp.state?.let(points::changeLevel)
        }
        return ok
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
                lp.state?.let(points::changeLevel)
            }
        } else if (installed) {
            lp.state?.let(points::changeLevel)
        }
        points.retract(decisionLevel)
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
        points.release()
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
        if (strict) strictLevels.add(level)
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
            LinearOp.LE -> scaledRhs.integerUpperBound(relation.strict)
            LinearOp.GE -> scaledRhs.integerLowerBound(relation.strict)
        }
        return ReducedIntegerRelation.Relation(
            NormalizedLinearRelation(
                reducedOrdered, relation.op, tight, strict = false, allInteger = true, integerReduced = true,
            ),
        )
    }

    fun assertAtom(atom: SourceBoundAtom, premise: SearchAtomPremise): Boolean {
        val terms = atom.terms
        val combined = combine(terms) ?: return false
        return assertTerms(ExactOrderedTerms(combined), atom.upper, atom.threshold, atom.strict, premise)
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
        if (column !in 0 until declaredBounds.size || column == LIRA_MARGIN_COLUMN) return null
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
        val columns = IntArray(ordered.size + 1)
        val coeffs = ArrayList<BigFraction>(ordered.size + 1)
        columns[0] = LIRA_MARGIN_COLUMN
        coeffs.add(marginCoeff)
        for (i in 0 until ordered.size) {
            columns[i + 1] = ordered.columnAt(i)
            coeffs.add(ordered.coefficientAt(i))
        }
        return ExactOrderedTerms(columns, coeffs)
    }

    fun hasPositiveMargin(point: List<BigFraction>?): Boolean = if (activeStrictCount > 0) {
        point?.getOrNull(LIRA_MARGIN_COLUMN)?.signum()?.let { it > 0 } == true
    } else {
        point != null
    }

    // Explain an LP conflict using its exact Farkas support when present, falling back to direct
    // contradictory bound support or all active premises only when the LP produced no support object
    // (preserving null when a cited support bound has an unavailable premise).
    fun explainLpConflict(support: LpExactSupport?, context: SearchContext): SearchExplanation? {
        if (support != null) {
            return lp.explainConflict(support, context)
        }
        if (context.cancelled()) return null
        val current = lp.state
        val directConflict = current?.conflict
        if (directConflict != null) return lp.explainConflict(directConflict.support(current), context)
        return explainAllActivePremises(context)
    }

    fun allActivePremise(): SearchAtomPremise {
        val leaves = ArrayList<SearchAtomPremise>(assertedStack.size)
        for (entry in assertedStack) leaves.add(entry.premise)
        return SearchAtomPremise.All(leaves)
    }

    fun explainAllActivePremises(context: SearchContext): SearchExplanation? =
        context.explainAtoms(allActivePremise())

    // If the LP already holds an immediate bound conflict, certify and explain it.
    fun solvePendingConflict(context: SearchContext): ComponentResult? {
        if (hasPendingColumns && !flushPendingColumns()) return ComponentResult.Indeterminate
        val state = lp.state ?: return ComponentResult.Indeterminate
        if (state.conflict == null) return null
        val certified = lp.solve(claim = LpClaim.CONTRADICTION, boundTarget = BigFraction.ZERO)
            ?: return ComponentResult.Indeterminate
        if (certified.verdict == LpVerdict.INFEASIBLE) {
            return ComponentResult.Conflict(explainLpConflict(certified.conflictSupport, context))
        }
        return null
    }

    // Solve the current LP relaxation with unified strict-margin escalation and Farkas conflict certification.
    fun solveRelaxation(
        context: SearchContext,
        partialConflictOnly: Boolean = false,
        stop: ExecutionControl = ExecutionControl.Never,
    ): RelaxationSolveOutcome {
        if (hasPendingColumns && !flushPendingColumns(stop)) return RelaxationSolveOutcome.Indeterminate()
        val enforceMargin = activeStrictCount > 0
        val marginCol = if (enforceMargin) LIRA_MARGIN_COLUMN else -1
        val allowBoundReconstruction = enforceMargin && strictMarginBoundBackoff.shouldAttempt()
        var result = if (partialConflictOnly) {
            lp.solvePartialConflict(
                strictMarginColumn = marginCol,
                allowBoundReconstruction = allowBoundReconstruction,
            )
        } else {
            lp.solve(
                claim = LpClaim.FEASIBLE_COMPLETION,
                boundTarget = BigFraction.ZERO.takeIf { enforceMargin },
                strictMarginColumn = marginCol,
                allowBoundReconstruction = allowBoundReconstruction,
            )
        }
        if (result == null || stop()) return RelaxationSolveOutcome.Indeterminate(result)
        val attemptedFullMarginBound = observeInitialMarginBound(result, enforceMargin, allowBoundReconstruction)
        // If single-solve bound escalation did not prove margin <= 0 (e.g. a tiny positive margin within float
        // tolerance), run one exact feasibility completion without bound escalation to recover the interior point.
        if (!partialConflictOnly && enforceMargin && result.verdict != LpVerdict.INFEASIBLE &&
            result.exactPrimal == null && result.lowerBound?.let { it >= BigFraction.ZERO } != true &&
            !repeatsDeclinedRefutation(result) && !stop()
        ) {
            val recovered = lp.solve(
                claim = LpClaim.FEASIBLE_COMPLETION,
                boundTarget = BigFraction.ZERO,
                strictMarginColumn = -1,
            )
            if (recovered != null) result = recovered
        }
        if (stop()) return RelaxationSolveOutcome.Indeterminate(result)
        var marginAccepted = hasPositiveMargin(result.exactPrimal)
        if (!partialConflictOnly && result.verdict != LpVerdict.INFEASIBLE &&
            enforceMargin && !marginAccepted &&
            result.lowerBound?.let { it >= BigFraction.ZERO } != true &&
            !repeatsDeclinedRefutation(result) && !stop()
        ) {
            if (result.exactPrimal?.take(structuralCount)?.let(::satisfiesActiveStrict) == true) {
                marginAccepted = true
            } else if (!attemptedFullMarginBound && (allowBoundReconstruction || result.exactPrimal != null)) {
                val escalated = lp.solve(
                    claim = LpClaim.BOUND,
                    boundTarget = BigFraction.ZERO,
                )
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
            val explanation = explainLpConflict(support, context)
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
        if (!floatRes.optimal || LIRA_MARGIN_COLUMN !in floatRes.primal.indices) return false
        return floatRes.primal[LIRA_MARGIN_COLUMN] <= lpIntegralityTolerance(solveContext().feasibilityTolerance)
    }

    // A bound query over the same rows ends on the same float ray, which the feasibility query could not certify.
    private fun repeatsDeclinedRefutation(result: CertifiedLpResult): Boolean =
        result.float == null && result.exactPrimal == null &&
            lp.floatTermination == LpFloatTermination.INFEASIBLE_CANDIDATE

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
        val terms = orderedToSourceTerms(rel.ordered) ?: return ComponentCheck.Indeterminate
        val lowerAtom = SourceBoundAtom.boundSplit(context, terms, rel.rhs, upper = true, strict = true)
            ?: return ComponentCheck.Indeterminate
        val upperAtom = SourceBoundAtom.boundSplit(context, terms, rel.rhs, upper = false, strict = true)
            ?: return ComponentCheck.Indeterminate
        val ltLit = lowerAtom.positive.literal
        val gtLit = upperAtom.negative.literal
        val premiseClause = context.explainAtoms(disequality.premise)
            ?: return ComponentCheck.Indeterminate
        return context.addLemma(SearchExplanation(premiseClause.literals + intArrayOf(ltLit, gtLit))).toCheck()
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

    fun splitInteger(variable: Int, value: BigFraction, context: SearchContext): List<SearchDecision>? =
        SourceBoundAtom.integerSplit(context, integerTerm(variable), value)?.alternatives()

    fun prepareCompleteGmi(
        context: SearchContext,
        point: List<BigFraction>,
        stop: ExecutionControl,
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
        val result = prepareSmtGmi(lp, basis, point, context, solveContext(), stop.shorten(0.25))
        return result
    }

    fun runGmiTrial(
        trial: SmtGmiFeasibility.Trial,
        context: SearchContext,
        stop: ExecutionControl,
    ): SmtGmiFeasibility.Decision? {
        val gate = gmiTrialGate ?: return null
        if (stop() || !context.executionControls.canCommitDecision()) return null
        if (!gate.shouldRun(0)) return null
        val decision = trial.solve()
        gate.record(0, productive = decision != null)
        return decision
    }

    // One-shot tableau GMI separation and gated trial for incremental callers.
    fun tryTableauGmi(
        context: SearchContext,
        point: List<BigFraction>,
        stop: ExecutionControl,
    ): SmtGmiFeasibility.Decision? = when (val prepared = prepareCompleteGmi(context, point, stop)) {
        is SmtGmiFeasibility.Decision -> prepared
        is SmtGmiFeasibility.Trial -> runGmiTrial(prepared, context, stop)
        null -> null
    }

    fun completeReals(
        columns: Int,
        rows: List<ExactRationalInequality>,
        stop: ExecutionControl,
    ): List<BigFraction>? = completeMixedRealComponents(columns, rows, completionBudget, stop)

    // Recover an exact mixed witness, relaxation point, explained conflict, or integer split from
    // the retained optimal float LP primal when exact LP reconstruction declined.
    fun recoverFromFloatCandidate(
        rows: List<ExactRationalInequality>,
        context: SearchContext,
        stop: ExecutionControl,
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
            realCompletion = { cols, residual, token -> completeReals(cols, residual, token) },
            onRefuted = { refuted = it },
        )
        if (completed != null) {
            return MixedRecoveryOutcome.FoundPoint(compactToStructural(completed))
        }
        refuted?.let { guess ->
            refutedLeaf(guess, rows, context, stop)?.let { conflict ->
                return MixedRecoveryOutcome.Conflict(conflict.explanation)
            }
        }
        if (!stop()) {
            var contradiction: RefutedIntegerGuess? = null
            val relaxed = recoverRelaxationPoint(
                realVarCount + intVarCount,
                compactPrimal,
                rows,
                stop,
            ) { contradiction = it }
            contradiction?.let { guess ->
                refutedLeaf(guess, rows, context, stop)?.let { conflict ->
                    return MixedRecoveryOutcome.Conflict(conflict.explanation)
                }
            }
            if (relaxed != null) {
                return MixedRecoveryOutcome.FoundPoint(compactToStructural(relaxed))
            }
        }
        val activeRefuted = refuted
        if (activeRefuted != null && !stop()) {
            excludeGuess(activeRefuted, context)?.let { split ->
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
        val explanation = direct ?: explainAllActivePremises(context)
        return ComponentCheck.Infeasible(explanation)
    }

    // Splitting beside a guessed coordinate is exhaustive for any value. Each split seats one bound of the consequence
    // at the guess, so a guess repeated down the branch reaches refutedLeaf after its cited coordinates run out.
    private fun excludeGuess(
        refuted: RefutedIntegerGuess,
        context: SearchContext,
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
        val terms = row.columns.indices.associate { compactToStructuralColumn(row.columns[it]) to row.coefficients[it] }
        return exactRow(terms, row.rhs, row.strict)
    }

    private fun structuralFloatToCompact(primal: DoubleArray): DoubleArray {
        val compact = DoubleArray(realVarCount + intVarCount)
        for (r in 0 until realVarCount) compact[r] = primal[realColumns[r]]
        for (i in 0 until intVarCount) compact[realVarCount + i] = primal[intColumns[i]]
        return compact
    }

    private fun compactToStructural(compact: List<BigFraction>): List<BigFraction> {
        val structural = MutableList(declaredBounds.size) { BigFraction.ZERO }
        structural[LIRA_MARGIN_COLUMN] = BigFraction.ONE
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
                val solved = reduction.solver.solve(stop)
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
            if (col == LIRA_MARGIN_COLUMN) continue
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
        if (strict) activeStrictLevels.add(lp.state?.depth ?: 0)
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
        if (!strict) return listOf(original)
        val interior = withMarginTerm(ordered, if (upper) BigFraction.ONE else BigFraction.MINUS_ONE)
        val interiorBound = prepareBound(interior, upper, threshold, strict = false, premise) ?: return null
        return listOf(original, interiorBound)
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

    private class UnconditionalRow(val relation: NormalizedLinearRelation, var assertedDepth: Int)

    private data class AssertedRelation(
        val relation: NormalizedLinearRelation,
        val premise: SearchAtomPremise,
        val level: Int,
    )

    private class SmtTermSlot(val term: NormalizedSmtTerm) {
        var slackRowIndex: Int = -1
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
