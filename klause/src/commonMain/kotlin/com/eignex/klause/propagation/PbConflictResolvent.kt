package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.ReifiedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.CardinalityPropagator
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.ExactPseudoBooleanPropagator
import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanPropagator
import com.eignex.klause.factor.bool.loadPseudoBooleanReason
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times

// Resolves pseudo-Boolean conflicts with coefficient-carrying reasons. If a sound PB derivation is not
// available, `failed` sends the conflict through `ClauseResolvent`.
internal class PbConflictResolvent(private val state: PropagationState, private val graph: ReasonGraph) :
    ConflictResolvent {

    private val acc = PbAccumulator(state.problem.numBoolVars)
    private val reason = PbAccumulator(state.problem.numBoolVars)
    private var budget = ArithmeticLearningBudget(state)
    private val resolvedVars = IntHashSet()
    private val bumped = IntHashSet()

    // -1 for an external clause seed (LP Farkas, decision conflict).
    var seedFactorId: Int = -1
    var seedNativeCutoff: Boolean = false
    var seedNativePbRow: Int = -1

    private var conflictLevel = 0
    private var currentLevelCount = 0
    private var compactTotalAbs = 0L
    private var compactFalseBelow = 0L
    private var compactTrackingValid = true
    private var seeded = false
    private var pendingPivot = -1
    private var touchedCutoff = false
    private var hasCutoffBaseline = false
    private var compactCutoffBaseline = Long.MAX_VALUE
    private var wideCutoffBaseline: BigInt? = null
    private var levelStamp = IntArray(0)
    private var levelEpoch = 0
    private var falseWeightAtLevel = LongArray(0)
    private var maxWeightAtLevel = LongArray(0)
    private var maxFalseWeightAtLevel = LongArray(0)
    private val levelScratch = IntArrayList()
    private val candVars = IntArrayList()
    private val candPrio = IntArrayList()
    private var candWeights = LongArray(0)

    init {
        acc.onCoefChanged = ::onAccChanged
        acc.onCompactCoefChanged = ::onAccCompactChanged
        acc.onCleared = {
            currentLevelCount = 0
            compactTotalAbs = 0L
            compactFalseBelow = 0L
            compactTrackingValid = true
        }
    }

    private fun onAccChanged(v: Int, oldCoef: BigInt, newCoef: BigInt) {
        if (resolvedVars.contains(v)) return
        if (graph.levelOf(v) != conflictLevel) return
        val wasLive = oldCoef != BIG_ZERO && state.litFalse(Lit.make(v, oldCoef > BIG_ZERO))
        val nowLive = newCoef != BIG_ZERO && state.litFalse(Lit.make(v, newCoef > BIG_ZERO))
        if (wasLive != nowLive) {
            if (nowLive) currentLevelCount++ else currentLevelCount--
        }
    }

    private fun onAccCompactChanged(v: Int, oldCoef: Long, newCoef: Long) {
        val lvl = graph.levelOf(v)
        if (!resolvedVars.contains(v) && lvl == conflictLevel) {
            val wasLive = oldCoef != 0L && state.litFalse(Lit.make(v, oldCoef > 0L))
            val nowLive = newCoef != 0L && state.litFalse(Lit.make(v, newCoef > 0L))
            if (wasLive != nowLive) {
                if (nowLive) currentLevelCount++ else currentLevelCount--
            }
        }
        if (compactTrackingValid) {
            val oldAbs = if (oldCoef < 0L) -oldCoef else oldCoef
            val newAbs = if (newCoef < 0L) -newCoef else newCoef
            val nextTotal = addExactOrNull(compactTotalAbs - oldAbs, newAbs)
            if (nextTotal == null) {
                compactTrackingValid = false
            } else {
                compactTotalAbs = nextTotal
                if (state.boolAssignedAt(v) && lvl < conflictLevel) {
                    val wasFalse = oldCoef != 0L && state.litFalse(Lit.make(v, oldCoef > 0L))
                    val nowFalse = newCoef != 0L && state.litFalse(Lit.make(v, newCoef > 0L))
                    var fb = compactFalseBelow
                    if (wasFalse) fb -= oldAbs
                    if (nowFalse) {
                        val nextFb = addExactOrNull(fb, newAbs)
                        if (nextFb == null) compactTrackingValid = false else compactFalseBelow = nextFb
                    } else {
                        compactFalseBelow = fb
                    }
                }
            }
        }
    }

    var failed = false
        private set

    private fun decline(cause: String) {
        if (!failed) state.pbDeclinesFailed++
        markFailed(cause)
    }

    private fun markFailed(cause: String) {
        if (!failed) state.arithmeticLearningTrace?.record("pb.decline.$cause")
        failed = true
    }

    override val bumpBoolVars = IntArrayList()
    override val bumpIntVars = IntArrayList()
    override val offTrailFrontier = IntArrayList()

    fun releaseArithmetic() {
        acc.clear()
        reason.clear()
    }

    fun resourceDecline(reason: String) {
        if (!failed) state.pbDeclinesResource++
        markFailed("resource-$reason")
    }

    override fun reset(universe: Int) {
        budget = ArithmeticLearningBudget(state)
        acc.budget = budget
        reason.budget = budget
        acc.clear()
        reason.clear()
        resolvedVars.clear()
        bumped.clear()
        bumpBoolVars.clear()
        bumpIntVars.clear()
        offTrailFrontier.clear()
        conflictLevel = 0
        currentLevelCount = 0
        seeded = false
        pendingPivot = -1
        touchedCutoff = false
        hasCutoffBaseline = false
        compactCutoffBaseline = Long.MAX_VALUE
        wideCutoffBaseline = null
        failed = false
    }

    override val liveAtCurrentLevel: Int get() = currentLevelCount

    override fun isFrontier(v: Int): Boolean {
        if (resolvedVars.contains(v)) return false
        if (!acc.isWide) {
            val c = acc.compactCoefOf(v)
            if (c == 0L) return false
            return state.litFalse(Lit.make(v, c > 0L))
        }
        val c = acc.coefOf(v)
        if (c == BIG_ZERO) return false
        // The constraint literal of v is (v, c>0); it is a live frontier literal iff currently false.
        return state.litFalse(Lit.make(v, c > BIG_ZERO))
    }

    override fun resolveOut(pivot: Int) {
        if (isFrontier(pivot) && graph.levelOf(pivot) == conflictLevel) currentLevelCount--
        resolvedVars.add(pivot)
        pendingPivot = pivot
    }

    override fun addAsserting(pivot: Int) {
        // The asserting literal is already in `acc` with its coefficient.
    }

    override fun drainFrontier() {
        // `acc` already holds every lower-level literal.
    }

    // Seeds directly from a native PB row or objective cutoff without building a clause seed first.
    fun resolveDirectSeed(currentLevel: Int) {
        if (failed) return
        conflictLevel = currentLevel
        seeded = true
        if (!loadSeed(null) || !acc.hasSafeActivity()) decline("seed-or-activity") else bumpAll(acc)
    }

    // Resolves the pending pivot directly from its PB row/cutoff reason without building a lazy clause reason.
    fun resolveDirectPivot(currentLevel: Int) {
        if (failed) return
        val pivot = pendingPivot
        pendingPivot = -1
        if (pivot < 0) {
            decline("missing-pivot")
            return
        }
        cancel(pivot, null)
    }

    override fun resolve(reason: IntArray, currentLevel: Int) {
        if (failed || state.cutoffReasonDeclined) return
        state.arithmeticLearningTrace?.clause("pb.reason", reason, state)
        if (!booleanLiterals(reason)) {
            decline("non-boolean-reason")
            return
        }
        if (!seeded) {
            conflictLevel = currentLevel
            seeded = true
            if (!loadSeed(reason) || !acc.hasSafeActivity()) decline("seed-or-activity") else bumpAll(acc)
            return
        }
        val pivot = pendingPivot
        pendingPivot = -1
        if (pivot < 0) {
            decline("missing-pivot")
            return
        }
        cancel(pivot, reason)
    }

    // A seed has no forced literal, so cardinality and equality reasons, ambiguous without one, fall back to the
    // clause form.
    private fun loadSeed(reasonLits: IntArray?): Boolean {
        if (seedNativeCutoff) {
            if (state.declineCutoffReasons) {
                state.cutoffReasonDeclined = true
                return false
            }
            val cutoff = state.nativeEngine?.objectiveCutoff
            if (cutoff != null && cutoff.loadArithmeticReason(acc, budget, conflictLevel)) {
                touchedCutoff = true
                recordCutoffBaseline(acc, 1L)
                return true
            }
            return !failed && !state.cutoffReasonDeclined && reasonLits != null && acc.loadClause(reasonLits)
        }
        if (seedNativePbRow >= 0) {
            val pbs = state.nativeEngine?.pbRows
            if (pbs != null && pbs.loadArithmeticReason(seedNativePbRow, acc, budget)) {
                if (state.nativeEngine.objectiveCutoff != null) {
                    touchedCutoff = true
                    recordCutoffBaseline(acc, 1L)
                }
                return true
            }
            return !failed && !state.cutoffReasonDeclined && reasonLits != null && acc.loadClause(reasonLits)
        }
        if (seedFactorId >= 0 && loadFactor(seedFactorId, acc, forcedLit = Lit.NONE)) return true
        return !failed && !state.cutoffReasonDeclined && reasonLits != null && acc.loadClause(reasonLits)
    }

    // Division rule of Elffers and Nordström ("Divide and Conquer: Towards Faster Pseudo-Boolean Solving",
    // IJCAI 2018, https://doi.org/10.24963/ijcai.2018/180): divide the reason by its pivot coefficient rounding
    // up (a Chvátal-Gomory cut, so still implied), then add `acc + |coefₐ(pivot)|·reason`. The conflict side is
    // never scaled, so coefficients stay bounded, which LCM-scaling resolution loses.
    private fun cancel(pivot: Int, fallbackReasonLits: IntArray?) {
        val loadedRow = loadPivotReason(pivot, fallbackReasonLits)
        if (loadedRow == LOAD_FAILED || !reason.hasSafeActivity()) {
            decline("pivot-reason-or-activity")
            return
        }
        // A PB/cutoff row carries literals falsified *after* `pivot` was pinned (some already resolved out).
        // They were non-false when `pivot` was forced, so weakening them preserves slack < |coef(pivot)| at pin time
        // and prevents re-introducing already-resolved variables at the conflict level.
        if (loadedRow == LOAD_PB_ROW || loadedRow == LOAD_CUTOFF_PB_ROW) {
            val pivotPos = state.booleanReasons.positionAt(pivot)
            if (pivotPos > 0) {
                reason.weakenWhere(pivot) { v, isPos ->
                    state.litFalse(Lit.make(v, isPos)) &&
                        graph.levelOf(v) == conflictLevel &&
                        state.booleanReasons.positionAt(v) >= pivotPos
                }
            }
            if (!reason.hasSafeActivity()) {
                decline("pivot-reason-or-activity")
                return
            }
        }
        val isCutoffRow = loadedRow == LOAD_CUTOFF_ROW || loadedRow == LOAD_CUTOFF_PB_ROW
        if (!acc.isWide && !reason.isWide) {
            val a = acc.compactCoefOf(pivot)
            val b = reason.compactCoefOf(pivot)
            if (a == 0L || b == 0L || (a > 0L) == (b > 0L)) {
                decline("pivot-sign")
                return
            }
            val absA = if (a < 0L) -a else a
            val absB = if (b < 0L) -b else b
            if (absB > 1L) reason.divideKeepingCompact(pivot, absB) { lit -> state.litFalse(lit) }
            if (isCutoffRow) {
                touchedCutoff = true
                recordCutoffBaseline(reason, absA)
            }
            if (!acc.addScaled(reason, mulSelf = 1L, mulOther = absA) || !acc.hasSafeActivity()) {
                if (!failed) state.pbDeclinesOverflow++
                markFailed("combination-overflow")
                return
            }
            acc.saturate()
            bumpAll(reason)
            return
        }
        val a = acc.coefOf(pivot)
        val b = reason.coefOf(pivot)
        // Cancelling the pivot needs opposite-sign coefficients in the two constraints.
        if (a == BIG_ZERO || b == BIG_ZERO || (a > BIG_ZERO) == (b > BIG_ZERO)) {
            decline("pivot-sign")
            return
        }
        val absA = a.abs()
        val absB = b.abs()
        // Weaken only the reason's non-falsified literals whose coefficient the pivot coefficient does not divide,
        // the ones rounding would inflate into spurious slack. Unit-weight reasons are untouched, so the
        // pigeonhole counting structure survives.
        reason.divideKeeping(pivot, absB) { lit -> state.litFalse(lit) }
        if (isCutoffRow) {
            touchedCutoff = true
            recordCutoffBaselineWide(reason, absA)
        }
        // acc + absA·reason cancels the pivot (opposite signs, |reason pivot| = 1). acc is not scaled.
        if (!acc.addScaled(reason, mulSelf = BIG_ONE, mulOther = absA) || !acc.hasSafeActivity()) {
            if (!failed) state.pbDeclinesOverflow++
            markFailed("combination-overflow")
            return
        }
        acc.saturate()
        bumpAll(reason)
    }

    private fun loadPivotReason(pivot: Int, fallbackReasonLits: IntArray?): Int {
        val forcingFid = state.booleanReasons.factorAt(pivot)
        val forced = Lit.make(pivot, state.boolValueAt(pivot))
        if (NativePbRows.isNativePbFactor(forcingFid)) {
            val rowId = NativePbRows.rowIdOfFactor(forcingFid)
            val pbs = state.nativeEngine?.pbRows
            if (pbs != null && pbs.loadArithmeticReason(rowId, reason, budget) && reason.isNonZero(pivot)) {
                return if (state.nativeEngine.objectiveCutoff != null) LOAD_CUTOFF_PB_ROW else LOAD_PB_ROW
            }
            if (failed) return LOAD_FAILED
        } else if (state.nativeEngine != null &&
            isNativeObjectiveCutoffLazyReason(state.booleanReasons.antecedentsAt(pivot))
        ) {
            if (state.declineCutoffReasons) {
                state.cutoffReasonDeclined = true
                return LOAD_FAILED
            }
            val cutoff = state.nativeEngine.objectiveCutoff
            val pivotPos = state.booleanReasons.positionAt(pivot)
            if (cutoff != null &&
                cutoff.loadArithmeticReason(reason, budget, conflictLevel, pivot, pivotPos) &&
                reason.isNonZero(pivot)
            ) {
                return LOAD_CUTOFF_ROW
            }
            if (failed) return LOAD_FAILED
        } else if (loadFactor(forcingFid, reason, forced) && reason.isNonZero(pivot)) {
            val factor = if (forcingFid in 0 until state.totalFactorCount) state.factorAt(forcingFid) else null
            return when (factor) {
                is ClausePropagator -> LOAD_CLAUSE
                is ObjectiveCutoffPropagator -> LOAD_CUTOFF_ROW
                else -> LOAD_PB_ROW
            }
        }
        if (failed || state.cutoffReasonDeclined) return LOAD_FAILED
        val fallback = fallbackReasonLits ?: graph.antecedentsOf(pivot) ?: return LOAD_FAILED
        if (!booleanLiterals(fallback)) {
            decline("non-boolean-reason")
            return LOAD_FAILED
        }
        // The driver's antecedents omit the forced literal; add it back so the clause mentions the pivot.
        return if (reason.loadClauseWithExtra(fallback, forced)) LOAD_CLAUSE else LOAD_FAILED
    }

    // `forcedLit` selects the propagating half of a cardinality or equality reason (`Lit.NONE` for a seed). A
    // `boolReason` can name a since-forgotten learned constraint, so an out-of-range id falls back to the clause
    // form rather than indexing a compacted store.
    private fun loadFactor(fid: Int, target: PbAccumulator, forcedLit: Int): Boolean {
        state.arithmeticLearningTrace?.record("pb.source", fid.toLong(), forcedLit.toLong())
        if (fid < 0 || fid >= state.totalFactorCount) return false
        return when (val f = state.factorAt(fid)) {
            is ReifiedPseudoBooleanPropagator ->
                admitSource(f.literals) && f.loadArithmeticReason(target, forcedLit, state, budget)
            is ExactPseudoBooleanPropagator ->
                admitSource(f.literals) && f.loadArithmeticReason(target, forcedLit, state, budget)
            is LearnedExactPbPropagator -> admitSource(f.literals) && target.loadPb(f.weights, f.literals, f.degree)
            IndexedPseudoBooleanPropagator -> {
                val source = state.problem.factors[fid] as PseudoBoolean
                val words = checkNotNull(source.integerConstants)
                admitSource(source.literals) && loadPseudoBooleanReason(
                    target, forcedLit, state, words.coefficients, source.literals, source.op, words.bound,
                )
            }
            is PseudoBooleanPropagator -> admitSource(f.literals) && f.loadReason(target, forcedLit, state)
            is CardinalityPropagator -> admitSource(f.literals) && f.loadReason(target, forcedLit, state)
            is ObjectiveCutoffPropagator -> when {
                state.declineCutoffReasons -> {
                    state.cutoffReasonDeclined = true
                    false
                }
                !f.booleanOnly || f.bound == null -> false
                else -> {
                    val pivotVar = if (forcedLit == Lit.NONE) -1 else Lit.variable(forcedLit)
                    val pivotPos = if (pivotVar >= 0) state.booleanReasons.positionAt(pivotVar) else -1
                    val ok = admitSource(f.initialBoolWatchers) &&
                        f.loadPbReason(state, target, budget, conflictLevel, pivotVar, pivotPos)
                    if (ok && forcedLit == Lit.NONE) {
                        touchedCutoff = true
                        recordCutoffBaseline(target, 1L)
                    }
                    ok
                }
            }
            is ClausePropagator -> admitSource(f.literals) && target.loadClause(f.literals)
            else -> false
        }
    }

    private fun booleanLiterals(literals: IntArray): Boolean =
        literals.all {
            budget.spend()
            Lit.variable(it) in 0 until state.problem.numBoolVars
        }

    private fun admitSource(literals: IntArray): Boolean = booleanLiterals(literals).also {
        if (!it) decline("non-boolean-source")
    }

    private fun bumpAll(a: PbAccumulator) {
        if (!a.isWide) {
            a.forEachCompactTerm { v, c ->
                budget.spend()
                if (c != 0L && state.litFalse(Lit.make(v, c > 0L)) && bumped.add(v)) bumpBoolVars.add(v)
            }
            return
        }
        a.forEachVar { v ->
            val c = a.coefOf(v)
            if (c != BIG_ZERO && state.litFalse(Lit.make(v, c > BIG_ZERO)) && bumped.add(v)) bumpBoolVars.add(v)
        }
    }

    override fun finalizeResult(currentLevel: Int): ConflictAnalyzer.AnalysisResult {
        if (failed) return ConflictAnalyzer.AnalysisResult.NotApplicable
        val top = state.bindingTop
        acc.substitute { v ->
            if (state.boolAssignedAt(v) && graph.levelOf(v) <= top) state.boolValueAt(v) else null
        }
        acc.saturate()
        if (!acc.hasSafeActivity()) {
            decline("materialization")
            return ConflictAnalyzer.AnalysisResult.NotApplicable
        }
        if (acc.isEmpty()) {
            return ConflictAnalyzer.AnalysisResult.Learned(
                emptyIntArray(),
                backjumpLevel = 0,
                lbd = 0,
                decisionLevels = emptyIntArray(),
                asserting = true,
            )
        }
        weakenFinal(currentLevel)
        val m = acc.materialize() ?: run {
            decline("materialization")
            return ConflictAnalyzer.AnalysisResult.NotApplicable
        }
        val levels = distinctLevels(m.literals, currentLevel)
        val compact = m.compactWeights
        val assertion = if (compact != null) {
            pbAssertionCompact(compact, m.literals, m.compactDegree, currentLevel)
        } else {
            pbAssertion(m.weights, m.literals, m.degree, currentLevel)
        }
        if (assertion == ASSERTION_ROOT_CONFLICT) {
            return ConflictAnalyzer.AnalysisResult.Learned(
                emptyIntArray(),
                backjumpLevel = 0,
                lbd = 0,
                decisionLevels = emptyIntArray(),
                asserting = true,
            )
        }
        // A non-asserting PB nogood would backtrack chronologically without learning, worse than the clause
        // resolvent's 1UIP clause.
        if (assertion < 0) {
            decline("non-asserting")
            return ConflictAnalyzer.AnalysisResult.NotApplicable
        }
        val backjump = assertion
        // A unit-weight, degree-1 constraint is a clause; emit it as one so it takes the clause storage paths.
        if (m.isUnitClause) {
            return ConflictAnalyzer.AnalysisResult.Learned(m.literals, backjump, levels.size, levels, asserting = true)
        }
        if (compact != null) {
            return ConflictAnalyzer.AnalysisResult.LearnedPb.compact(
                compact,
                m.literals,
                m.compactDegree,
                backjump,
                levels.size,
                levels,
                asserting = true,
            )
        }
        return ConflictAnalyzer.AnalysisResult.LearnedPb(
            m.weights,
            m.literals,
            m.degree,
            backjump,
            levels.size,
            levels,
            asserting = true,
        )
    }

    // Whether the current resolvent already forces a literal or conflicts at some level below [currentLevel].
    // Stopping as soon as this holds avoids over-resolving past an asserting cutting-planes row.
    internal fun isAsserting(currentLevel: Int): Boolean {
        if (failed) return false
        if (!acc.isWide) {
            val degree = acc.positiveDegreeCompactOrNull()
            if (degree != null) return isAssertingCompact(degree, currentLevel)
        }
        return isAssertingWide(currentLevel)
    }

    private fun isAssertingCompact(degree: Long, currentLevel: Int): Boolean {
        if (degree <= 0L) return false
        if (acc.isEmpty()) return true
        val top = state.bindingTop
        val quick = if (compactTrackingValid) subExactOrNull(compactTotalAbs - compactFalseBelow, degree) else null
        return when {
            quick != null && quick < 0L -> true
            quick != null && quick >= acc.maxAbsCompact() -> false
            else -> isAssertingCompactScan(degree, top, currentLevel)
        }
    }

    private fun isAssertingCompactScan(degree: Long, top: Int, currentLevel: Int): Boolean {
        val activeCount = acc.activeCount()
        budget.spend(work = activeCount.toLong())
        val reasons = state.booleanReasons
        var total = 0L
        var falseBelow = 0L
        var maxAbs = 0L
        var maxAboveTop = 0L
        var maxAtCurrent = 0L
        var overflow = false
        acc.forEachCompactTerm { v, c ->
            if (c == 0L || overflow) return@forEachCompactTerm
            val w = if (c < 0L) -c else c
            val nextTotal = addExactOrNull(total, w)
            if (nextTotal == null) {
                overflow = true
                return@forEachCompactTerm
            }
            total = nextTotal
            if (w > maxAbs) maxAbs = w
            val rawLvl = if (state.boolAssignedAt(v)) reasons.levelAt(v).coerceAtLeast(0) else currentLevel
            val lvl = if (rawLvl > currentLevel) currentLevel else rawLvl
            if (lvl > top && w > maxAboveTop) maxAboveTop = w
            if (lvl == currentLevel && w > maxAtCurrent) maxAtCurrent = w
            if (lvl < currentLevel && state.litFalse(Lit.make(v, c > 0L))) falseBelow += w
        }
        if (overflow) return isAssertingWide(currentLevel)
        acc.tightenCompactMaxAbs(maxAbs)
        compactTotalAbs = total
        compactFalseBelow = falseBelow
        compactTrackingValid = true
        val minSlack = subExactOrNull(total - falseBelow, degree) ?: return isAssertingWide(currentLevel)
        return when {
            minSlack < 0L || maxAtCurrent > minSlack -> true
            maxAboveTop <= minSlack -> false
            else -> isAssertingCompactBuckets(degree, total, top, currentLevel)
        }
    }

    private fun isAssertingCompactBuckets(degree: Long, total: Long, top: Int, currentLevel: Int): Boolean {
        val bucketSize = currentLevel + 1
        budget.spend(work = acc.activeCount().toLong() + bucketSize.toLong())
        ensureLevelBuckets(bucketSize)
        val reasons = state.booleanReasons
        acc.forEachCompactTerm { v, c ->
            if (c == 0L) return@forEachCompactTerm
            val w = if (c < 0L) -c else c
            val rawLvl = if (state.boolAssignedAt(v)) reasons.levelAt(v).coerceAtLeast(0) else currentLevel
            val lvl = if (rawLvl > currentLevel) currentLevel else rawLvl
            if (w > maxWeightAtLevel[lvl]) maxWeightAtLevel[lvl] = w
            if (state.litFalse(Lit.make(v, c > 0L))) falseWeightAtLevel[lvl] += w
        }
        var suffixMax = 0L
        for (lvl in currentLevel downTo 0) {
            val here = maxWeightAtLevel[lvl]
            maxWeightAtLevel[lvl] = suffixMax
            if (here > suffixMax) suffixMax = here
        }
        var available = total
        for (lvl in 0 until currentLevel) {
            available -= falseWeightAtLevel[lvl]
            if (lvl < top) continue
            val slack = available - degree
            if (slack < 0L || maxWeightAtLevel[lvl] > slack) return true
        }
        return false
    }

    private fun isAssertingWide(currentLevel: Int): Boolean {
        val degree = acc.positiveDegree()
        if (degree <= BIG_ZERO) return false
        if (acc.isEmpty()) return true
        val top = state.bindingTop
        val vars = IntArrayList(acc.activeCount())
        acc.forEachVar { vars.add(it) }
        val n = vars.size
        if (n == 0) return true
        val reasons = state.booleanReasons
        val weights = Array(n) { acc.coefOf(vars[it]).abs() }
        val levels = IntArray(n) {
            val v = vars[it]
            val rawLvl = if (state.boolAssignedAt(v)) reasons.levelAt(v).coerceAtLeast(0) else currentLevel
            if (rawLvl > currentLevel) currentLevel else rawLvl
        }
        val isFalse = BooleanArray(n) {
            val v = vars[it]
            state.litFalse(Lit.make(v, acc.isPositiveCoef(v)))
        }
        var total = BIG_ZERO
        var falseBelow = BIG_ZERO
        var maxAboveTop = BIG_ZERO
        var maxAtCurrent = BIG_ZERO
        for (i in 0 until n) {
            val w = weights[i]
            val lvl = levels[i]
            budget.scalar(total, w)
            total += w
            if (lvl > top && w > maxAboveTop) maxAboveTop = w
            if (lvl == currentLevel && w > maxAtCurrent) maxAtCurrent = w
            if (lvl < currentLevel && isFalse[i]) {
                budget.scalar(falseBelow, w)
                falseBelow += w
            }
        }
        budget.scalar(total, falseBelow)
        val availBelow = total - falseBelow
        budget.scalar(availBelow, degree)
        val minSlack = availBelow - degree
        return when {
            minSlack < BIG_ZERO || maxAtCurrent > minSlack -> true
            maxAboveTop <= minSlack -> false
            else -> isAssertingWideBuckets(weights, levels, isFalse, total, degree, top, currentLevel)
        }
    }

    @Suppress("LongParameterList")
    private fun isAssertingWideBuckets(
        weights: Array<BigInt>,
        levels: IntArray,
        isFalse: BooleanArray,
        total: BigInt,
        degree: BigInt,
        top: Int,
        currentLevel: Int,
    ): Boolean {
        val n = weights.size
        val order = argsortBy(n) { a, b ->
            val cmp = levels[a].compareTo(levels[b])
            if (cmp == 0) a.compareTo(b) else cmp
        }
        val suffix = Array(n + 1) { BIG_ZERO }
        for (i in n - 1 downTo 0) {
            suffix[i] = maxOf(suffix[i + 1], weights[order[i]])
        }
        var available = total
        var pos = 0
        var lvl = top
        while (lvl < currentLevel) {
            while (pos < n && levels[order[pos]] <= lvl) {
                budget.spend()
                val idx = order[pos++]
                if (isFalse[idx]) {
                    budget.scalar(available, weights[idx])
                    available -= weights[idx]
                }
            }
            budget.scalar(available, degree)
            val slack = available - degree
            if (slack < BIG_ZERO || suffix[pos] > slack) return true
            if (pos == n) break
            lvl = levels[order[pos]]
        }
        return false
    }

    private fun ensureLevelBuckets(bucketSize: Int) {
        if (falseWeightAtLevel.size < bucketSize) {
            val next = maxOf(bucketSize, falseWeightAtLevel.size * 2, 32)
            falseWeightAtLevel = LongArray(next)
            maxWeightAtLevel = LongArray(next)
            maxFalseWeightAtLevel = LongArray(next)
        } else {
            falseWeightAtLevel.fill(0L, 0, bucketSize)
            maxWeightAtLevel.fill(0L, 0, bucketSize)
        }
    }

    private fun recordCutoffBaseline(source: PbAccumulator, scale: Long) {
        if (!source.isWide) {
            val total = source.totalAbsWeightCompactOrNull()
            val degree = source.positiveDegreeCompactOrNull()
            if (total != null && degree != null) {
                val lim = subExactOrNull(total, degree)
                val scaled = if (lim != null) mulExactOrNull(lim, scale) else null
                if (scaled != null) {
                    if (!hasCutoffBaseline) {
                        hasCutoffBaseline = true
                        compactCutoffBaseline = scaled
                    } else if (wideCutoffBaseline != null) {
                        val b = bigIntOf(scaled)
                        if (b < wideCutoffBaseline!!) {
                            wideCutoffBaseline = null
                            compactCutoffBaseline = scaled
                        }
                    } else if (scaled < compactCutoffBaseline) {
                        compactCutoffBaseline = scaled
                    }
                    return
                }
            }
        }
        recordCutoffBaselineWide(source, bigIntOf(scale))
    }

    private fun recordCutoffBaselineWide(source: PbAccumulator, scale: BigInt) {
        val total = source.totalAbsWeight()
        val degree = source.positiveDegree()
        budget.scalar(total, degree)
        val lim = total - degree
        budget.scalar(lim, scale)
        val scaled = lim * scale
        if (!hasCutoffBaseline) {
            hasCutoffBaseline = true
            wideCutoffBaseline = scaled
            return
        }
        val current = wideCutoffBaseline ?: bigIntOf(compactCutoffBaseline)
        if (scaled < current) {
            wideCutoffBaseline = scaled
        }
    }

    private fun weakenFinal(currentLevel: Int) {
        if (!acc.isWide) {
            val degree = acc.positiveDegreeCompactOrNull()
            val total = acc.totalAbsWeightCompactOrNull()
            if (degree != null && total != null) {
                weakenFinalCompact(degree, total, currentLevel)
                return
            }
        }
        weakenFinalWide(currentLevel)
    }

    // Weakens falsified lower-level excess terms (preserving assertion at <= backjumpLevel) and, when a cutoff
    // participated without tightening its slack limit, weakens excess non-falsified terms so dense objectives do
    // not inflate learned PB rows or saturate the watch-posting cap.
    private fun weakenFinalCompact(initialDegree: Long, initialTotal: Long, currentLevel: Int) {
        val bucketSize = currentLevel + 1
        val activeCount = acc.activeCount()
        budget.spend(work = activeCount.toLong() + bucketSize.toLong())
        if (falseWeightAtLevel.size < bucketSize) {
            val next = maxOf(bucketSize, falseWeightAtLevel.size * 2, 32)
            falseWeightAtLevel = LongArray(next)
            maxWeightAtLevel = LongArray(next)
            maxFalseWeightAtLevel = LongArray(next)
        } else {
            falseWeightAtLevel.fill(0L, 0, bucketSize)
            maxWeightAtLevel.fill(0L, 0, bucketSize)
            maxFalseWeightAtLevel.fill(0L, 0, bucketSize)
        }
        val reasons = state.booleanReasons
        var falseSum = 0L
        acc.forEachCompactTerm { v, c ->
            if (c == 0L) return@forEachCompactTerm
            val w = if (c < 0L) -c else c
            val lit = Lit.make(v, c > 0L)
            val rawLvl = if (state.boolAssignedAt(v)) reasons.levelAt(v).coerceAtLeast(0) else currentLevel
            val lvl = if (rawLvl > currentLevel) currentLevel else rawLvl
            if (w > maxWeightAtLevel[lvl]) maxWeightAtLevel[lvl] = w
            if (state.litFalse(lit)) {
                falseWeightAtLevel[lvl] += w
                falseSum += w
                if (w > maxFalseWeightAtLevel[lvl]) maxFalseWeightAtLevel[lvl] = w
            }
        }
        var suffixMax = 0L
        var suffixFalseMax = 0L
        for (lvl in currentLevel downTo 0) {
            val here = maxWeightAtLevel[lvl]
            maxWeightAtLevel[lvl] = suffixMax
            if (here > suffixMax) suffixMax = here
            val hereFalse = maxFalseWeightAtLevel[lvl]
            maxFalseWeightAtLevel[lvl] = suffixFalseMax
            if (hereFalse > suffixFalseMax) suffixFalseMax = hereFalse
        }
        var available = initialTotal
        var backjump = -1
        var bjSlack = 0L
        var bjMaxWeight = 0L
        for (lvl in 0 until currentLevel) {
            available -= falseWeightAtLevel[lvl]
            val slack = available - initialDegree
            if (slack >= 0L && maxWeightAtLevel[lvl] > slack) {
                backjump = lvl
                bjSlack = slack
                bjMaxWeight = maxWeightAtLevel[lvl]
                break
            }
        }
        if (backjump < 0) return
        var protectedNonFalseVar = -1
        var protectedWeight = 0L
        if (maxFalseWeightAtLevel[backjump] <= bjSlack) {
            acc.forEachCompactTerm { v, c ->
                if (protectedNonFalseVar >= 0 || c == 0L) return@forEachCompactTerm
                val w = if (c < 0L) -c else c
                if (w != bjMaxWeight) return@forEachCompactTerm
                val lit = Lit.make(v, c > 0L)
                if (state.litFalse(lit)) return@forEachCompactTerm
                val rawLvl = if (state.boolAssignedAt(v)) reasons.levelAt(v).coerceAtLeast(0) else currentLevel
                if (rawLvl > backjump) {
                    protectedNonFalseVar = v
                    protectedWeight = w
                }
            }
        }
        var degree = initialDegree
        var total = initialTotal
        var deficit = degree - (total - falseSum)
        val assertingWeight = if (maxFalseWeightAtLevel[backjump] > bjSlack) {
            maxFalseWeightAtLevel[backjump]
        } else {
            bjMaxWeight
        }
        val assertionExcess = assertingWeight - 1L - bjSlack
        val maxFalseDrop = if (deficit > 0L) {
            minOf(assertionExcess, deficit - 1L)
        } else {
            minOf(assertionExcess, degree - 1L)
        }
        if (maxFalseDrop > 0L) {
            candVars.clear()
            ensureCandWeightCapacity(activeCount)
            var count = 0
            acc.forEachCompactTerm { v, c ->
                if (c == 0L) return@forEachCompactTerm
                val lit = Lit.make(v, c > 0L)
                if (!state.litFalse(lit)) return@forEachCompactTerm
                if (reasons.levelAt(v) > backjump) return@forEachCompactTerm
                val w = if (c < 0L) -c else c
                if (w <= maxFalseDrop) {
                    candVars.add(v)
                    candWeights[count++] = w
                }
            }
            if (count > 0) {
                val order = if (count > 1) {
                    argsortBy(count) { a, b -> candWeights[a].compareTo(candWeights[b]) }
                } else null
                var remaining = maxFalseDrop
                var changed = false
                for (i in 0 until count) {
                    val idx = order?.get(i) ?: i
                    val w = candWeights[idx]
                    if (w > remaining) break
                    remaining -= w
                    degree -= w
                    total -= w
                    falseSum -= w
                    deficit -= w
                    acc.weakenVar(candVars[idx])
                    changed = true
                    if (acc.isWide) return
                }
                if (changed) acc.compactActiveZeroes()
            }
        }
        if (!touchedCutoff || deficit <= 0L) return
        val currentLimit = total - degree
        val didLimitShrink = hasCutoffBaseline &&
            (wideCutoffBaseline?.let { bigIntOf(currentLimit) < it } ?: (currentLimit < compactCutoffBaseline))
        if (didLimitShrink) return
        var maxFalseWeight = 0L
        var minFalseWeight = Long.MAX_VALUE
        acc.forEachCompactTerm { v, c ->
            if (c == 0L) return@forEachCompactTerm
            if (!state.litFalse(Lit.make(v, c > 0L))) return@forEachCompactTerm
            val w = if (c < 0L) -c else c
            if (w > maxFalseWeight) maxFalseWeight = w
            if (w < minFalseWeight) minFalseWeight = w
        }
        if (minFalseWeight == Long.MAX_VALUE) minFalseWeight = 0L
        val keepMinDegree = maxOf(maxFalseWeight, protectedWeight)
        if (keepMinDegree <= deficit) {
            var changed = false
            acc.forEachCompactTerm { v, c ->
                if (c == 0L || v == protectedNonFalseVar) return@forEachCompactTerm
                if (!state.litFalse(Lit.make(v, c > 0L))) {
                    acc.weakenVar(v)
                    changed = true
                    if (acc.isWide) return
                }
            }
            if (changed) acc.compactActiveZeroes()
            return
        }
        candVars.clear()
        candPrio.clear()
        ensureCandWeightCapacity(acc.activeCount())
        var count = 0
        acc.forEachCompactTerm { v, c ->
            if (c == 0L || v == protectedNonFalseVar) return@forEachCompactTerm
            val lit = Lit.make(v, c > 0L)
            if (state.litFalse(lit)) return@forEachCompactTerm
            val w = if (c < 0L) -c else c
            val assigned = state.boolAssignedAt(v)
            val prio = when {
                assigned && reasons.levelAt(v) <= backjump -> 0
                w < minFalseWeight -> if (assigned) 1 else 2
                assigned -> 3
                else -> 4
            }
            candVars.add(v)
            candPrio.add(prio)
            candWeights[count++] = w
        }
        if (count == 0) return
        val order = if (count > 1) {
            argsortBy(count) { a, b ->
                val pCmp = candPrio[a].compareTo(candPrio[b])
                if (pCmp != 0) pCmp else candWeights[a].compareTo(candWeights[b])
            }
        } else null
        val halfMinFalse = minFalseWeight / 2L
        val excessFloor = maxOf(falseSum, keepMinDegree)
        var changed = false
        for (i in 0 until count) {
            val idx = order?.get(i) ?: i
            val prio = candPrio[idx]
            val w = candWeights[idx]
            val floorDegree = if (prio <= 2) keepMinDegree else excessFloor
            val dropBelowFloor = prio == 0 || (prio <= 2 && deficit <= w && w <= halfMinFalse)
            if (dropBelowFloor || degree - w >= floorDegree) {
                degree -= w
                acc.weakenVar(candVars[idx])
                changed = true
                if (acc.isWide) return
            }
        }
        if (changed) acc.compactActiveZeroes()
    }

    private fun weakenFinalWide(currentLevel: Int) {
        val vars = IntArrayList(acc.activeCount())
        acc.forEachVar { vars.add(it) }
        val n = vars.size
        if (n == 0) return
        val weights = Array(n) { acc.coefOf(vars[it]).abs() }
        val isFalse = BooleanArray(n) {
            val v = vars[it]
            state.litFalse(Lit.make(v, acc.isPositiveCoef(v)))
        }
        val reasons = state.booleanReasons
        val levels = IntArray(n) {
            val v = vars[it]
            if (state.boolAssignedAt(v)) reasons.levelAt(v).coerceAtLeast(0) else currentLevel
        }
        val order = argsortBy(n) { a, b ->
            val cmp = levels[a].compareTo(levels[b])
            if (cmp == 0) a.compareTo(b) else cmp
        }
        val suffixMax = Array(n + 1) { BIG_ZERO }
        val suffixFalseMax = Array(n + 1) { BIG_ZERO }
        var total = BIG_ZERO
        var falseSum = BIG_ZERO
        for (i in n - 1 downTo 0) {
            val idx = order[i]
            val w = weights[idx]
            budget.scalar(total, w)
            total += w
            if (isFalse[idx]) {
                budget.scalar(falseSum, w)
                falseSum += w
            }
            suffixMax[i] = maxOf(suffixMax[i + 1], w)
            suffixFalseMax[i] = if (isFalse[idx]) maxOf(suffixFalseMax[i + 1], w) else suffixFalseMax[i + 1]
        }
        var degree = acc.positiveDegree()
        var available = total
        var position = 0
        var lvl = 0
        var backjump = -1
        var bjSlack = BIG_ZERO
        var bjMaxWeight = BIG_ZERO
        var bjMaxFalseWeight = BIG_ZERO
        while (lvl < currentLevel) {
            while (position < n && levels[order[position]] <= lvl) {
                val idx = order[position++]
                if (isFalse[idx]) {
                    budget.scalar(available, weights[idx])
                    available -= weights[idx]
                }
            }
            budget.scalar(available, degree)
            val slack = available - degree
            if (slack >= BIG_ZERO && suffixMax[position] > slack) {
                backjump = lvl
                bjSlack = slack
                bjMaxWeight = suffixMax[position]
                bjMaxFalseWeight = suffixFalseMax[position]
                break
            }
            if (position == n) break
            lvl = levels[order[position]]
        }
        if (backjump < 0) return
        var protectedNonFalseVar = -1
        var protectedWeight = BIG_ZERO
        if (bjMaxFalseWeight <= bjSlack) {
            for (i in 0 until n) {
                if (!isFalse[i] && levels[i] > backjump && weights[i] == bjMaxWeight) {
                    protectedNonFalseVar = vars[i]
                    protectedWeight = weights[i]
                    break
                }
            }
        }
        val dropped = BooleanArray(n)
        var deficit = degree - (total - falseSum)
        val assertingWeight = if (bjMaxFalseWeight > bjSlack) bjMaxFalseWeight else bjMaxWeight
        val assertionExcess = assertingWeight - BIG_ONE - bjSlack
        val maxFalseDrop = if (deficit > BIG_ZERO) {
            minOf(assertionExcess, deficit - BIG_ONE)
        } else {
            minOf(assertionExcess, degree - BIG_ONE)
        }
        if (maxFalseDrop > BIG_ZERO) {
            val fIdx = IntArrayList()
            for (i in 0 until n) {
                if (isFalse[i] && levels[i] <= backjump && weights[i] <= maxFalseDrop) fIdx.add(i)
            }
            if (fIdx.size > 0) {
                val fOrder = if (fIdx.size > 1) {
                    argsortBy(fIdx.size) { a, b -> weights[fIdx[a]].compareTo(weights[fIdx[b]]) }
                } else null
                var remaining = maxFalseDrop
                for (k in 0 until fIdx.size) {
                    val i = fIdx[fOrder?.get(k) ?: k]
                    val w = weights[i]
                    if (w > remaining) break
                    remaining -= w
                    degree -= w
                    total -= w
                    falseSum -= w
                    deficit -= w
                    dropped[i] = true
                    acc.weakenVar(vars[i])
                }
            }
        }
        if (!touchedCutoff || deficit <= BIG_ZERO) return
        val currentLimit = total - degree
        val baseline = if (hasCutoffBaseline) wideCutoffBaseline ?: bigIntOf(compactCutoffBaseline) else null
        if (baseline != null && currentLimit < baseline) return
        var maxFalseWeight = BIG_ZERO
        var minFalseWeight: BigInt? = null
        for (i in 0 until n) {
            if (!isFalse[i] || dropped[i]) continue
            val w = weights[i]
            if (w > maxFalseWeight) maxFalseWeight = w
            if (minFalseWeight == null || w < minFalseWeight) minFalseWeight = w
        }
        val minF = minFalseWeight ?: BIG_ZERO
        val keepMinDegree = maxOf(maxFalseWeight, protectedWeight)
        if (keepMinDegree <= deficit) {
            for (i in 0 until n) {
                if (!isFalse[i] && vars[i] != protectedNonFalseVar) acc.weakenVar(vars[i])
            }
            return
        }
        val nfIdx = IntArrayList()
        val nfPrio = IntArrayList()
        for (i in 0 until n) {
            if (isFalse[i] || vars[i] == protectedNonFalseVar) continue
            val assigned = state.boolAssignedAt(vars[i])
            val prio = when {
                assigned && levels[i] <= backjump -> 0
                weights[i] < minF -> if (assigned) 1 else 2
                assigned -> 3
                else -> 4
            }
            nfIdx.add(i)
            nfPrio.add(prio)
        }
        if (nfIdx.size == 0) return
        val nfOrder = if (nfIdx.size > 1) {
            argsortBy(nfIdx.size) { a, b ->
                val pCmp = nfPrio[a].compareTo(nfPrio[b])
                if (pCmp != 0) pCmp else weights[nfIdx[a]].compareTo(weights[nfIdx[b]])
            }
        } else null
        val excessFloor = maxOf(falseSum, keepMinDegree)
        for (k in 0 until nfIdx.size) {
            val pos = nfOrder?.get(k) ?: k
            val i = nfIdx[pos]
            val w = weights[i]
            val floorDegree = if (nfPrio[pos] <= 2) keepMinDegree else excessFloor
            val dropBelowFloor = nfPrio[pos] == 0 || (nfPrio[pos] <= 2 && deficit <= w && w + w <= minF)
            if (dropBelowFloor || degree - w >= floorDegree) {
                degree -= w
                acc.weakenVar(vars[i])
            }
        }
    }

    private fun ensureCandWeightCapacity(needed: Int) {
        if (candWeights.size < needed) candWeights = LongArray(maxOf(needed, candWeights.size * 2, 32))
    }

    private fun distinctLevels(literals: IntArray, maxLevel: Int): IntArray {
        val cap = maxOf(maxLevel + 1, 1)
        if (levelStamp.size < cap) levelStamp = IntArray(maxOf(cap, levelStamp.size * 2))
        if (++levelEpoch == 0) {
            levelStamp.fill(0)
            levelEpoch = 1
        }
        val epoch = levelEpoch
        levelScratch.clear()
        for (lit in literals) {
            budget.spend()
            val lvl = graph.levelOf(Lit.variable(lit))
            if (lvl > 0) {
                if (lvl >= levelStamp.size) levelStamp = levelStamp.copyOf(maxOf(lvl + 1, levelStamp.size * 2))
                if (levelStamp[lvl] != epoch) {
                    levelStamp[lvl] = epoch
                    levelScratch.add(lvl)
                }
            }
        }
        val out = levelScratch.toIntArray()
        budget.spend(work = out.size.toLong() * (Int.SIZE_BITS - out.size.countLeadingZeroBits()))
        out.sort()
        return out
    }

    private fun pbAssertionCompact(
        weights: LongArray,
        literals: IntArray,
        degree: Long,
        currentLevel: Int,
    ): Int {
        val n = literals.size
        val bucketSize = currentLevel + 1
        budget.spend(work = n.toLong() + bucketSize.toLong())
        ensureLevelBuckets(bucketSize)
        val reasons = state.booleanReasons
        var available = 0L
        for (i in 0 until n) {
            val lit = literals[i]
            val v = Lit.variable(lit)
            val w = weights[i]
            available += w
            val rawLvl = if (state.boolAssignedAt(v)) reasons.levelAt(v).coerceAtLeast(0) else currentLevel
            val lvl = if (rawLvl > currentLevel) currentLevel else rawLvl
            if (w > maxWeightAtLevel[lvl]) maxWeightAtLevel[lvl] = w
            if (state.litFalse(lit)) falseWeightAtLevel[lvl] += w
        }
        // Suffix max strictly above each level: `maxWeightAtLevel[L]` becomes `max_{lvl > L} maxWeightAtLevel[lvl]`.
        var suffixMax = 0L
        for (lvl in currentLevel downTo 0) {
            val here = maxWeightAtLevel[lvl]
            maxWeightAtLevel[lvl] = suffixMax
            if (here > suffixMax) suffixMax = here
        }
        for (lvl in 0 until currentLevel) {
            available -= falseWeightAtLevel[lvl]
            val slack = available - degree
            if (slack < 0L) return if (lvl == 0) ASSERTION_ROOT_CONFLICT else lvl
            if (maxWeightAtLevel[lvl] > slack) return lvl
        }
        return ASSERTION_NONE
    }

    // The smallest level `L` below the conflict level at which the constraint either forces a literal or is already
    // conflicting once the trail is popped to `L` (with `ASSERTION_ROOT_CONFLICT` when conflicting at level 0).
    // For a clause this is the second-highest level.
    private fun pbAssertion(
        weights: Array<BigInt>,
        literals: IntArray,
        degree: BigInt,
        currentLevel: Int,
    ): Int {
        budget.spend(bytes = literals.size.toLong() * 48 + 8)
        val reasons = state.booleanReasons
        val levels = IntArray(literals.size) { index ->
            budget.spend()
            val variable = Lit.variable(literals[index])
            if (state.boolAssignedAt(variable)) reasons.levelAt(variable).coerceAtLeast(0) else currentLevel
        }
        val order = argsortBy(literals.size) { left, right ->
            val level = levels[left].compareTo(levels[right])
            if (level == 0) left.compareTo(right) else level
        }
        val suffix = Array(weights.size + 1) { BIG_ZERO }
        var available = BIG_ZERO
        for (index in order.indices.reversed()) {
            budget.scalar(available, weights[order[index]])
            available += weights[order[index]]
            suffix[index] = maxOf(suffix[index + 1], weights[order[index]])
        }
        var position = 0
        var level = 0
        while (level < currentLevel) {
            while (position < order.size && levels[order[position]] <= level) {
                budget.spend()
                val index = order[position++]
                if (state.litFalse(literals[index])) {
                    budget.scalar(available, weights[index])
                    available -= weights[index]
                }
            }
            budget.scalar(available, degree)
            val slack = available - degree
            if (slack < BIG_ZERO) return if (level == 0) ASSERTION_ROOT_CONFLICT else level
            if (suffix[position] > slack) return level
            if (position == order.size) break
            level = levels[order[position]]
        }
        return ASSERTION_NONE
    }

    internal companion object {
        private const val ASSERTION_NONE = -1
        private const val ASSERTION_ROOT_CONFLICT = -2
        private const val LOAD_FAILED = 0
        private const val LOAD_CLAUSE = 1
        private const val LOAD_PB_ROW = 2
        private const val LOAD_CUTOFF_ROW = 3
        private const val LOAD_CUTOFF_PB_ROW = 4

        // The row branches of `loadFactor`: a factor it loads with coefficients rather than as a clause. Only such
        // a factor lets cutting-planes resolution derive something a clause resolvent cannot.
        fun loadsAsRow(problem: Problem, source: Factor, propagator: Propagator): Boolean {
            val literals = when (propagator) {
                is ReifiedPseudoBooleanPropagator -> propagator.literals
                is ExactPseudoBooleanPropagator -> propagator.literals
                is LearnedExactPbPropagator -> propagator.literals
                IndexedPseudoBooleanPropagator -> (source as PseudoBoolean).literals
                is PseudoBooleanPropagator -> propagator.literals
                is CardinalityPropagator -> propagator.literals
                else -> return false
            }
            return literals.all { Lit.variable(it) < problem.numBoolVars }
        }
    }
}
