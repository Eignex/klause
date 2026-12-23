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
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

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
    private var seeded = false
    private var pendingPivot = -1
    private var levelStamp = IntArray(0)
    private var levelEpoch = 0
    private var falseWeightAtLevel = LongArray(0)
    private var maxWeightAtLevel = LongArray(0)
    private val levelScratch = IntArrayList()

    init {
        acc.onCoefChanged = ::onAccChanged
        acc.onCompactCoefChanged = ::onAccCompactChanged
        acc.onCleared = { currentLevelCount = 0 }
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
        if (resolvedVars.contains(v)) return
        if (graph.levelOf(v) != conflictLevel) return
        val wasLive = oldCoef != 0L && state.litFalse(Lit.make(v, oldCoef > 0L))
        val nowLive = newCoef != 0L && state.litFalse(Lit.make(v, newCoef > 0L))
        if (wasLive != nowLive) {
            if (nowLive) currentLevelCount++ else currentLevelCount--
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
            if (cutoff != null && cutoff.loadArithmeticReason(acc, budget)) return true
            return !failed && !state.cutoffReasonDeclined && reasonLits != null && acc.loadClause(reasonLits)
        }
        if (seedNativePbRow >= 0) {
            val pbs = state.nativeEngine?.pbRows
            if (pbs != null && pbs.loadArithmeticReason(seedNativePbRow, acc, budget)) return true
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
        if (loadedRow == LOAD_PB_ROW) {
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
                return LOAD_PB_ROW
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
            if (cutoff != null && cutoff.loadArithmeticReason(reason, budget) && reason.isNonZero(pivot)) {
                return LOAD_PB_ROW
            }
            if (failed) return LOAD_FAILED
        } else if (loadFactor(forcingFid, reason, forced) && reason.isNonZero(pivot)) {
            val isClause = forcingFid in 0 until state.totalFactorCount &&
                state.factorAt(forcingFid) is ClausePropagator
            return if (isClause) LOAD_CLAUSE else LOAD_PB_ROW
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
                else -> admitSource(f.initialBoolWatchers) && f.loadPbReason(target, budget)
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
        if (top > 0) {
            acc.substitute { v ->
                if (state.boolAssignedAt(v) && graph.levelOf(v) <= top) state.boolValueAt(v) else null
            }
        }
        val m = acc.materialize() ?: run {
            decline("materialization")
            return ConflictAnalyzer.AnalysisResult.NotApplicable
        }
        val levels = distinctLevels(m.literals, currentLevel)
        val compact = m.compactWeights
        val (backjump, asserting) = if (compact != null) {
            pbAssertionCompact(compact, m.literals, m.compactDegree, currentLevel)
        } else {
            pbAssertion(m.weights, m.literals, m.degree, currentLevel)
        }
        // A non-asserting PB nogood would backtrack chronologically without learning, worse than the clause
        // resolvent's 1UIP clause.
        if (!asserting) {
            decline("non-asserting")
            return ConflictAnalyzer.AnalysisResult.NotApplicable
        }
        // A unit-weight, degree-1 constraint is a clause; emit it as one so it takes the clause storage paths.
        if (m.isUnitClause) {
            return ConflictAnalyzer.AnalysisResult.Learned(m.literals, backjump, levels.size, levels, asserting)
        }
        if (compact != null) {
            return ConflictAnalyzer.AnalysisResult.LearnedPb.compact(
                compact,
                m.literals,
                m.compactDegree,
                backjump,
                levels.size,
                levels,
                asserting,
            )
        }
        return ConflictAnalyzer.AnalysisResult.LearnedPb(
            m.weights,
            m.literals,
            m.degree,
            backjump,
            levels.size,
            levels,
            asserting,
        )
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
    ): Pair<Int, Boolean> {
        val n = literals.size
        val bucketSize = currentLevel + 1
        budget.spend(work = n.toLong() + bucketSize.toLong())
        if (falseWeightAtLevel.size < bucketSize) {
            val next = maxOf(bucketSize, falseWeightAtLevel.size * 2, 32)
            falseWeightAtLevel = LongArray(next)
            maxWeightAtLevel = LongArray(next)
        } else {
            falseWeightAtLevel.fill(0L, 0, bucketSize)
            maxWeightAtLevel.fill(0L, 0, bucketSize)
        }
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
            if (slack >= 0L && maxWeightAtLevel[lvl] > slack) return lvl to true
        }
        return 0 to false
    }

    // The smallest level `L` below the conflict level at which the constraint is non-conflicting and forces a
    // literal once the trail is popped to `L`, which prunes the most search while staying asserting. For a
    // clause this is the second-highest level.
    private fun pbAssertion(
        weights: Array<BigInt>,
        literals: IntArray,
        degree: BigInt,
        currentLevel: Int,
    ): Pair<Int, Boolean> {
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
            if (slack >= BIG_ZERO && suffix[position] > slack) return level to true
            if (position == order.size) break
            level = levels[order[position]]
        }
        return 0 to false
    }

    internal companion object {
        private const val LOAD_FAILED = 0
        private const val LOAD_CLAUSE = 1
        private const val LOAD_PB_ROW = 2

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
