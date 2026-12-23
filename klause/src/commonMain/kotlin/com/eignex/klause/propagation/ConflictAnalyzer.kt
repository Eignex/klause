package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.ReifiedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.CardinalityPropagator
import com.eignex.klause.factor.bool.ExactPseudoBooleanPropagator
import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanPropagator
import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

// First-UIP conflict analysis (J. P. Marques-Silva, K. A. Sakallah, "GRASP: A Search Algorithm for Propositional
// Satisfiability", IEEE Trans. Computers 48(5), 1999, https://doi.org/10.1109/12.769433). This driver owns the
// implication-graph walk and pivot selection along the pin trail; a `ConflictResolvent` owns folding reasons
// into the nogood. The graph spans Boolean variables and order literals uniformly, so non-clause forces are
// resolved through rather than treated as leaves; a variable with null antecedents is a decision, assumption
// or root fact.
internal class ConflictAnalyzer internal constructor(private val state: PropagationState) : ReasonGraph {

    private val booleanReasons = state.booleanReasons

    // The sound fallback when PB resolution cannot proceed.
    private val clauseResolvent = ClauseResolvent(state, this)

    private val pbResolvent: PbConflictResolvent? =
        if (state.pbLearning && state.problem.numBoolVars > 0) PbConflictResolvent(state, this) else null

    // Its bump sets feed VSIDS.
    private var lastResolvent: ConflictResolvent = clauseResolvent

    private var universe = 0

    // Memo of atomLevelForConflict for atoms without a stored level, which recur across reasons. The path is
    // frozen during an analysis; the epoch invalidates the memo per analysis.
    private var atomLevelMemo = emptyIntArray()
    private var atomLevelStamp = emptyIntArray()
    private var atomLevelEpoch = 0

    // Valid only after a Learned result.
    fun lastBumpBoolVars(): IntArrayList = lastResolvent.bumpBoolVars

    fun lastBumpIntVars(): IntArrayList = lastResolvent.bumpIntVars

    override fun universeSize(): Int = universe

    sealed interface AnalysisResult {
        sealed interface LearnedConstraint : AnalysisResult {
            val backjumpLevel: Int

            val lbd: Int

            val decisionLevels: IntArray

            val asserting: Boolean

            // Integer rows expose no endpoint disjunction.
            val guardLiterals: IntArray

            val isContradiction: Boolean get() = this is Learned && literals.isEmpty()
        }

        data class Learned(
            val literals: IntArray,
            override val backjumpLevel: Int,
            override val lbd: Int,
            // Projects a conflict onto the participating assumption levels for core extraction.
            override val decisionLevels: IntArray,
            // False when the conflict rests on several literals at the conflict level; the engine then
            // backtracks chronologically instead of asserting a non-unit clause.
            override val asserting: Boolean = true,
        ) : LearnedConstraint {
            override val guardLiterals: IntArray get() = literals
            override fun equals(other: Any?): Boolean = other is Learned &&
                literals.contentEquals(other.literals) &&
                backjumpLevel == other.backjumpLevel &&
                lbd == other.lbd &&
                decisionLevels.contentEquals(other.decisionLevels)
            override fun hashCode(): Int = 31 * (31 * (31 * literals.contentHashCode() + backjumpLevel) + lbd) +
                decisionLevels.contentHashCode()
            override fun toString(): String =
                "Learned(literals=${literals.toList()}, backjumpLevel=$backjumpLevel, lbd=$lbd, " +
                    "levels=${decisionLevels.toList()})"
        }

        // Cutting-planes result, stronger than any single clause the same conflict could yield.
        class LearnedPb private constructor(
            private val exactWeights: Array<com.eignex.util.numbers.BigInt>?,
            val literals: IntArray,
            private val exactDegree: com.eignex.util.numbers.BigInt?,
            override val backjumpLevel: Int,
            override val lbd: Int,
            override val decisionLevels: IntArray,
            override val asserting: Boolean = true,
            val fallbackClause: Learned? = null,
            val compactWeights: LongArray? = null,
            val compactDegree: Long = 0L,
        ) : LearnedConstraint {
            constructor(
                weights: Array<com.eignex.util.numbers.BigInt>,
                literals: IntArray,
                degree: com.eignex.util.numbers.BigInt,
                backjumpLevel: Int,
                lbd: Int,
                decisionLevels: IntArray,
                asserting: Boolean = true,
                fallbackClause: Learned? = null,
            ) : this(weights, literals, degree, backjumpLevel, lbd, decisionLevels, asserting, fallbackClause, null, 0L)

            private var cachedWeights: Array<com.eignex.util.numbers.BigInt>? = exactWeights
            private var cachedDegree: com.eignex.util.numbers.BigInt? = exactDegree

            val weights: Array<com.eignex.util.numbers.BigInt>
                get() = cachedWeights ?: Array(compactWeights!!.size) {
                    com.eignex.util.numbers.bigIntOf(compactWeights[it])
                }.also { cachedWeights = it }

            val degree: com.eignex.util.numbers.BigInt
                get() = cachedDegree ?: com.eignex.util.numbers.bigIntOf(compactDegree).also { cachedDegree = it }

            fun copy(fallbackClause: Learned? = this.fallbackClause): LearnedPb = LearnedPb(
                exactWeights, literals, exactDegree, backjumpLevel, lbd, decisionLevels, asserting, fallbackClause,
                compactWeights, compactDegree,
            )

            override val guardLiterals: IntArray get() = literals
            override fun equals(other: Any?): Boolean = other is LearnedPb &&
                weights.contentEquals(other.weights) &&
                literals.contentEquals(other.literals) &&
                degree == other.degree &&
                backjumpLevel == other.backjumpLevel
            override fun hashCode(): Int =
                31 * (31 * (31 * weights.contentHashCode() + literals.contentHashCode()) + degree.hashCode()) +
                    backjumpLevel
            override fun toString(): String =
                "LearnedPb(Σw·ℓ≥$degree, lits=${literals.toList()}, weights=${weights.toList()}, " +
                    "backjumpLevel=$backjumpLevel, lbd=$lbd)"

            internal companion object {
                fun compact(
                    weights: LongArray,
                    literals: IntArray,
                    degree: Long,
                    backjumpLevel: Int,
                    lbd: Int,
                    decisionLevels: IntArray,
                    asserting: Boolean = true,
                    fallbackClause: Learned? = null,
                ): LearnedPb = LearnedPb(
                    null, literals, null, backjumpLevel, lbd, decisionLevels, asserting, fallbackClause,
                    weights, degree,
                )
            }
        }

        class LearnedIntegerRow(
            val row: IntegerConflictRow,
            override val backjumpLevel: Int,
            override val lbd: Int,
            override val decisionLevels: IntArray,
            val fallbackClause: Learned,
        ) : LearnedConstraint {
            override val asserting: Boolean = true
            override val guardLiterals: IntArray = emptyIntArray()
        }

        data object NotApplicable : AnalysisResult
    }

    // The conflict level is the deepest level among the seed reason's literals, not `state.currentLevel`: that is
    // set over all of the failing factor's variables and can name a level no reason literal sits at, leaving 1UIP
    // without a pivot. Levelling is max-antecedent based, so nothing resolved in sits above it.
    fun analyze(conflictFactorId: Int): AnalysisResult = analyze(conflictFactorId, integerProbe = false)

    fun analyze(conflictFactorId: Int, integerProbe: Boolean): AnalysisResult = boundedAnalysis {
        beginAnalysis()
        val factor = state.factorAt(conflictFactorId)
        state.arithmeticLearningTrace?.seedEndpoints(state.factorIntVars(conflictFactorId), state)
        val seedReason = factor.conflictReason(state, conflictFactorId)
            ?: return@boundedAnalysis AnalysisResult.NotApplicable
        if (state.hasIntegerArithmeticSource(conflictFactorId)) state.analysisArithmeticSeeds++
        else state.analysisFactorSeeds++
        return@boundedAnalysis analyzeFromSeed(seedReason, conflictLevelOf(seedReason),
            seedFactorId = conflictFactorId, integerProbe = integerProbe)
    }

    // Seeds from an external clause whose literals are all false, such as an LP Farkas certificate over bound
    // atoms.
    fun analyzeConflictClause(conflictClause: IntArray): AnalysisResult = boundedAnalysis {
        beginAnalysis()
        state.analysisClauseSeeds++
        return@boundedAnalysis analyzeFromSeed(conflictClause, conflictLevelOf(conflictClause))
    }

    // Seeds directly from the native objective cutoff without materializing its clausal reason unless PB declines.
    fun analyzeNativeCutoffConflict(): AnalysisResult = boundedAnalysis {
        beginAnalysis()
        state.analysisClauseSeeds++
        val cutoff = checkNotNull(state.nativeEngine?.objectiveCutoff)
        val level = cutoff.conflictLevel()
        return@boundedAnalysis analyzeFromSeed(
            seedReason = null,
            currentLevel = level,
            seedNativeCutoff = true,
            lazySeedClause = cutoff::conflictClause,
        )
    }

    // Seeds directly from a native learned PB row without materializing its clausal reason unless PB declines.
    fun analyzeNativePbConflict(rowId: Int): AnalysisResult = boundedAnalysis {
        beginAnalysis()
        state.analysisFactorSeeds++
        val pbs = checkNotNull(state.nativeEngine?.pbRows)
        val level = pbs.conflictLevelOf(rowId)
        return@boundedAnalysis analyzeFromSeed(
            seedReason = null,
            currentLevel = level,
            seedNativePbRow = rowId,
            lazySeedClause = { pbs.conflictClause(rowId) },
        )
    }

    private inline fun boundedAnalysis(analyze: () -> AnalysisResult): AnalysisResult {
        val prevDecline = state.declineCutoffReasons
        state.declineCutoffReasons = state.bindingLearnedFloor >= 0
        state.cutoffReasonDeclined = false
        return try {
            state.finiteWork.begin()
            if (state.pbLearning || state.integerRowLearning) {
                state.finiteWork.checkNow()
            }
            val result = analyze()
            if (state.pbLearning || state.integerRowLearning) {
                state.finiteWork.checkNow()
            }
            if (state.runCancelled) AnalysisResult.NotApplicable else result
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            state.arithmeticLearningTrace?.record("analysis.cancelled")
            AnalysisResult.NotApplicable
        } finally {
            state.declineCutoffReasons = prevDecline
            state.cutoffReasonDeclined = false
        }
    }

    // Runs before anything reads a level: a level memoized by the previous conflict belongs to another path.
    private fun beginAnalysis() {
        state.arithmeticLearningTrace?.beginConflict(state.currentFactor, state.currentLevel, state.undo.size)
        state.lazyReasonMemo.clear()
        val atomCount = state.atoms.intVar.size
        if (atomLevelStamp.size < atomCount) {
            // Atoms keep materialising during search, so grow ahead of them rather than on every new one.
            val capacity = maxOf(atomCount, atomLevelStamp.size * 2)
            atomLevelStamp = IntArray(capacity)
            atomLevelMemo = IntArray(capacity)
            atomLevelEpoch = 0 // fresh arrays read as epoch 0, so don't start at 0
        }
        atomLevelEpoch++
    }

    private fun conflictLevelOf(reason: IntArray): Int {
        var max = 0
        for (lit in reason) {
            val l = levelOf(Lit.variable(lit))
            state.arithmeticLearningTrace?.record("analysis.seed-level", lit.toLong(), l.toLong())
            if (l > max) max = l
        }
        return max
    }

    // A failed PB resolution (unsupported reason or overflow) re-runs the conflict through the always-sound
    // clause resolvent. `seedFactorId` is -1 for an external clause seed.
    private fun analyzeFromSeed(
        seedReason: IntArray?,
        currentLevel: Int,
        seedFactorId: Int = -1,
        integerProbe: Boolean = false,
        seedNativeCutoff: Boolean = false,
        seedNativePbRow: Int = -1,
        lazySeedClause: (() -> IntArray)? = null,
    ): AnalysisResult {
        state.arithmeticLearningTrace?.record("analysis.seed", seedFactorId.toLong(), currentLevel.toLong())
        seedReason?.let { state.arithmeticLearningTrace?.clause("analysis.seed-clause", it, state) }
        // A conflict at or below the binding top refutes the binding itself; nothing above it can be asserted.
        if (currentLevel <= state.bindingTop) {
            state.arithmeticLearningTrace?.record("analysis.decline.root")
            return AnalysisResult.NotApplicable
        }
        universe = state.problem.numBoolVars + state.atoms.intVar.size
        // Resolving clauses by cutting planes rebuilds the 1UIP clause the clause resolvent derives, at a higher cost
        // and without its minimization, so the PB resolvent runs only while the session holds a row it loads with
        // coefficients.
        val rowResolvent = pbResolvent?.takeIf { state.hasPbRowSource }
        if (state.integerRowLearning && seedFactorId < 0) {
            state.arithmeticLearningTrace?.record("integer.decline.non-factor-seed")
        }

        if (state.integerRowLearning && seedFactorId >= 0) {
            if (state.hasIntegerArithmeticSource(seedFactorId)) {
                val clauseSeed = checkNotNull(seedReason)
                val fallback = runResolution(clauseResolvent, clauseSeed, currentLevel)
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                (fallback as? AnalysisResult.Learned)?.let {
                    state.arithmeticLearningTrace?.clause("integer.fallback", it.literals, state)
                }
                val row = (fallback as? AnalysisResult.Learned)?.let {
                    if (integerProbe && state.problem.numBoolVars == 0) {
                        if (state.work > state.workLimit) throw FinitePropagationInterrupted()
                        if (it.asserting && it.literals.isNotEmpty()) state.integerRowProbeSkips++
                        lastResolvent = clauseResolvent
                        return it
                    }
                    IntegerConflictLearner(state).learn(seedFactorId, currentLevel, it)
                }
                if (fallback !is AnalysisResult.Learned) {
                    state.arithmeticLearningTrace?.record("integer.decline.no-clausal-fallback")
                }
                if (row != null) {
                    state.integerRowsDerived++
                    state.arithmeticLearningTrace?.row("integer.derived", row.row, state)
                    state.arithmeticLearningTrace?.record("integer.native-target", row.backjumpLevel.toLong())
                    lastResolvent = clauseResolvent
                    return row
                }
                if (rowResolvent == null) {
                    lastResolvent = clauseResolvent
                    return fallback
                }
            } else if (state.factorAt(seedFactorId) is ObjectiveCutoffPropagator) {
                state.declineIntegerRow(IntegerLearningDecline.SeedBooleanTerms)
            } else {
                state.arithmeticLearningTrace?.record("integer.decline.seed-source")
            }
        }

        if (rowResolvent != null) {
            val directPbSeed = seedNativeCutoff || seedNativePbRow >= 0 ||
                (seedFactorId >= 0 && isLoadableGeneralPbFactor(seedFactorId))
            if (!directPbSeed) {
                // Fast path: if a clause-seeded conflict touches no PB row along its 1UIP walk, cutting planes can
                // only reproduce the same clause, so clause resolution finishes directly without PB overhead.
                val clauseSeed = seedReason ?: checkNotNull(lazySeedClause).invoke()
                val fastResult = runClauseResolutionOrAbortOnPb(clauseSeed, currentLevel)
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                if (fastResult != null) {
                    lastResolvent = clauseResolvent
                    (fastResult as? AnalysisResult.Learned)?.let {
                        state.arithmeticLearningTrace?.clause("analysis.clause-result", it.literals, state)
                    }
                    return fastResult
                }
            }
            state.pbDerivationsAttempted++
            rowResolvent.seedFactorId = seedFactorId
            rowResolvent.seedNativeCutoff = seedNativeCutoff
            rowResolvent.seedNativePbRow = seedNativePbRow
            val r = try {
                val directNativeSeed = seedNativeCutoff || seedNativePbRow >= 0
                runPbResolution(rowResolvent, seedReason, currentLevel, directSeed = directNativeSeed)
            } catch (stop: ArithmeticLearningDeclined) {
                rowResolvent.resourceDecline(stop.reason)
                AnalysisResult.NotApplicable
            } finally {
                rowResolvent.releaseArithmetic()
                rowResolvent.seedNativeCutoff = false
                rowResolvent.seedNativePbRow = -1
            }
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            if (!rowResolvent.failed) {
                state.arithmeticLearningTrace?.record(if (r is AnalysisResult.LearnedPb) "pb.derived" else "pb.clause")
                if (r is AnalysisResult.LearnedPb) {
                    state.pbDerivations++
                    state.arithmeticLearningTrace?.let { trace ->
                        trace.clause("pb.literals", r.literals, state)
                        if (trace.accepting && r.weights.size <= trace.payloadTermLimit &&
                            r.weights.all { it.fitsLong() } && r.degree.fitsLong()) {
                            val weights = LongArray(r.weights.size) { r.weights[it].toLongExact() }
                            trace.record("pb.weights", *weights)
                            trace.record("pb.target", r.degree.toLongExact(), r.backjumpLevel.toLong())
                        } else {
                            trace.omitPayload("pb.weights", r.weights.size)
                        }
                    }
                } else if (r is AnalysisResult.Learned) {
                    state.arithmeticLearningTrace?.clause("pb.clause-result", r.literals, state)
                }
                val result = if (r is AnalysisResult.LearnedPb && state.problem.numIntVars > 0) {
                    val clauseSeed = seedReason ?: checkNotNull(lazySeedClause).invoke()
                    val fallback = runResolution(clauseResolvent, clauseSeed, currentLevel) as? AnalysisResult.Learned
                    fallback?.let { state.arithmeticLearningTrace?.clause("pb.fallback", it.literals, state) }
                    r.copy(fallbackClause = fallback)
                } else if (r is AnalysisResult.Learned) {
                    clauseResolvent.finishDerived(r.literals, currentLevel) ?: r
                } else {
                    r
                }
                lastResolvent = rowResolvent
                return result
            }
        }
        lastResolvent = clauseResolvent
        val clauseSeed = seedReason ?: checkNotNull(lazySeedClause).invoke()
        val result = runResolution(clauseResolvent, clauseSeed, currentLevel)
        (result as? AnalysisResult.Learned)?.let {
            state.arithmeticLearningTrace?.clause("analysis.clause-result", it.literals, state)
        }
        return result
    }

    private fun isPbRowPivot(v: Int): Boolean {
        if (v !in 0 until state.problem.numBoolVars) return false
        val fid = booleanReasons.factorAt(v)
        if (NativePbRows.isNativePbFactor(fid)) return true
        if (state.nativeEngine != null) {
            return isNativeObjectiveCutoffLazyReason(booleanReasons.antecedentsAt(v))
        }
        return isLoadableGeneralPbFactor(fid)
    }

    private fun isLoadableGeneralPbFactor(fid: Int): Boolean {
        if (fid < 0 || fid >= state.totalFactorCount || state.nativeBaseClauseAt(fid)) return false
        val numBools = state.problem.numBoolVars
        return when (val f = state.factorAt(fid)) {
            is ReifiedPseudoBooleanPropagator -> f.literals.all { Lit.variable(it) < numBools }
            is ExactPseudoBooleanPropagator -> f.literals.all { Lit.variable(it) < numBools }
            is LearnedExactPbPropagator -> f.literals.all { Lit.variable(it) < numBools }
            IndexedPseudoBooleanPropagator ->
                (state.problem.factors[fid] as PseudoBoolean).literals.all { Lit.variable(it) < numBools }
            is PseudoBooleanPropagator -> f.literals.all { Lit.variable(it) < numBools }
            is CardinalityPropagator -> f.literals.all { Lit.variable(it) < numBools }
            is ObjectiveCutoffPropagator -> f.intVars.isEmpty() && f.bound != null
            else -> false
        }
    }

    // Checks whether [v] has an antecedent without expanding a lazy reason, while honoring binding cutoff declines.
    private fun hasAntecedent(v: Int): Boolean {
        val numBoolVars = state.problem.numBoolVars
        if (v < numBoolVars) {
            if (v < 0) return false
            val raw = booleanReasons.antecedentsAt(v) ?: return false
            if (state.declineCutoffReasons && state.isObjectiveCutoffLazyReason(raw)) {
                state.cutoffReasonDeclined = true
                return false
            }
            return true
        }
        return antecedentsOf(v) != null
    }

    // Runs `ClauseResolvent`, returning null immediately if a resolved pivot is forced by a loadable PB row.
    private fun runClauseResolutionOrAbortOnPb(seedReason: IntArray, currentLevel: Int): AnalysisResult? {
        val numBoolVars = state.problem.numBoolVars
        state.cutoffReasonDeclined = false
        clauseResolvent.reset(universe)
        clauseResolvent.resolve(seedReason, currentLevel)
        var pinCursor = state.boolPinOrder.size - 1
        var rescanFromTop = true
        while (true) {
            val scanFrom = if (rescanFromTop) state.boolPinOrder.size - 1 else pinCursor
            val pivotPos = trailPivotPosition(clauseResolvent, scanFrom, currentLevel, numBoolVars)
            var pivot = if (pivotPos >= 0) state.boolPinOrder[pivotPos] else -1
            val decisionTooSoon = pivot >= 0 && clauseResolvent.liveAtCurrentLevel > 1 && !hasAntecedent(pivot)
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            val offTrailFirst = if (decisionTooSoon) explainedPivot(clauseResolvent, currentLevel, numBoolVars) else -1
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            if (offTrailFirst >= 0) {
                pivot = offTrailFirst
                rescanFromTop = true
            } else if (pivot >= 0) {
                pinCursor = pivotPos - 1
                rescanFromTop = false
            } else {
                pivot = offTrailPivot(clauseResolvent, currentLevel, numBoolVars)
                if (pivot < 0) break
                rescanFromTop = true
            }
            clauseResolvent.resolveOut(pivot)
            if (clauseResolvent.liveAtCurrentLevel == 0) {
                clauseResolvent.addAsserting(pivot)
                return clauseResolvent.finalizeResult(currentLevel)
            }
            if (!hasAntecedent(pivot)) {
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                clauseResolvent.addAsserting(pivot)
                clauseResolvent.drainFrontier()
                return clauseResolvent.finalizeResult(currentLevel)
            }
            if (isPbRowPivot(pivot)) return null
            val antecedents = antecedentsOf(pivot)
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            if (antecedents == null) {
                clauseResolvent.addAsserting(pivot)
                clauseResolvent.drainFrontier()
                return clauseResolvent.finalizeResult(currentLevel)
            }
            clauseResolvent.resolve(antecedents, currentLevel)
        }
        clauseResolvent.drainFrontier()
        return clauseResolvent.finalizeResult(currentLevel)
    }

    // Runs `PbConflictResolvent`, loading native/general PB seeds and pivots directly without building lazy clauses.
    private fun runPbResolution(
        pb: PbConflictResolvent,
        seedReason: IntArray?,
        currentLevel: Int,
        directSeed: Boolean,
    ): AnalysisResult {
        val numBoolVars = state.problem.numBoolVars
        state.cutoffReasonDeclined = false
        pb.reset(universe)
        if (directSeed) pb.resolveDirectSeed(currentLevel) else pb.resolve(checkNotNull(seedReason), currentLevel)
        if (pb.failed) return AnalysisResult.NotApplicable
        var pinCursor = state.boolPinOrder.size - 1
        var rescanFromTop = true
        while (true) {
            val scanFrom = if (rescanFromTop) state.boolPinOrder.size - 1 else pinCursor
            val pivotPos = trailPivotPosition(pb, scanFrom, currentLevel, numBoolVars)
            var pivot = if (pivotPos >= 0) state.boolPinOrder[pivotPos] else -1
            val decisionTooSoon = pivot >= 0 && pb.liveAtCurrentLevel > 1 && !hasAntecedent(pivot)
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            val offTrailFirst = if (decisionTooSoon) explainedPivot(pb, currentLevel, numBoolVars) else -1
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            if (offTrailFirst >= 0) {
                pivot = offTrailFirst
                rescanFromTop = true
            } else if (pivot >= 0) {
                pinCursor = pivotPos - 1
                rescanFromTop = false
            } else {
                pivot = offTrailPivot(pb, currentLevel, numBoolVars)
                if (pivot < 0) break
                rescanFromTop = true
            }
            pb.resolveOut(pivot)
            if (pb.liveAtCurrentLevel == 0) {
                pb.addAsserting(pivot)
                return pb.finalizeResult(currentLevel)
            }
            if (!hasAntecedent(pivot)) {
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                pb.addAsserting(pivot)
                pb.drainFrontier()
                return pb.finalizeResult(currentLevel)
            }
            if (isPbRowPivot(pivot)) {
                pb.resolveDirectPivot(currentLevel)
            } else {
                val antecedents = antecedentsOf(pivot)
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                if (antecedents == null) {
                    pb.addAsserting(pivot)
                    pb.drainFrontier()
                    return pb.finalizeResult(currentLevel)
                }
                pb.resolve(antecedents, currentLevel)
            }
            if (pb.failed) return AnalysisResult.NotApplicable
        }
        pb.drainFrontier()
        return pb.finalizeResult(currentLevel)
    }

    private fun runResolution(resolvent: ConflictResolvent, seedReason: IntArray, currentLevel: Int): AnalysisResult {
        val numBoolVars = state.problem.numBoolVars
        state.cutoffReasonDeclined = false
        resolvent.reset(universe)

        resolvent.resolve(seedReason, currentLevel)

        // Under single establishment a reason cites only lower-position literals, so the pivot cursor descends
        // monotonically, O(trail) per analysis. An off-trail pivot's derived antecedents may touch the trail
        // anywhere, so one full rescan follows it; a purely monotonic cursor would emit a non-asserting clause.
        var pinCursor = state.boolPinOrder.size - 1
        var rescanFromTop = true
        while (true) {
            val scanFrom = if (rescanFromTop) state.boolPinOrder.size - 1 else pinCursor
            val pivotPos = trailPivotPosition(resolvent, scanFrom, currentLevel, numBoolVars)
            var pivot = if (pivotPos >= 0) state.boolPinOrder[pivotPos] else -1
            // A trail pivot with no reason is the level's decision, so it is the UIP only once nothing else at
            // the level is live; a literal the cursor passed, or an atom off the trail, may still be, and
            // resolving it first keeps the clause asserting.
            val decisionTooSoon = pivot >= 0 && resolvent.liveAtCurrentLevel > 1 && antecedentsOf(pivot) == null
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            val offTrailFirst = if (decisionTooSoon) explainedPivot(resolvent, currentLevel, numBoolVars) else -1
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            if (offTrailFirst >= 0) {
                pivot = offTrailFirst
                rescanFromTop = true
            } else if (pivot >= 0) {
                // Its antecedents land strictly below `pivotPos`.
                pinCursor = pivotPos - 1
                rescanFromTop = false
            } else {
                // An atom materialized mid-analysis is cited by a derived reason but never woken, so it is
                // absent from the pin trail.
                pivot = offTrailPivot(resolvent, currentLevel, numBoolVars)
                if (pivot < 0) break
                // Off-trail pivot: its derived antecedents may cite trail literals above the cursor,
                // so re-arm the full rescan for the next iteration.
                rescanFromTop = true
            }
            resolvent.resolveOut(pivot)
            if (resolvent.liveAtCurrentLevel == 0) {
                resolvent.addAsserting(pivot)
                return resolvent.finalizeResult(currentLevel)
            }
            val antecedents = antecedentsOf(pivot)
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            if (antecedents == null) {
                // Leaf pivot — promote and drain the rest.
                resolvent.addAsserting(pivot)
                resolvent.drainFrontier()
                return resolvent.finalizeResult(currentLevel)
            }
            resolvent.resolve(antecedents, currentLevel)
        }
        resolvent.drainFrontier()
        return resolvent.finalizeResult(currentLevel)
    }

    // The pivot scans are their own methods: inside the resolution loop each is a loop C2 would otherwise compile
    // the whole analysis again on-stack for.

    // Position on the pin trail of the most recent frontier literal at `currentLevel`, scanning down from
    // `scanFrom`, or -1.
    private fun trailPivotPosition(
        resolvent: ConflictResolvent,
        scanFrom: Int,
        currentLevel: Int,
        numBoolVars: Int,
    ): Int {
        for (i in scanFrom downTo 0) {
            val v = state.boolPinOrder[i]
            if (!resolvent.isFrontier(v)) continue
            val lvl = if (v < numBoolVars) booleanReasons.levelAt(v) else cachedAtomLevel(v - numBoolVars)
            if (lvl == currentLevel) return i
        }
        return -1
    }

    // A frontier atom at `currentLevel` absent from the pin trail, or -1.
    private fun offTrailPivot(resolvent: ConflictResolvent, currentLevel: Int, numBoolVars: Int): Int {
        val offTrail = resolvent.offTrailFrontier
        for (k in 0 until offTrail.size) {
            val v = offTrail[k]
            if (resolvent.isFrontier(v) && cachedAtomLevel(v - numBoolVars) == currentLevel) return v
        }
        return -1
    }

    // A live literal at `currentLevel` with a reason to resolve through, or -1: one on the trail that the
    // descending cursor passed before a reason cited it, or an atom off the trail.
    private fun explainedPivot(resolvent: ConflictResolvent, currentLevel: Int, numBoolVars: Int): Int {
        for (i in state.boolPinOrder.size - 1 downTo 0) {
            val v = state.boolPinOrder[i]
            if (!resolvent.isFrontier(v)) continue
            val lvl = if (v < numBoolVars) booleanReasons.levelAt(v) else cachedAtomLevel(v - numBoolVars)
            if (lvl == currentLevel) {
                if (hasAntecedent(v)) return v
                if (state.cutoffReasonDeclined) return -1
            }
        }
        val offTrail = resolvent.offTrailFrontier
        for (k in 0 until offTrail.size) {
            val v = offTrail[k]
            if (!resolvent.isFrontier(v) || cachedAtomLevel(v - numBoolVars) != currentLevel) continue
            val ant = antecedentsOf(v)
            if (state.cutoffReasonDeclined) return -1
            if (ant != null) return v
        }
        return -1
    }

    // Out-of-range atom ids are reachable only through the minimizer's redundancy DFS; treating them as leaves
    // keeps the literal, which is sound, rather than indexing past the atom table.
    override fun antecedentsOf(v: Int): IntArray? {
        val numBoolVars = state.problem.numBoolVars
        return if (v < numBoolVars) {
            if (v < 0) null else state.reasonOf(booleanReasons.antecedentsAt(v))
        } else {
            val atomId = v - numBoolVars
            if (atomId < state.atoms.intVar.size) state.atomAntecedentsDerived(atomId) else null
        }
    }

    override fun levelOf(v: Int): Int {
        val numBoolVars = state.problem.numBoolVars
        return if (v < numBoolVars) {
            booleanReasons.levelAt(v)
        } else {
            cachedAtomLevel(v - numBoolVars)
        }
    }

    // Atoms materialized mid-analysis lie past the memo arrays and fall through to the direct call.
    private fun cachedAtomLevel(id: Int): Int {
        if (id >= atomLevelStamp.size) return state.atomLevelForConflict(id)
        if (atomLevelStamp[id] == atomLevelEpoch) return atomLevelMemo[id]
        val lv = state.atomLevelForConflict(id)
        atomLevelMemo[id] = lv
        atomLevelStamp[id] = atomLevelEpoch
        return lv
    }
}
