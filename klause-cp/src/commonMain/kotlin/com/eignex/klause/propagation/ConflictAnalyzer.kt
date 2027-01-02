package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ClauseLevelScratch
import com.eignex.klause.solver.search.scanTrailPivot
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList

private const val NO_PIVOT = -1
private const val PIVOT_DECLINED = -2

// First-UIP conflict analysis (J. P. Marques-Silva, K. A. Sakallah, "GRASP: A Search Algorithm for Propositional
// Satisfiability", IEEE Trans. Computers 48(5), 1999, https://doi.org/10.1109/12.769433). This driver owns the
// implication-graph walk and pivot selection along the pin trail; a `ConflictResolvent` owns folding reasons
// into the nogood. The graph spans Boolean variables and order literals uniformly, so non-clause forces are
// resolved through rather than treated as leaves; a variable with null antecedents is a decision, assumption
// or root fact.
@InternalKlauseApi
class ConflictAnalyzer internal constructor(private val state: PropagationState) : ReasonGraph {

    private val booleanReasons = state.booleanReasons

    // The sound fallback when PB resolution cannot proceed.
    private val clauseResolvent = ClauseResolvent(state, this)

    private val pbResolvent: PbConflictResolvent? =
        if (state.pbLearning && state.problem.numBoolVars > 0) PbConflictResolvent(state, this) else null

    private val integerLearningBackoff = IntegerLearningBackoff()

    // Its bump sets feed VSIDS.
    private var lastResolvent: ConflictResolvent = clauseResolvent

    private var universe = 0

    // Pivot cursor of the running resolution. Under single establishment a reason cites only lower-position literals,
    // so it descends monotonically, O(trail) per analysis. An off-trail pivot's derived antecedents may touch the
    // trail anywhere, so one full rescan follows it; a purely monotonic cursor would emit a non-asserting clause.
    private var pinCursor = 0
    private var rescanFromTop = true

    // Memo of atomLevelForConflict for atoms without a stored level, which recur across reasons. The path is
    // frozen during an analysis; the epoch invalidates the memo per analysis.
    private var atomLevelMemo = emptyIntArray()
    private val cachedLevels = GenerationMarks(0)
    private val lbdScratch = ClauseLevelScratch()
    private val seedSlice = ReasonSlice()
    private val pivotSlice = ReasonSlice()

    // Valid only after a Learned result.
    fun lastBumpBoolVars(): IntArrayList = lastResolvent.bumpBoolVars

    fun lastBumpIntVars(): IntArrayList = lastResolvent.bumpIntVars

    override fun universeSize(): Int = universe

    @InternalKlauseApi
    sealed interface AnalysisResult {
        @InternalKlauseApi
        sealed interface LearnedConstraint : AnalysisResult {
            val backjumpLevel: Int

            val lbd: Int

            val decisionLevels: IntArray

            val asserting: Boolean

            // Integer rows expose no endpoint disjunction.
            val guardLiterals: IntArray

            val isContradiction: Boolean get() = this is Learned && literals.isEmpty()
        }

        @InternalKlauseApi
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
        @InternalKlauseApi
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

        @InternalKlauseApi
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

        @InternalKlauseApi
        data object NotApplicable : AnalysisResult
    }

    // The conflict level is the deepest level among the seed reason's literals, not `state.currentLevel`: that is
    // set over all of the failing factor's variables and can name a level no reason literal sits at, leaving 1UIP
    // without a pivot. Levelling is max-antecedent based, so nothing resolved in sits above it.
    fun analyze(conflictFactorId: Int): AnalysisResult = analyze(conflictFactorId, integerProbe = false)

    fun analyze(conflictFactorId: Int, integerProbe: Boolean): AnalysisResult = boundedAnalysis {
        beginAnalysis()
        val factor = state.factorAt(conflictFactorId)
        val seedReason = factor.conflictReason(state, conflictFactorId)
            ?: return@boundedAnalysis AnalysisResult.NotApplicable
        if (conflictFactorId >= state.problem.numFactors) {
            state.noteLearnedUse(conflictFactorId)
            recomputeLearnedLbd(conflictFactorId, seedReason, 0, seedReason.size)
        }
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

    // Seeds directly from a flat general-lane learned clause without copying its literal array.
    fun analyzeGeneralClauseConflict(learnedIndex: Int): AnalysisResult = boundedAnalysis {
        beginAnalysis()
        state.analysisClauseSeeds++
        val clauses = checkNotNull(state.generalLearnedClauses)
        if (!clauses.fillClauseSlice(learnedIndex, seedSlice)) return@boundedAnalysis AnalysisResult.NotApplicable
        val level = conflictLevelOfSlice(seedSlice.data, seedSlice.start, seedSlice.end)
        if (level <= state.bindingTop) return@boundedAnalysis AnalysisResult.NotApplicable
        val fid = state.baseFactorCount + learnedIndex
        state.noteLearnedUse(fid)
        recomputeLearnedLbd(fid, seedSlice.data, seedSlice.start, seedSlice.end)
        universe = state.numBoolVars + state.atoms.intVar.size
        if (pbResolvent != null && state.hasPbRowSource) {
            return@boundedAnalysis analyzeFromSeed(clauses.literalsCopy(learnedIndex), level, seedFactorId = fid)
        }
        lastResolvent = clauseResolvent
        return@boundedAnalysis runClauseResolutionSlice(seedSlice.data, seedSlice.start, seedSlice.end, level)
    }

    // Seeds directly from a native-SAT clause handle without copying its literal array.
    fun analyzeNativeClauseConflict(handle: Int): AnalysisResult = boundedAnalysis {
        beginAnalysis()
        state.analysisClauseSeeds++
        val native = checkNotNull(state.nativeEngine)
        if (!native.fillClauseSlice(handle, seedSlice)) return@boundedAnalysis AnalysisResult.NotApplicable
        val level = conflictLevelOfSlice(seedSlice.data, seedSlice.start, seedSlice.end)
        if (level <= state.bindingTop) return@boundedAnalysis AnalysisResult.NotApplicable
        if (handle >= state.problem.numFactors) {
            state.noteLearnedUse(handle)
            recomputeLearnedLbd(handle, seedSlice.data, seedSlice.start, seedSlice.end)
        }
        universe = state.numBoolVars + state.atoms.intVar.size
        if (pbResolvent != null && state.hasPbRowSource) {
            return@boundedAnalysis analyzeFromSeed(native.clauseLitsCopy(handle), level)
        }
        lastResolvent = clauseResolvent
        return@boundedAnalysis runClauseResolutionSlice(seedSlice.data, seedSlice.start, seedSlice.end, level)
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
            AnalysisResult.NotApplicable
        } finally {
            state.declineCutoffReasons = prevDecline
            state.cutoffReasonDeclined = false
        }
    }

    // Runs before anything reads a level: a level memoized by the previous conflict belongs to another path.
    private fun beginAnalysis() {
        state.lazyReasonMemo.clear()
        val atomCount = state.atoms.intVar.size
        if (atomLevelMemo.size < atomCount) {
            atomLevelMemo = IntArray(maxOf(atomCount, atomLevelMemo.size * 2))
            cachedLevels.ensureCapacity(atomLevelMemo.size)
        }
        cachedLevels.clear()
    }

    private fun conflictLevelOf(reason: IntArray): Int = conflictLevelOfSlice(reason, 0, reason.size)

    private fun conflictLevelOfSlice(data: IntArray, start: Int, end: Int): Int {
        var max = 0
        for (i in start until end) {
            val l = levelOf(Lit.variable(data[i]))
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
        // A conflict at or below the binding top refutes the binding itself; nothing above it can be asserted.
        if (currentLevel <= state.bindingTop) return AnalysisResult.NotApplicable
        universe = state.numBoolVars + state.atoms.intVar.size
        // Resolving clauses by cutting planes rebuilds the 1UIP clause the clause resolvent derives, at a higher cost
        // and without its minimization, so the PB resolvent runs only while the session holds a row it loads with
        // coefficients.
        val rowResolvent = pbResolvent?.takeIf { state.hasPbRowSource }

        if (state.integerRowLearning && seedFactorId >= 0) {
            if (state.hasIntegerArithmeticSource(seedFactorId)) {
                val clauseSeed = checkNotNull(seedReason)
                val fallback = resolveClause(clauseSeed, currentLevel)
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                val row = (fallback as? AnalysisResult.Learned)?.let {
                    if (integerProbe && state.problem.numBoolVars == 0) {
                        if (state.work > state.workLimit) throw FinitePropagationInterrupted()
                        if (it.asserting && it.literals.isNotEmpty()) state.integerRowProbeSkips++
                        lastResolvent = clauseResolvent
                        return it
                    }
                    integerLearningBackoff.attempt(state) {
                        IntegerConflictLearner(state).learn(seedFactorId, currentLevel, it)
                    }
                }
                if (row != null) {
                    state.integerRowsDerived++
                    lastResolvent = clauseResolvent
                    return row
                }
                if (rowResolvent == null) {
                    lastResolvent = clauseResolvent
                    return fallback
                }
            } else if (state.factorAt(seedFactorId) is ObjectiveCutoffPropagator) {
                state.declineIntegerRow(IntegerLearningDecline.SeedBooleanTerms)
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
                if (r is AnalysisResult.LearnedPb) state.pbDerivations++
                val result = if (r is AnalysisResult.LearnedPb && state.problem.numIntVars > 0) {
                    val clauseSeed = seedReason ?: checkNotNull(lazySeedClause).invoke()
                    val fallback = resolveClause(clauseSeed, currentLevel) as? AnalysisResult.Learned
                    r.copy(fallbackClause = fallback)
                } else if (r is AnalysisResult.Learned && r.literals.isNotEmpty()) {
                    clauseResolvent.finishDerived(r.literals, currentLevel)?.takeIf { it.asserting } ?: r
                } else {
                    r
                }
                lastResolvent = rowResolvent
                return result
            }
        }
        lastResolvent = clauseResolvent
        val clauseSeed = seedReason ?: checkNotNull(lazySeedClause).invoke()
        return resolveClause(clauseSeed, currentLevel)
    }

    private fun isPbRowPivot(v: Int): Boolean {
        if (v !in 0 until state.numBoolVars) return false
        val fid = booleanReasons.factorAt(v)
        if (NativePbRows.isNativePbFactor(fid)) return true
        if (state.nativeEngine != null) {
            return isNativeObjectiveCutoffLazyReason(booleanReasons.antecedentsAt(v))
        }
        return isLoadableGeneralPbFactor(fid)
    }

    private fun isLoadableGeneralPbFactor(fid: Int): Boolean {
        if (fid < 0 || fid >= state.totalFactorCount || state.nativeBaseClauseAt(fid)) return false
        val propagator = state.factorAt(fid)
        if (propagator is ObjectiveCutoffPropagator) {
            return propagator.intVars.isEmpty() && propagator.bound != null
        }
        return PbConflictResolvent.loadsAsRow(state.problem, fid, propagator)
    }

    // Checks whether [v] has an antecedent without expanding a lazy reason, while honoring binding cutoff declines.
    private fun hasAntecedent(v: Int): Boolean {
        val numBoolVars = state.numBoolVars
        if (v < numBoolVars) {
            if (v < 0) return false
            val raw = booleanReasons.antecedentsAt(v)
            if (raw != null) {
                if (state.declineCutoffReasons && state.isObjectiveCutoffLazyReason(raw)) {
                    state.cutoffReasonDeclined = true
                    return false
                }
                return true
            }
            val fid = booleanReasons.factorAt(v)
            if (fid < 0) return false
            val native = state.nativeEngine
            if (native != null) return native.hasClauseAntecedent(fid)
            if (state.generalLearnedClauses?.hasClauseAntecedent(fid) == true) return true
            return state.nativeBaseClauseAt(fid) && (state.problem.factors[fid] as Clause).literals.size > 1
        }
        return reasonSliceOf(v, pivotSlice)
    }

    // Runs `ClauseResolvent`, returning null immediately if a resolved pivot is forced by a loadable PB row.
    private fun runClauseResolutionOrAbortOnPb(seedReason: IntArray, currentLevel: Int): AnalysisResult? =
        resolveClauseSlice(seedReason, 0, seedReason.size, currentLevel) { hasAntecedent(it) && isPbRowPivot(it) }

    private fun resolveClause(seedReason: IntArray, currentLevel: Int): AnalysisResult =
        runClauseResolutionSlice(seedReason, 0, seedReason.size, currentLevel)

    private fun runClauseResolutionSlice(data: IntArray, start: Int, end: Int, currentLevel: Int): AnalysisResult {
        val native = state.nativeEngine
        if (native != null && state.problem.numIntVars == 0) {
            return runNativeBoolClauseResolution(data, start, end, currentLevel, native)
        }
        return checkNotNull(resolveClauseSlice(data, start, end, currentLevel) { false })
    }

    // Null once `abortsAt` holds for a resolved pivot.
    private inline fun resolveClauseSlice(
        data: IntArray,
        start: Int,
        end: Int,
        currentLevel: Int,
        abortsAt: (Int) -> Boolean,
    ): AnalysisResult? {
        state.cutoffReasonDeclined = false
        clauseResolvent.reset(universe)
        clauseResolvent.resolveSlice(data, start, end, currentLevel)
        rescanFromTop = true
        while (true) {
            val pivot = nextPivot(clauseResolvent, currentLevel)
            if (pivot == PIVOT_DECLINED) return AnalysisResult.NotApplicable
            if (pivot == NO_PIVOT) break
            clauseResolvent.resolveOut(pivot)
            if (clauseResolvent.liveAtCurrentLevel == 0) {
                clauseResolvent.addAsserting(pivot)
                return clauseResolvent.finalizeResult(currentLevel)
            }
            if (abortsAt(pivot)) return null
            if (!reasonSliceOf(pivot, pivotSlice)) {
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                return finishAtLeaf(clauseResolvent, pivot, currentLevel)
            }
            noteResolvedClauseUse(pivot, pivotSlice)
            resolvePivotSlice(pivotSlice, currentLevel)
        }
        clauseResolvent.drainFrontier()
        return clauseResolvent.finalizeResult(currentLevel)
    }

    private fun resolvePivotSlice(slice: ReasonSlice, currentLevel: Int) {
        val excluded = slice.excludedVar
        var segEnd = slice.end
        if (excluded >= 0) {
            for (i in slice.end - 1 downTo slice.start) {
                if (Lit.variable(slice.data[i]) == excluded) {
                    if (i + 1 < segEnd) clauseResolvent.resolveSlice(slice.data, i + 1, segEnd, currentLevel)
                    segEnd = i
                }
            }
        }
        if (slice.start < segEnd) clauseResolvent.resolveSlice(slice.data, slice.start, segEnd, currentLevel)
    }

    // Dedicated pure-Boolean native-SAT 1UIP walk: resolves each pivot with one clause lookup instead of checking
    // `hasAntecedent` before fetching the same slice again, and skips the antecedent lookup for the final 1UIP.
    private fun runNativeBoolClauseResolution(
        data: IntArray,
        start: Int,
        end: Int,
        currentLevel: Int,
        native: NativeSatState,
    ): AnalysisResult {
        state.cutoffReasonDeclined = false
        clauseResolvent.reset(universe)
        clauseResolvent.resolvePureBoolSlice(data, start, end, currentLevel)
        val pinOrder = state.boolPinOrder
        val varState = clauseResolvent.varState
        val binAnts = booleanReasons.denseBinaryAntecedents
        val denseFactors = booleanReasons.denseFactors
        val baseCount = state.problem.numFactors
        var cursor = pinOrder.size - 1
        while (true) {
            val pivotPos = scanTrailPivot(pinOrder, cursor) { _, v -> varState[v] == ClauseResolvent.STATE_FRONTIER }
            if (pivotPos < 0) break
            val pivot = pinOrder[pivotPos]
            if (clauseResolvent.liveAtCurrentLevel == 1) {
                clauseResolvent.resolveOut(pivot)
                clauseResolvent.addAsserting(pivot)
                return clauseResolvent.finalizeResult(currentLevel)
            }
            val binAnt = binAnts?.get(pivot) ?: -1
            if (binAnt >= 0) {
                cursor = pivotPos - 1
                clauseResolvent.resolveOut(pivot)
                val fid = if (denseFactors != null) denseFactors[pivot] else booleanReasons.factorAt(pivot)
                if (fid >= baseCount) {
                    state.noteLearnedUse(fid)
                    recomputeBinaryLearnedLbd(fid, pivot, Lit.variable(binAnt))
                }
                clauseResolvent.resolvePureBoolLiteral(binAnt, currentLevel)
                continue
            }
            if (reasonSliceOfNativeBool(pivot, native, pivotSlice)) {
                cursor = pivotPos - 1
                clauseResolvent.resolveOut(pivot)
                noteResolvedClauseUse(pivot, pivotSlice)
                clauseResolvent.resolvePureBoolSlice(pivotSlice.data, pivotSlice.start, pivotSlice.end, currentLevel)
                continue
            }
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            val alt = explainedNativeBoolPivot(pinOrder, varState, native)
            if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
            if (alt >= 0) {
                cursor = pinOrder.size - 1
                clauseResolvent.resolveOut(alt)
                if (!reasonSliceOfNativeBool(alt, native, pivotSlice)) {
                    if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                    return finishAtLeaf(clauseResolvent, alt, currentLevel)
                }
                noteResolvedClauseUse(alt, pivotSlice)
                clauseResolvent.resolvePureBoolSlice(pivotSlice.data, pivotSlice.start, pivotSlice.end, currentLevel)
                continue
            }
            clauseResolvent.resolveOut(pivot)
            return finishAtLeaf(clauseResolvent, pivot, currentLevel)
        }
        clauseResolvent.drainFrontier()
        return clauseResolvent.finalizeResult(currentLevel)
    }

    private fun reasonSliceOfNativeBool(v: Int, native: NativeSatState, out: ReasonSlice): Boolean {
        val raw = booleanReasons.antecedentsAt(v)
        if (raw != null) {
            if (state.declineCutoffReasons && state.isObjectiveCutoffLazyReason(raw)) {
                state.cutoffReasonDeclined = true
                return false
            }
            return out.cover(state.reasonOf(raw) ?: return false)
        }
        val fid = booleanReasons.factorAt(v)
        if (fid < 0) return false
        return native.fillAntecedentSlice(fid, out)
    }

    private fun explainedNativeBoolPivot(
        pinOrder: IntArrayList,
        varState: ByteArray,
        native: NativeSatState,
    ): Int {
        val pos = scanTrailPivot(pinOrder, pinOrder.size - 1) { _, v ->
            if (varState[v] != ClauseResolvent.STATE_FRONTIER) return@scanTrailPivot false
            val raw = booleanReasons.antecedentsAt(v)
            if (raw != null) {
                if (state.declineCutoffReasons && state.isObjectiveCutoffLazyReason(raw)) {
                    state.cutoffReasonDeclined = true
                    return -1
                }
                return@scanTrailPivot true
            }
            val fid = booleanReasons.factorAt(v)
            fid >= 0 && native.hasClauseAntecedent(fid)
        }
        return if (pos >= 0) pinOrder[pos] else -1
    }

    // Runs `PbConflictResolvent`, loading native/general PB seeds and pivots directly without building lazy clauses.
    private fun runPbResolution(
        pb: PbConflictResolvent,
        seedReason: IntArray?,
        currentLevel: Int,
        directSeed: Boolean,
    ): AnalysisResult {
        state.cutoffReasonDeclined = false
        pb.reset(universe)
        if (directSeed) pb.resolveDirectSeed(currentLevel) else pb.resolve(checkNotNull(seedReason), currentLevel)
        if (pb.failed) return AnalysisResult.NotApplicable
        if (pb.isAsserting(currentLevel)) return pb.finalizeResult(currentLevel)
        rescanFromTop = true
        while (true) {
            val pivot = nextPivot(pb, currentLevel)
            if (pivot == PIVOT_DECLINED) return AnalysisResult.NotApplicable
            if (pivot == NO_PIVOT) break
            pb.resolveOut(pivot)
            if (pb.liveAtCurrentLevel == 0) {
                pb.addAsserting(pivot)
                return pb.finalizeResult(currentLevel)
            }
            if (!hasAntecedent(pivot)) {
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                return finishAtLeaf(pb, pivot, currentLevel)
            }
            if (isPbRowPivot(pivot)) {
                pb.resolveDirectPivot(currentLevel)
            } else {
                val antecedents = antecedentsOf(pivot)
                if (state.cutoffReasonDeclined) return AnalysisResult.NotApplicable
                if (antecedents == null) return finishAtLeaf(pb, pivot, currentLevel)
                pb.resolve(antecedents, currentLevel)
            }
            if (pb.failed) return AnalysisResult.NotApplicable
            if (pb.isAsserting(currentLevel)) return pb.finalizeResult(currentLevel)
        }
        pb.drainFrontier()
        return pb.finalizeResult(currentLevel)
    }

    // The next frontier literal at `currentLevel` to resolve out, `NO_PIVOT` once none is left, or `PIVOT_DECLINED`.
    private fun nextPivot(resolvent: ConflictResolvent, currentLevel: Int): Int {
        val numBoolVars = state.numBoolVars
        val scanFrom = if (rescanFromTop) state.boolPinOrder.size - 1 else pinCursor
        val pivotPos = trailPivotPosition(resolvent, scanFrom, currentLevel, numBoolVars)
        val pivot = if (pivotPos >= 0) state.boolPinOrder[pivotPos] else -1
        // A trail pivot with no reason is the level's decision, so it is the UIP only once nothing else at
        // the level is live; a literal the cursor passed, or an atom off the trail, may still be, and
        // resolving it first keeps the clause asserting.
        val decisionTooSoon = pivot >= 0 && resolvent.liveAtCurrentLevel > 1 && !hasAntecedent(pivot)
        if (state.cutoffReasonDeclined) return PIVOT_DECLINED
        val offTrailFirst = if (decisionTooSoon) explainedPivot(resolvent, currentLevel, numBoolVars) else -1
        if (state.cutoffReasonDeclined) return PIVOT_DECLINED
        if (offTrailFirst < 0 && pivot >= 0) {
            // Its antecedents land strictly below `pivotPos`.
            pinCursor = pivotPos - 1
            rescanFromTop = false
            return pivot
        }
        // An off-trail pivot's derived antecedents may cite trail literals above the cursor, so the next scan
        // starts over. An atom materialized mid-analysis is cited by a derived reason but never woken, so it is
        // absent from the pin trail.
        rescanFromTop = true
        return if (offTrailFirst >= 0) offTrailFirst else offTrailPivot(resolvent, currentLevel, numBoolVars)
    }

    // Promotes a pivot without a reason to the asserting literal and drains the rest.
    private fun finishAtLeaf(resolvent: ConflictResolvent, pivot: Int, currentLevel: Int): AnalysisResult {
        resolvent.addAsserting(pivot)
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
    ): Int = scanTrailPivot(state.boolPinOrder, scanFrom) { _, v ->
        if (!resolvent.isFrontier(v)) return@scanTrailPivot false
        val lvl = if (v < numBoolVars) booleanReasons.levelAt(v) else cachedAtomLevel(v - numBoolVars)
        lvl == currentLevel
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
            val hasReason = reasonSliceOf(v, pivotSlice)
            if (state.cutoffReasonDeclined) return -1
            if (hasReason) return v
        }
        return -1
    }

    // Out-of-range atom ids are reachable only through the minimizer's redundancy DFS; treating them as leaves
    // keeps the literal, which is sound, rather than indexing past the atom table.
    override fun antecedentsOf(v: Int): IntArray? {
        val numBoolVars = state.numBoolVars
        return if (v < numBoolVars) {
            if (v < 0) null else state.boolAntecedentsOf(v)
        } else {
            val atomId = v - numBoolVars
            if (atomId < state.atoms.intVar.size) state.atomAntecedentsDerived(atomId) else null
        }
    }

    override fun reasonSliceOf(v: Int, out: ReasonSlice): Boolean {
        val numBoolVars = state.numBoolVars
        if (v < numBoolVars) {
            if (v < 0) return false
            val raw = booleanReasons.antecedentsAt(v)
            if (raw != null) {
                return out.cover(state.reasonOf(raw) ?: return false)
            }
            val fid = booleanReasons.factorAt(v)
            if (fid < 0) return false
            val native = state.nativeEngine
            if (native != null) {
                return native.fillAntecedentSlice(fid, out)
            }
            if (state.generalLearnedClauses?.fillAntecedentSlice(fid, out) == true) return true
            if (state.nativeBaseClauseAt(fid)) {
                val lits = (state.problem.factors[fid] as Clause).literals
                return lits.size > 1 && out.cover(lits)
            }
            return false
        }
        return fillAtomReasonSlice(v - numBoolVars, out)
    }

    private fun fillAtomReasonSlice(atomId: Int, out: ReasonSlice): Boolean {
        val atoms = state.atoms
        if (atomId !in 0 until atoms.intVar.size) return false
        val onTrail = atoms.lvl[atomId] >= 0
        val raw = if (onTrail) atoms.ant[atomId] else inheritedFlatClauseReason(atomId)
        if (raw != null && isFlatClauseLazyReason(raw)) {
            return state.generalLearnedClauses?.fillClauseSlice(
                flatClauseLazyIndex(raw), out, excludedVar = flatClauseLazyForcedVar(raw),
            ) == true
        }
        val antecedents = if (onTrail) state.reasonOf(raw) else state.atomAntecedentsDerived(atomId)
        return antecedents != null && out.cover(antecedents)
    }

    private fun inheritedFlatClauseReason(atomId: Int): IntArray? {
        val atoms = state.atoms
        val v = atoms.intVar[atomId]
        val k = atoms.threshold[atomId]
        val truth = state.atomCurrentTruth(atomId) ?: return null
        val kind = atoms.kind[atomId]
        return if (kind == AtomKind.EQ) {
            val d = state.intDomains[v]
            if (!truth && (state.holeHistHas(v, k) || k in d.min..d.max)) state.holeReasonFor(v, k) else null
        } else {
            val lower = if (kind == AtomKind.GE) truth else !truth
            val bound = if (kind == AtomKind.GE) (if (truth) k else k - 1) else (if (truth) k else k + 1)
            val next = if (state.undoLogging) state.boundHistory.movesBefore(v, bound, lower) else 0
            val i = if (next == 0) -1 else state.boundHistory.movePosition(v, next)
            when {
                next == 0 -> null
                i >= 0 -> if (lower) state.undo.minAnt[i] else state.undo.maxAnt[i]
                lower -> state.intMinAntecedents[v]
                else -> state.intMaxAntecedents[v]
            }
        }
    }

    override val denseLevels: IntArray?
        get() = if (state.problem.numIntVars == 0) booleanReasons.denseLevels else null

    override val denseBinaryAntecedents: IntArray?
        get() = if (state.problem.numIntVars == 0) booleanReasons.denseBinaryAntecedents else null

    override fun levelOf(v: Int): Int {
        val numBoolVars = state.numBoolVars
        return if (v < numBoolVars) {
            booleanReasons.levelAt(v)
        } else {
            cachedAtomLevel(v - numBoolVars)
        }
    }

    private fun noteResolvedClauseUse(pivot: Int, slice: ReasonSlice) {
        if (pivot < 0) return
        val numBools = state.numBoolVars
        if (pivot < numBools) {
            val fid = booleanReasons.factorAt(pivot)
            if (fid < state.problem.numFactors) return
            state.noteLearnedUse(fid)
            val extraLevel = if (booleanReasons.antecedentsAt(pivot) != null) booleanReasons.levelAt(pivot) else 0
            recomputeLearnedLbd(fid, slice.data, slice.start, slice.end, extraLevel)
            return
        }
        val atomId = pivot - numBools
        if (atomId < state.atoms.lvl.size && state.atoms.lvl[atomId] >= 0) {
            val raw = state.atoms.ant[atomId]
            if (isFlatClauseLazyReason(raw)) {
                val fid = state.baseFactorCount + flatClauseLazyIndex(checkNotNull(raw))
                state.noteLearnedUse(fid)
                val extraLevel = if (slice.excludedVar >= 0) 0 else levelOf(pivot)
                recomputeLearnedLbd(fid, slice.data, slice.start, slice.end, extraLevel = extraLevel)
            }
        }
    }

    private inline fun lowerLearnedLbd(fid: Int, recompute: () -> Int) {
        val learnedIndex = fid - state.problem.numFactors
        val count = state.learnedPolicy.size
        if (learnedIndex !in 0 until count) return
        val oldLbd = state.learnedClauseLbd(learnedIndex)
        if (oldLbd <= LEARNED_LBD_RECOMPUTE_FLOOR) return
        val newLbd = recompute()
        if (newLbd < oldLbd) state.updateLearnedLbdIfBetter(fid, newLbd)
    }

    private fun recomputeBinaryLearnedLbd(fid: Int, pivot: Int, antVar: Int) = lowerLearnedLbd(fid) {
        val levels = booleanReasons.denseLevels
        val l0 = levels?.get(pivot) ?: levelOf(pivot)
        val l1 = levels?.get(antVar) ?: levelOf(antVar)
        when {
            l0 > 0 && l1 > 0 -> if (l0 == l1) 1 else 2
            l0 > 0 || l1 > 0 -> 1
            else -> 0
        }
    }

    private fun recomputeLearnedLbd(fid: Int, data: IntArray, start: Int, end: Int, extraLevel: Int = 0) =
        lowerLearnedLbd(fid) { computeSliceLbd(data, start, end, extraLevel) }

    private fun computeSliceLbd(data: IntArray, start: Int, end: Int, extraLevel: Int): Int {
        val denseLevels = if (state.problem.numIntVars == 0) booleanReasons.denseLevels else null
        return lbdScratch.countDistinctLevels(
            count = end - start,
            minLevel = 1,
            extraLevel = extraLevel,
        ) { i ->
            val v = Lit.variable(data[start + i])
            if (denseLevels != null) denseLevels[v] else levelOf(v)
        }
    }

    // Atoms materialized mid-analysis lie past the memo arrays and fall through to the direct call.
    private fun cachedAtomLevel(id: Int): Int {
        if (id >= atomLevelMemo.size) return state.atomLevelForConflict(id)
        if (id in cachedLevels) return atomLevelMemo[id]
        val lv = state.atomLevelForConflict(id)
        atomLevelMemo[id] = lv
        cachedLevels.add(id)
        return lv
    }
}

@InternalKlauseApi
val PropagationResult.Unsat.learnedClause: ConflictAnalyzer.AnalysisResult?
    get() = learnedClausePayload as? ConflictAnalyzer.AnalysisResult
