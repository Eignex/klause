package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.numeric.toLongOrNull
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.round

@InternalKlauseApi
sealed interface SpatialWitnessOutcome {
    @InternalKlauseApi
    data class Accepted(
        val objective: Double,
        val exactObjective: BigFraction?,
        val witness: Any,
    ) : SpatialWitnessOutcome {
        fun feasible(canCloseLeaf: Boolean) =
            BnbIncumbentCheck.Feasible(objective, exactObjective, witness, canCloseLeaf)
    }

    @InternalKlauseApi
    data object Rejected : SpatialWitnessOutcome

    // The checker decided every constraint, and the point violates one or improves nothing.
    @InternalKlauseApi
    data object Refuted : SpatialWitnessOutcome
}

@InternalKlauseApi
fun interface SpatialWitnessChecker {
    fun check(
        point: DoubleArray,
        exactPoint: List<BigFraction>?,
        stop: ExecutionControl,
    ): SpatialWitnessOutcome
}

// Half the Long range, which keeps both sides of a split representable.
private const val MAX_INTEGER_PIVOT = 4611686018427387904.0

// The largest value of the lower child, or null when no Long split leaves both children smaller than [box].
@InternalKlauseApi
fun integerSplit(box: RealBox, pivot: Double): Long? {
    if (!pivot.isFinite() || abs(pivot) >= MAX_INTEGER_PIVOT) return null
    val below = floor(pivot).toLong()
    return below.takeIf { it.toDouble() < box.upper && (it + 1L).toDouble() > box.lower }
}

// Optional discrete-propagation trail synchronized with a spatial B&B tree.
@InternalKlauseApi
interface BnbDiscreteTrail : AutoCloseable {
    fun holdsNode(node: BnbNode): Boolean
    fun syncTo(node: BnbNode, stop: ExecutionControl): Boolean?
    fun applyBounds(changes: List<BnbBoundChange>): Boolean?
    fun retainPins()
    fun boolValue(boolVarId: Int): Boolean?
    fun intMin(intVarId: Int): Long
    fun intMax(intVarId: Int): Long
}

@InternalKlauseApi
data class SpatialCutLimits(
    val defaultRootCutRounds: Int,
    val maxRootCuts: Int,
    val maxRootCutsPerRound: Int,
    val rootCutRoundWorkLimit: Long,
    val cutTailingOffRelative: Double,
)

// Shared spatial branch-and-bound scaffolding over a SpatialExpressionGraph.
@Suppress("LongParameterList", "TooManyFunctions")
@InternalKlauseApi
abstract class SpatialBnbAdapterBase(
    val graph: SpatialExpressionGraph,
    protected val witnessChecker: SpatialWitnessChecker,
    protected val satisfactionOnly: Boolean,
    protected val discreteSource: Boolean,
    protected val integralityTolerance: Double,
    protected val maxTangentRoundsPerNode: Int,
    protected val maxObbtColumnsPerNode: Int,
    protected val tuning: BnbTuning,
    protected val cutLimits: SpatialCutLimits,
) : BnbLpAdapter, AutoCloseable {

    protected val nodeBoxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    protected val hasDiscreteColumns: Boolean = graph.columns.any { it.kind != BnbColumnKind.REAL }
    protected var pseudocosts: PseudocostStore? = null
    protected val maxLpBits = tuning.spatialMaxLpBits
    protected open val hasOperatorResidualSlack: Boolean get() = false
    protected open val strictBoundaryMargin: Double get() = SPATIAL_STRICT_BOUNDARY_MARGIN_FLOOR
    protected abstract val hasQuadraticStructure: Boolean
    protected val rootBqpSeen = HashSet<String>()
    protected val rootRltSeen = HashSet<String>()
    private val opRefreshScratch = BooleanArray(graph.ops.size)
    protected var emittedRootEstimators: Boolean = false
        private set
    protected var globalTangentsAdded: Long = 0L

    var lastConflictColumn: Int? = null
        protected set
    var spatialSplits: Long = 0L
        protected set
    var tangentCutsAdded: Long = 0L
        protected set
    var fbbtConflicts: Long = 0L
        protected set
    var lpRefutations: Long = 0L
        protected set

    override val numColumns: Int get() = graph.numColumns
    override val integralObjective: Boolean = false

    override fun columnKind(column: Int): BnbColumnKind = graph.columns[column].kind

    override fun columnLower(column: Int): Double = nodeBoxes[column].lower

    override fun columnUpper(column: Int): Double = nodeBoxes[column].upper

    override fun isSatisfactionComplete(): Boolean = satisfactionOnly

    override fun attachPseudocosts(store: PseudocostStore) {
        pseudocosts = store
    }

    override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult =
        solveNodeLp(node, warm, stop) { false }

    protected abstract fun isColumnBounded(col: Int): Boolean

    protected abstract fun violationTolerance(scale: Double): Double

    // Whether bounded real column [candidate] is splittable and strictly preferred over [best] (`best < 0` when none).
    protected abstract fun isBetterBoundedColumn(candidate: Int, best: Int, primal: DoubleArray): Boolean

    protected abstract fun splitBoundedRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch?

    protected abstract fun splitOpenRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch?

    protected abstract fun probeColumnObbt(col: Int, stop: ExecutionControl): List<BnbBoundChange>?

    protected abstract fun lpColumnBounds(
        col: Int,
        onLower: (BigFraction, Boolean) -> Unit,
        onUpper: (BigFraction, Boolean) -> Unit,
    )

    protected open fun toIntegerBound(value: BigFraction, upper: Boolean, strict: Boolean): BigFraction = when {
        strict && value.isInteger -> if (upper) value - BigFraction.ONE else value + BigFraction.ONE
        upper -> value.floor()
        else -> value.ceil()
    }

    protected abstract fun extraIntegerBounds(
        col: Int,
        tightenLower: (BigFraction) -> Unit,
        tightenUpper: (BigFraction) -> Unit,
    )

    protected abstract fun tightenedLower(col: Int): BigFraction?

    protected abstract fun tightenedUpper(col: Int): BigFraction?

    protected abstract fun buildNodeEstimatorRows(
        opMask: BooleanArray?,
        stop: ExecutionControl,
        deferUnfixed: Boolean,
    ): List<BnbLocalRow>

    protected abstract fun separateViolatedTangents(
        rows: MutableList<BnbLocalRow>,
        nodeDepth: Int,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        stop: ExecutionControl,
    )

    protected abstract fun separateQuadraticCutRows(
        rows: MutableList<BnbLocalRow>,
        primal: DoubleArray,
        globalCut: Boolean,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
    )

    protected abstract fun separateMipRootCutRows(
        rows: MutableList<BnbLocalRow>,
        res: BnbNodeLpResult.Optimal,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
    )

    // Appends cut rows to the active node LP and records cut stats; returns a terminal LP result if rejected.
    protected abstract fun appendNodeCutRows(
        cuts: List<BnbLocalRow>,
        iterations: Int,
        stop: ExecutionControl,
    ): BnbNodeLpResult?

    protected fun recordFbbtConflict(column: Int): BnbPropagationOutcome.Infeasible {
        fbbtConflicts++
        lastConflictColumn = column
        return BnbPropagationOutcome.Infeasible()
    }

    protected abstract fun tryIntegralPrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible?

    protected abstract fun tryFractionalDiscretePrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible?

    protected open fun canSeparateMipAtRoot(): Boolean = hasDiscreteColumns

    protected open fun checkPreCutWitness(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): Boolean = false

    protected open val usesLazyMcCormick: Boolean get() = false

    protected open fun separateLazyMcCormickRows(
        rows: MutableList<BnbLocalRow>,
        primal: DoubleArray,
        globalCut: Boolean,
        maxCuts: Int,
        stop: ExecutionControl,
    ) = Unit

    protected open fun canRunRootBoundedObbt(): Boolean = false

    protected open fun runRootBoundedObbt(
        node: BnbNode,
        current: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult = current

    protected open fun exactPrimalOf(result: BnbNodeLpResult.Optimal): List<BigFraction>? = null

    protected open fun takePreCutWitness(): BnbIncumbentCheck.Feasible? = null

    protected open fun opensPastFiniteValues(): Boolean = false

    protected open fun hasViolatedUnfixedGuardedRow(primal: DoubleArray): Boolean = false

    protected open fun findUnfixedGuardedActivatorBranch(node: BnbNode, primal: DoubleArray): BnbBranch? = null

    protected open fun unresolvedOrRetryYieldedLp(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck = unresolvedLeaf(node, result)

    private inner class CutRoundState(private val initial: BnbNodeLpResult.Optimal) {
        var current: BnbNodeLpResult.Optimal = initial
        var iterations: Int = 0
        var finished: Boolean = false
        private var bestBound = initial.certifiedBound
        private var bestExactBound = initial.exactBound
        private var refined = false

        fun resolve(node: BnbNode, cuts: List<BnbLocalRow>, stop: ExecutionControl): BnbNodeLpResult? =
            appendNodeCutRows(cuts, iterations, stop) ?: absorb(solveNodeLp(node, current.basis, stop), stop)

        fun absorb(next: BnbNodeLpResult, stop: ExecutionControl): BnbNodeLpResult? {
            when (next) {
                is BnbNodeLpResult.Infeasible ->
                    return BnbNodeLpResult.Infeasible(next.exactCertified, next.evidence, iterations + next.iterations)
                is BnbNodeLpResult.Indeterminate -> {
                    iterations += next.iterations
                    if (stop() || next.paused) {
                        return BnbNodeLpResult.Indeterminate(
                            paused = next.paused,
                            reason = next.reason,
                            iterations = iterations,
                        )
                    }
                    finished = true
                }
                is BnbNodeLpResult.Optimal -> {
                    next.exactBound?.let { ex ->
                        if (bestExactBound == null || ex > bestExactBound!!) bestExactBound = ex
                    }
                    if (next.isFallback || next.primal.size < graph.numColumns) {
                        iterations += next.iterations
                        if (next.certifiedBound.isFinite() && next.certifiedBound > bestBound) {
                            bestBound = next.certifiedBound
                        }
                        finished = true
                    } else adopt(next)
                }
                is BnbNodeLpResult.Unbounded -> {
                    iterations += next.iterations
                    finished = true
                }
            }
            return null
        }

        fun adopt(next: BnbNodeLpResult.Optimal) {
            iterations += next.iterations
            if (next.certifiedBound.isFinite() && next.certifiedBound > bestBound) bestBound = next.certifiedBound
            current = next
            refined = true
        }

        fun result(): BnbNodeLpResult.Optimal =
            if (!refined && bestBound == initial.certifiedBound && bestExactBound == initial.exactBound) initial
            else BnbNodeLpResult.Optimal(
                current.objective, bestBound, bestExactBound, current.primal, current.duals,
                current.basis, iterations, current.exactEvidence, current.isFallback,
            )
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (initial.isFallback || initial.primal.size < graph.numColumns || stop()) return initial
        if (discreteSource && isFixedDiscretePoint()) return initial
        val maxRounds = cutLimits.defaultRootCutRounds
        val lazyCap = tuning.spatialLazyMcCormickMaxCutsPerRound
        val lazy = usesLazyMcCormick
        val maxRootCuts = if (lazy) maxOf(cutLimits.maxRootCuts, maxRounds * lazyCap) else cutLimits.maxRootCuts
        val maxPerRound = if (lazy) maxOf(cutLimits.maxRootCutsPerRound, lazyCap) else cutLimits.maxRootCutsPerRound
        val canSeparateMip = canSeparateMipAtRoot()
        val canRunBoundedObbt = canRunRootBoundedObbt()
        val hasQuadratic = hasQuadraticStructure
        if (maxRounds <= 0 || maxPerRound <= 0 || maxRootCuts <= 0 ||
            (!hasQuadratic && !lazy && !canSeparateMip && !canRunBoundedObbt)
        ) {
            return initial
        }
        if (checkPreCutWitness(node, initial, stop)) return initial
        val roundWorkLimit = cutLimits.rootCutRoundWorkLimit
        val rounds = CutRoundState(initial)
        var totalAdded = 0
        var stalledRounds = 0
        if (hasQuadratic || lazy || canSeparateMip) {
            for (round in 0 until maxRounds) {
                val roundCap = minOf(maxPerRound, maxRootCuts - totalAdded)
                if (stop() || roundCap <= 0) break
                val cuts = ArrayList<BnbLocalRow>()
                val point = rounds.current
                if (lazy) separateLazyMcCormickRows(cuts, point.primal, true, minOf(roundCap, lazyCap), stop)
                val tangents = cuts.size
                if (hasQuadratic && tangents < roundCap && !stop()) {
                    separateQuadraticCutRows(cuts, point.primal, true, roundCap - tangents, roundWorkLimit, stop)
                }
                if (canSeparateMip && cuts.size < roundCap && !stop()) {
                    separateMipRootCutRows(cuts, point, roundCap - cuts.size, roundWorkLimit, stop)
                }
                if (cuts.isEmpty()) break
                totalAdded += cuts.size
                tangentCutsAdded += tangents
                val prevObjective = point.objective
                rounds.resolve(node, cuts, stop)?.let { return it }
                if (rounds.finished) break
                val objective = rounds.current.objective
                if (!satisfactionOnly && prevObjective.isFinite() && objective.isFinite()) {
                    if (objective - prevObjective <= cutLimits.cutTailingOffRelative * maxOf(1.0, abs(prevObjective))) {
                        if (++stalledRounds >= 2) break
                    } else stalledRounds = 0
                }
            }
        }
        if (canRunBoundedObbt && !rounds.current.isFallback && !stop()) {
            val obbt = runRootBoundedObbt(node, rounds.current, stop)
            if (obbt !is BnbNodeLpResult.Optimal) rounds.absorb(obbt, stop)?.let { return it }
            else if (obbt !== rounds.current) rounds.adopt(obbt)
        }
        return rounds.result()
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun separateNodeCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (initial.isFallback || initial.primal.size < graph.numColumns || maxTangentRoundsPerNode <= 0) return initial
        if (discreteSource && isFixedDiscretePoint()) return initial
        if (checkPreCutWitness(node, initial, stop)) return initial
        val rounds = CutRoundState(initial)
        for (round in 0 until maxTangentRoundsPerNode) {
            if (stop()) return cancelledNodeLp(rounds.iterations)
            val point = rounds.current
            val cuts = ArrayList<BnbLocalRow>()
            separateViolatedTangents(cuts, node.depth, point.primal, exactPrimalOf(point), stop)
            if (usesLazyMcCormick && !stop()) {
                val cap = tuning.spatialLazyMcCormickMaxCutsPerRound
                separateLazyMcCormickRows(cuts, point.primal, node.depth == 0, cap, stop)
            }
            val tangents = cuts.size
            if (round == 0 && node.depth in 1..tuning.spatialNodeBqpRltMaxDepth &&
                tuning.spatialNodeBqpRltMaxCuts > 0 && hasQuadraticStructure && !stop()
            ) {
                separateQuadraticCutRows(
                    cuts, point.primal, false, tuning.spatialNodeBqpRltMaxCuts, cutLimits.rootCutRoundWorkLimit, stop,
                )
            }
            if (cuts.isEmpty()) break
            tangentCutsAdded += tangents
            rounds.resolve(node, cuts, stop)?.let { return it }
            if (rounds.finished) break
        }
        return rounds.result()
    }

    override fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? {
        // 1. Branch an unfixed guarded-row activator first so conditional/disjunctive constraints activate
        //    and bound otherwise-unconstrained coordinates before splitting open continuous domains.
        findUnfixedGuardedActivatorBranch(node, result.primal)?.let { return it }

        // 2. Try OBBT on open nonlinear arguments to close unbounded sides.
        val obbtChanges = runObbtOnOpenNonlinearColumns(stop) ?: return buildInfeasibleObbtBranch(0)
        if (obbtChanges.isNotEmpty()) return tightenedBranch(node, obbtChanges)
        // 3. Otherwise split an open nonlinear argument at a finite pivot (0 or LP coordinate).
        for (col in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[col]) continue
            if (isColumnBounded(col)) continue
            if (graph.columns[col].kind == BnbColumnKind.INTEGER) {
                val box = nodeBoxes[col]
                val p = result.primal.getOrElse(col) { 0.0 }
                val below = openIntegerSplit(col, box, p) ?: continue
                return integerSplitBranch(node, col, below + 0.5, below, BnbBranchSource.ADAPTER)
            }
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            splitOpenRealColumn(node, col, result.primal)?.let { return it }
        }
        return null
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        takePreCutWitness()?.let { return it }
        if (stop()) return BnbIncumbentCheck.Indeterminate(TerminationReason.Cancelled)
        checkFixedDiscretePoint(stop)?.let { return it }
        val currentPrimal = result.primal
        val currentExactPrimal = exactPrimalOf(result)

        // 1. Inspect discrete integrality and check original-source witnesses (primal + repaired).
        val discreteInfo = inspectDiscreteFractionality(currentPrimal)
        var nonClosingIncumbent: BnbIncumbentCheck.Feasible? = null
        if (currentPrimal.size >= graph.numColumns) {
            val candidate = if (discreteInfo.allIntegral) {
                tryIntegralPrimalCandidates(node, currentPrimal, currentExactPrimal, result, stop)
            } else {
                tryFractionalDiscretePrimalCandidates(node, currentPrimal, result, stop)
            }
            if (candidate != null) {
                if (candidate.canCloseLeaf || satisfactionOnly) return candidate
                nonClosingIncumbent = candidate
            }
        }

        fun finish(next: BnbIncumbentCheck): BnbIncumbentCheck {
            val inc = nonClosingIncumbent ?: return next
            return inc.copy(followUp = next)
        }

        if (opensPastFiniteValues()) {
            return finish(unresolvedOrRetryYieldedLp(node, result, stop))
        }

        // 2. Branch on any unfixed guarded-row activator whose guarded row is currently violated,
        //    so discrete guards (e.g. float_ne selectors) are never starved behind unrelated nonlinear splits.
        if (discreteInfo.allIntegral && hasViolatedUnfixedGuardedRow(currentPrimal)) {
            findUnfixedGuardedActivatorBranch(node, currentPrimal)?.let {
                return finish(BnbIncumbentCheck.NeedsBranching(it))
            }
        }

        // 3. Evaluate nonlinear operator violations and choose between spatial real split and discrete split.
        val violation = findWorstNonlinearViolation(currentPrimal, stop)
        val hasRealViolation = violation != null && violation.violation > violationTolerance(violation.scale)

        // Spatial branching NEVER waits for finite coordinates to be pinned:
        // when both discrete fractionality and nonlinear real violation exist, interleave them based on
        // normalized violation vs discrete fractionality (and depth parity tie-break).
        val preferSpatialNow = when {
            !hasRealViolation -> false
            discreteInfo.allIntegral -> true
            violation.normalizedViolation > discreteInfo.maxFractionality -> true
            violation.normalizedViolation > 1e-2 && (node.depth and 1) == 1 -> true
            else -> false
        }

        if (preferSpatialNow && violation != null) {
            buildSpatialBranchForViolation(node, violation, currentPrimal, stop)?.let {
                return finish(BnbIncumbentCheck.NeedsBranching(it))
            }
            if (!discreteInfo.allIntegral) return finish(BnbIncumbentCheck.NeedsBranching(null))
            findAnySplittableNonlinearBranch(node, currentPrimal)?.let {
                return finish(BnbIncumbentCheck.NeedsBranching(it))
            }
            // Minimum box width or uncloseable open side -> unresolved leaf, never silently prune.
            return finish(unresolvedOrRetryYieldedLp(node, result, stop))
        }
        if (!discreteInfo.allIntegral) return finish(BnbIncumbentCheck.NeedsBranching(null))
        // Discrete coordinates integral and nonlinear ops within tolerance, yet source check failed.
        val nextBranch = findUnfixedGuardedActivatorBranch(node, currentPrimal)
            ?: findAnySplittableNonlinearBranch(node, currentPrimal)
            ?: fallbackBranch(node, result, stop)
        return finish(
            if (nextBranch != null) BnbIncumbentCheck.NeedsBranching(nextBranch)
            else unresolvedOrRetryYieldedLp(node, result, stop),
        )
    }

    protected fun isFixedDiscretePoint(): Boolean {
        for (col in 0 until graph.numColumns) {
            if (graph.columns[col].kind == BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (!box.isPoint || abs(box.lower) > MAX_EXACT_INTEGER_DOUBLE) return false
        }
        return true
    }

    // Relaxation slack and rounding can keep the bound of a single remaining point below its value, or keep a point
    // that a constraint outside the relaxation forbids. The source check settles both.
    private fun checkFixedDiscretePoint(stop: ExecutionControl): BnbIncumbentCheck? {
        if (!discreteSource) return null
        val point = DoubleArray(graph.numColumns)
        for (col in 0 until graph.numColumns) {
            val box = nodeBoxes[col]
            if (graph.columns[col].kind == BnbColumnKind.REAL) {
                point[col] = if (box.isBounded) box.midpoint() else 0.0
            } else {
                // Doubles hold every integer up to this magnitude, so a point box names one value.
                if (!box.isPoint || abs(box.lower) > MAX_EXACT_INTEGER_DOUBLE) return null
                point[col] = box.lower
            }
        }
        return when (val outcome = witnessChecker.check(point, null, stop)) {
            is SpatialWitnessOutcome.Accepted -> outcome.feasible(canCloseLeaf = true)
            SpatialWitnessOutcome.Refuted -> BnbIncumbentCheck.Infeasible
            SpatialWitnessOutcome.Rejected -> null
        }
    }

    protected fun unresolvedLeaf(node: BnbNode, result: BnbNodeLpResult.Optimal) = BnbIncumbentCheck.UnresolvedLeaf(
        bound = maxOf(node.dualBound, result.certifiedBound),
        exactBound = result.exactBound ?: node.exactDualBound,
        reason = TerminationReason.RepresentationDeclined,
    )

    override fun fallbackBranch(node: BnbNode, result: BnbNodeLpResult.Optimal, stop: ExecutionControl): BnbBranch? {
        // First check unfixed discrete columns.
        for (col in 0 until graph.numColumns) {
            val kind = graph.columns[col].kind
            if (kind == BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            val p = result.primal.getOrElse(col) { 0.0 }
            if (!box.isBounded) {
                val fl = openIntegerSplit(col, box, p) ?: continue
                return integerSplitBranch(node, col, fl + 0.5, fl, BnbBranchSource.FALLBACK)
            }
            if (box.upper - box.lower >= 1.0 - integralityTolerance) {
                val mid = boundedIntegerSplit(col, box, box.midpoint()) ?: continue
                return integerSplitBranch(node, col, mid + 0.5, mid, BnbBranchSource.FALLBACK)
            }
        }
        // Otherwise split any splittable nonlinear real argument (never purely linear real columns).
        return findAnySplittableNonlinearBranch(node, result.primal)
    }

    override fun createIntegerChildren(
        node: BnbNode,
        split: BranchSelection.Split,
        objective: Double,
    ): List<BnbBranchChild> = split.children(objective, node.adapterState, node.adapterState, node.dualBoundCap)

    protected fun splitInteger(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        downEstimate: Double,
        upEstimate: Double,
        preferUpper: Boolean,
    ): List<BnbBranchChild> = integerBranchChildren(
        column = column,
        floorValue = floorValue,
        fraction = (value - floorValue.toDouble()).coerceIn(0.0, 1.0),
        preferUpper = preferUpper,
        downState = node.adapterState,
        upState = node.adapterState,
        downEstimate = downEstimate,
        upEstimate = upEstimate,
        dualBoundCap = node.dualBoundCap,
    )

    protected fun integerSplitBranch(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        source: BnbBranchSource,
    ) = BnbBranch(
        children = splitInteger(node, column, value, floorValue, node.dualBound, node.dualBound, preferUpper = false),
        source = source,
        column = column,
    )

    protected fun buildFeasibleOutcome(
        node: BnbNode,
        accepted: SpatialWitnessOutcome.Accepted,
        res: BnbNodeLpResult.Optimal,
        isExactPoint: Boolean,
    ): BnbIncumbentCheck.Feasible {
        val effectiveBound = maxOf(node.dualBound, res.certifiedBound)
        val nodeExact = node.exactDualBound
        val resExact = res.exactBound
        val effectiveExact = if (resExact == null ||
            (nodeExact != null && nodeExact >= resExact)) nodeExact else resExact
        val canClose = satisfactionOnly ||
            (isExactPoint && effectiveExact != null && accepted.exactObjective != null &&
                effectiveExact >= accepted.exactObjective) ||
            (effectiveBound.isFinite() &&
                closesGap(accepted.objective, accepted.exactObjective, effectiveBound, effectiveExact))
        return accepted.feasible(canClose)
    }

    protected fun tryWitness(
        point: DoubleArray,
        exactPoint: List<BigFraction>?,
        stop: ExecutionControl,
    ): SpatialWitnessOutcome.Accepted? =
        witnessChecker.check(point, exactPoint, stop) as? SpatialWitnessOutcome.Accepted

    protected fun nudgeOffStrictBoundaries(primal: DoubleArray): DoubleArray? {
        var changed = false
        val out = primal.copyOf()
        val tol = strictBoundaryMargin
        for (col in 0 until graph.numColumns) {
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (box.isEmpty || box.isPoint) continue
            val v = out[col]
            if (graph.columns[col].strictLower && box.lower.isFinite() && v <= box.lower + tol) {
                out[col] = if (box.upper.isFinite()) box.midpoint() else box.lower + 1.0
                changed = true
            } else if (graph.columns[col].strictUpper && box.upper.isFinite() && v >= box.upper - tol) {
                out[col] = if (box.lower.isFinite()) box.midpoint() else box.upper - 1.0
                changed = true
            }
        }
        fun rowActivity(row: SpatialLinearRow): Double {
            var act = 0.0
            for (k in row.columns.indices) act += row.coefficients[k] * out[row.columns[k]]
            return act
        }
        fun nudgeStrictRow(row: SpatialLinearRow) {
            if (!row.strictLower && !row.strictUpper) return
            val act = rowActivity(row)
            val needUp = row.strictLower && row.lower.isFinite() && act <= row.lower + tol
            val needDown = row.strictUpper && row.upper.isFinite() && act >= row.upper - tol
            if (!needUp && !needDown) return
            for (k in row.columns.indices) {
                val col = row.columns[k]
                val a = row.coefficients[k]
                val box = nodeBoxes[col]
                if (graph.columns[col].kind != BnbColumnKind.REAL || a == 0.0 || box.isEmpty || box.isPoint) continue
                val moveUp = (needUp && a > 0.0) || (needDown && a < 0.0)
                val target = if (moveUp) {
                    if (box.upper.isFinite()) 0.5 * (out[col] + box.upper) else out[col] + 1.0
                } else {
                    if (box.lower.isFinite()) 0.5 * (out[col] + box.lower) else out[col] - 1.0
                }
                if (target.isFinite() && target != out[col]) {
                    out[col] = target
                    changed = true
                }
            }
        }
        for (row in graph.linearRows) nudgeStrictRow(row)
        for (g in graph.guardedRows) {
            val box = nodeBoxes[g.activatorColumn]
            val p = out.getOrElse(g.activatorColumn) { 0.0 }
            if (!g.activeIn(box) && !g.activeAt(p)) continue
            val beforeChanged = changed
            nudgeStrictRow(g.row)
            // Flip an unfixed activator stuck on a strict boundary so its paired guarded row can nudge.
            if (changed == beforeChanged && box.lower < 0.5 && box.upper > 0.5 &&
                (g.row.strictLower || g.row.strictUpper)) {
                val act = rowActivity(g.row)
                if ((g.row.strictLower && g.row.lower.isFinite() && act <= g.row.lower) ||
                    (g.row.strictUpper && g.row.upper.isFinite() && act >= g.row.upper)
                ) {
                    out[g.activatorColumn] = if (p >= 0.5) 0.0 else 1.0
                    changed = true
                }
            }
        }
        if (changed) {
            for (g in graph.guardedRows) {
                if (g.activeIn(nodeBoxes[g.activatorColumn]) || g.activeAt(out.getOrElse(g.activatorColumn) { 0.0 })) {
                    nudgeStrictRow(g.row)
                }
            }
        }
        return if (changed) out else null
    }

    protected fun roundDiscreteAndRepair(primal: DoubleArray, stop: ExecutionControl): DoubleArray? {
        val rounded = primal.copyOf(graph.numColumns)
        for (c in 0 until graph.numColumns) {
            val spec = graph.columns[c]
            if (spec.kind == BnbColumnKind.REAL) continue
            val v = rounded[c]
            if (!v.isFinite()) return null
            val r = round(v).coerceIn(nodeBoxes[c].lower, nodeBoxes[c].upper)
            if (abs(r - round(r)) > integralityTolerance) return null
            rounded[c] = r
        }
        return graph.repairForwardNumerical(rounded, stop)
    }

    @InternalKlauseApi
    protected data class DiscreteFractionalInfo(val allIntegral: Boolean, val maxFractionality: Double)

    protected fun inspectDiscreteFractionality(primal: DoubleArray): DiscreteFractionalInfo {
        if (primal.size < graph.numColumns) {
            val hasUnfixedDiscrete = (0 until graph.numColumns).any { c ->
                graph.columns[c].kind != BnbColumnKind.REAL &&
                    (!nodeBoxes[c].isBounded || nodeBoxes[c].upper - nodeBoxes[c].lower > integralityTolerance)
            }
            return DiscreteFractionalInfo(!hasUnfixedDiscrete, if (hasUnfixedDiscrete) 0.5 else 0.0)
        }
        var maxFrac = 0.0
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind == BnbColumnKind.REAL) continue
            val v = primal[c]
            if (!v.isFinite()) return DiscreteFractionalInfo(false, 0.5)
            val dist = abs(v - round(v))
            if (dist > maxFrac) maxFrac = dist
        }
        return DiscreteFractionalInfo(maxFrac <= integralityTolerance, maxFrac)
    }

    private data class OpViolation(
        val opIndex: Int,
        val violation: Double,
        val scale: Double,
        val normalizedViolation: Double,
    )

    private fun findWorstNonlinearViolation(primal: DoubleArray, stop: ExecutionControl): OpViolation? {
        if (primal.size < graph.numColumns) return null
        var best: OpViolation? = null
        for ((idx, op) in graph.ops.withIndex()) {
            val argBoxes = List(op.arguments.size) { k ->
                val v = primal[op.arguments[k]]
                if (v.isFinite()) RealBox.point(v) else nodeBoxes[op.arguments[k]]
            }
            val img = NonlinearFunctionTable.forwardNumerical(op.operator, argBoxes) { stop.charge(1L) }
            val y = primal[op.result]
            val viol = when {
                !y.isFinite() -> Double.POSITIVE_INFINITY
                img.isEmpty -> Double.POSITIVE_INFINITY
                y < img.lower -> img.lower - y
                y > img.upper -> y - img.upper
                else -> 0.0
            }
            if (viol <= 0.0) continue
            val quotientScale = if (op.quotientDivisorArg >= 0) {
                val divMag = abs(primal[op.quotientDivisorColumn])
                if (divMag > 0.0 && divMag < 1.0) divMag else 1.0
            } else {
                1.0
            }
            val effViol = viol / quotientScale
            val imgMag = if (img.lower.isFinite()) abs(img.lower) else 0.0
            val scale = maxOf(1.0, abs(y) / quotientScale, imgMag / quotientScale)
            val norm = effViol / scale
            if (best == null || norm > best.normalizedViolation) {
                best = OpViolation(idx, effViol, scale, norm)
            }
        }
        return best
    }

    private fun buildSpatialBranchForViolation(
        node: BnbNode,
        violation: OpViolation,
        primal: DoubleArray,
        stop: ExecutionControl,
    ): BnbBranch? {
        val op = graph.ops[violation.opIndex]
        var openCol = -1
        val bestCol = selectRealColumnIn(op.arguments.size, { op.arguments[it] }, primal) { open ->
            openCol = open
            true
        }
        return when {
            openCol >= 0 -> {
                val obbt = probeColumnObbt(openCol, stop)
                when {
                    obbt == null -> buildInfeasibleObbtBranch(openCol)
                    obbt.isNotEmpty() -> tightenedBranch(node, obbt, openCol)
                    else -> splitOpenRealColumn(node, openCol, primal)
                }
            }
            bestCol < 0 -> buildIntegerOperandSplitBranch(node, op, primal)
            else -> splitBoundedRealColumn(node, bestCol, primal)
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun buildIntegerOperandSplitBranch(node: BnbNode, op: SpatialOpNode, primal: DoubleArray): BnbBranch? {
        var bestCol = -1
        var bestSplit = 0L
        var bestWidth = -1.0
        for (arg in op.arguments) {
            if (graph.columns[arg].kind != BnbColumnKind.INTEGER) continue
            val b = nodeBoxes[arg]
            val p = primal.getOrElse(arg) { 0.0 }
            if (!b.isBounded) {
                val fl = openIntegerSplit(arg, b, p) ?: continue
                return integerSplitBranch(node, arg, fl + 0.5, fl, BnbBranchSource.ADAPTER)
            }
            val fl = boundedIntegerSplit(arg, b, p) ?: continue
            val w = b.width
            if (w >= 1.0 - integralityTolerance && w > bestWidth) {
                bestWidth = w
                bestCol = arg
                bestSplit = fl
            }
        }
        if (bestCol < 0) return null
        return integerSplitBranch(node, bestCol, bestSplit + 0.5, bestSplit, BnbBranchSource.ADAPTER)
    }

    private fun selectRealColumnIn(
        count: Int,
        column: (Int) -> Int,
        primal: DoubleArray,
        onOpen: (Int) -> Boolean,
    ): Int {
        var bestCol = -1
        for (index in 0 until count) {
            val col = column(index)
            if (!graph.isNonlinearArgument[col] || graph.columns[col].kind != BnbColumnKind.REAL) continue
            if (!isColumnBounded(col)) {
                if (onOpen(col)) return -1
            } else if (isBetterBoundedColumn(col, bestCol, primal)) {
                bestCol = col
            }
        }
        return bestCol
    }

    private fun exactIntegerBounds(col: Int): Pair<BigFraction?, BigFraction?> {
        var lo: BigFraction? = null
        var hi: BigFraction? = null
        fun tightenLo(v: BigFraction, strict: Boolean = false) {
            val b = toIntegerBound(v, upper = false, strict = strict)
            if (lo == null || b > lo!!) lo = b
        }
        fun tightenHi(v: BigFraction, strict: Boolean = false) {
            val b = toIntegerBound(v, upper = true, strict = strict)
            if (hi == null || b < hi!!) hi = b
        }
        lpColumnBounds(col, ::tightenLo, ::tightenHi)
        extraIntegerBounds(col, { tightenLo(it) }, { tightenHi(it) })
        if (graph.columns[col].kind == BnbColumnKind.BOOLEAN) {
            if (lo == null || lo!! < BigFraction.ZERO) lo = BigFraction.ZERO
            if (hi == null || hi!! > BigFraction.ONE) hi = BigFraction.ONE
        }
        return lo to hi
    }

    protected fun collectTightenedBounds(): List<BnbBoundChange> {
        val changes = ArrayList<BnbBoundChange>()
        for (c in 0 until graph.numColumns) {
            var curLo: BigFraction? = null
            var curHi: BigFraction? = null
            lpColumnBounds(c, { v, _ -> curLo = v }, { v, _ -> curHi = v })
            tightenedLower(c)?.takeIf { it.fitsSpatialLp() && (curLo == null || it > curLo!!) }
                ?.let { changes.add(BnbBoundChange(c, upper = false, it)) }
            tightenedUpper(c)?.takeIf { it.fitsSpatialLp() && (curHi == null || it < curHi!!) }
                ?.let { changes.add(BnbBoundChange(c, upper = true, it)) }
        }
        return changes
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    protected fun buildIncrementalEstimatorRows(
        refreshedCols: IntArrayList,
        stop: ExecutionControl,
        deferUnfixed: Boolean = false,
    ): List<BnbLocalRow> {
        if (graph.ops.isEmpty()) return emptyList()
        if (!emittedRootEstimators) return buildNodeEstimatorRows(null, stop, deferUnfixed = false)
        if (refreshedCols.isEmpty()) return emptyList()
        val mark = opRefreshScratch
        var markedAny = false
        for (k in 0 until refreshedCols.size) {
            val col = refreshedCols[k]
            for (opIdx in graph.opsByColumn[col]) {
                if (mark[opIdx]) continue
                val op = graph.ops[opIdx]
                // Only operand boxes affect estimators (Quotient also depends on its result box).
                if (op.operator == NonlinearOperator.Quotient || col != op.result || col in op.arguments) {
                    mark[opIdx] = true
                    markedAny = true
                }
            }
        }
        if (!markedAny) return emptyList()
        return try {
            buildNodeEstimatorRows(mark, stop, deferUnfixed = deferUnfixed)
        } finally {
            for (k in 0 until refreshedCols.size) {
                for (opIdx in graph.opsByColumn[refreshedCols[k]]) mark[opIdx] = false
            }
        }
    }

    @InternalKlauseApi
    protected inner class EstimatorBoxes<B : Any>(private val current: Array<B>) {
        private val synced = current.copyOf()
        private val depths = IntArrayList()
        private val columns = IntArrayList()
        private val previous = ArrayList<B>()

        fun popAbove(lcaDepth: Int) {
            while (depths.size > 0 && depths[depths.size - 1] > lcaDepth) {
                val last = depths.size - 1
                depths.removeAtSwap(last)
                synced[columns[last]] = previous.removeAt(last)
                columns.removeAtSwap(last)
            }
        }

        fun refreshedColumns(changed: (B, B) -> Boolean): IntArrayList {
            val cols = IntArrayList()
            if (!emittedRootEstimators || graph.ops.isEmpty()) return cols
            for (c in current.indices) {
                if (graph.opsByColumn[c].isNotEmpty() && changed(synced[c], current[c])) cols.add(c)
            }
            return cols
        }

        fun commit(depth: Int, refreshedCols: IntArrayList) {
            if (!emittedRootEstimators) {
                emittedRootEstimators = true
                current.copyInto(synced)
                return
            }
            for (k in 0 until refreshedCols.size) {
                val c = refreshedCols[k]
                if (depth > 0) {
                    depths.add(depth)
                    columns.add(c)
                    previous.add(synced[c])
                }
                synced[c] = current[c]
            }
        }
    }

    protected fun finishBoxSync(
        stop: ExecutionControl,
        deferUnfixed: Boolean,
        dualBoundCap: Double,
        extraRows: List<BnbLocalRow> = emptyList(),
        applyBounds: (List<BnbBoundChange>) -> BnbPropagationOutcome?,
        refreshedCols: () -> IntArrayList,
        applyRows: (List<BnbLocalRow>) -> BnbPropagationOutcome?,
        commit: (IntArrayList) -> Unit,
    ): BnbPropagationOutcome {
        val extraBounds = collectTightenedBounds()
        applyBounds(extraBounds)?.let { return it }
        val cols = refreshedCols()
        val opRows = buildIncrementalEstimatorRows(cols, stop, deferUnfixed)
        val estimatorRows = when {
            opRows.isEmpty() -> extraRows
            extraRows.isEmpty() -> opRows
            else -> opRows + extraRows
        }
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (estimatorRows.isNotEmpty()) applyRows(estimatorRows)?.let { return it }
        commit(cols)
        return BnbPropagationOutcome.Consistent(extraBounds, estimatorRows, dualBoundCap)
    }

    private fun boundedIntegerSplit(col: Int, box: RealBox, primalValue: Double): Long? {
        val (loExact, hiExact) = exactIntegerBounds(col)
        return boundedIntegerSplit(loExact, hiExact, box, primalValue)
    }

    @Suppress("ReturnCount")
    private fun boundedIntegerSplit(
        loExact: BigFraction?,
        hiExact: BigFraction?,
        box: RealBox,
        primalValue: Double,
    ): Long? {
        if (loExact != null && hiExact != null && loExact >= hiExact) return null
        val lo = loExact?.ceilLongOrNull()
        val hi = hiExact?.floorLongOrNull()
        if (lo != null && hi != null) {
            if (lo >= hi) return null
            val mid = (lo shr 1) + (hi shr 1) + (lo and hi and 1L)
            return floor(primalValue).toLongOrNull()?.takeIf { it in lo until hi } ?: mid
        }
        return integerSplit(box, primalValue)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
            ?: integerSplit(box, box.midpoint())?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
            ?: integerSplit(box, 0.0)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
    }

    @Suppress("ReturnCount")
    private fun openIntegerSplit(col: Int, box: RealBox, primalValue: Double): Long? {
        val (loExact, hiExact) = exactIntegerBounds(col)
        if (loExact != null && hiExact != null) return boundedIntegerSplit(loExact, hiExact, box, primalValue)
        chooseOpenSplitPoint(box, primalValue)?.let { pivot ->
            integerSplit(box, pivot)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }?.let { return it }
        }
        if (fitsExactIntegerSplit(0L, loExact, hiExact)) return 0L
        if (loExact != null) return loExact.ceilLongOrNull()?.takeIf { it < Long.MAX_VALUE }
        if (hiExact != null) return hiExact.floorLongOrNull()?.takeIf { it > Long.MIN_VALUE }?.let { it - 1L }
        return null
    }

    private fun fitsExactIntegerSplit(candidate: Long, loExact: BigFraction?, hiExact: BigFraction?): Boolean {
        if (candidate == Long.MAX_VALUE) return false
        val big = BigFraction.ofLong(candidate)
        return (loExact == null || big >= loExact) && (hiExact == null || big < hiExact)
    }

    private fun findAnySplittableNonlinearBranch(node: BnbNode, primal: DoubleArray): BnbBranch? {
        var openBranch: BnbBranch? = null
        val bestCol = selectRealColumnIn(graph.numColumns, { it }, primal) { open ->
            openBranch = splitOpenRealColumn(node, open, primal)
            openBranch != null
        }
        return openBranch ?: if (bestCol >= 0) splitBoundedRealColumn(node, bestCol, primal) else null
    }

    protected fun boxFraction(box: RealBox, pivot: Double): Double {
        if (!box.isBounded || !pivot.isFinite()) return 0.5
        val w = box.width
        val raw = if (w.isFinite()) {
            if (w > 0.0) (pivot - box.lower) / w else Double.NaN
        } else {
            val halfW = box.upper * 0.5 - box.lower * 0.5
            if (halfW.isFinite() && halfW > 0.0) (pivot * 0.5 - box.lower * 0.5) / halfW else Double.NaN
        }
        return if (raw.isFinite()) raw.coerceIn(0.1, 0.9) else 0.5
    }

    protected fun chooseOpenSplitPoint(box: RealBox, lpPoint: Double): Double? {
        val lo = box.lower
        val hi = box.upper
        val loMargin = if (lo.isFinite()) SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN * maxOf(1.0, abs(lo)) else 0.0
        val hiMargin = if (hi.isFinite()) SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN * maxOf(1.0, abs(hi)) else 0.0
        val lpInterior = lpPoint.isFinite() &&
            (!lo.isFinite() || lpPoint >= lo + loMargin) &&
            (!hi.isFinite() || lpPoint <= hi - hiMargin)
        val near = lpPoint.coerceIn(-SPATIAL_OPEN_SPLIT_MAX_PIVOT, SPATIAL_OPEN_SPLIT_MAX_PIVOT)
        val candidate = when {
            lpInterior && near > lo && near < hi -> near
            !lo.isFinite() && !hi.isFinite() -> 0.0
            !lo.isFinite() -> if (hi > 0.0) 0.0 else hi - maxOf(1.0, abs(hi))
            !hi.isFinite() -> if (lo < 0.0) 0.0 else lo + maxOf(1.0, abs(lo))
            else -> box.midpoint()
        }
        return candidate.takeIf { it.isFinite() && it > lo && it < hi }
    }

    protected fun buildExactRealSplitBranch(
        node: BnbNode,
        column: Int,
        exactPivot: BigFraction,
        preferLeft: Boolean,
    ): BnbBranch {
        val fraction = boxFraction(nodeBoxes[column], exactPivot.toDouble())
        val ps = pseudocosts
        val baseBound = node.dualBound
        val downEst = if (ps != null && baseBound.isFinite()) {
            baseBound + ps.estimatedDownGain(column, fraction)
        } else Double.NaN
        val upEst = if (ps != null && baseBound.isFinite()) {
            baseBound + ps.estimatedUpGain(column, fraction)
        } else Double.NaN
        fun child(upper: Boolean) = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper, exactPivot)),
            adapterState = node.adapterState,
            preferred = upper == preferLeft,
            branchColumn = column,
            branchUpper = upper,
            branchFraction = fraction,
            estimatedBound = if (upper) downEst else upEst,
            dualBoundCap = node.dualBoundCap,
        )
        spatialSplits++
        return BnbBranch(listOf(child(true), child(false)), BnbBranchSource.ADAPTER, column)
    }

    protected inline fun <T> sortedLpTerms(
        merged: MutableIntObjectMap<BigFraction>,
        negate: Boolean = false,
        make: (Int, BigFraction) -> T,
    ): List<T>? {
        if (merged.isEmpty()) return null
        val cols = merged.sortedKeys()
        if (cols.any { !merged.getValue(it).fitsSpatialLp() }) return null
        return List(cols.size) { i ->
            val col = cols[i]
            val v = merged.getValue(col)
            make(col, if (negate) v.negated() else v)
        }
    }

    private fun runObbtOnOpenNonlinearColumns(stop: ExecutionControl): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>()
        var probed = 0
        for (col in 0 until graph.numColumns) {
            if (probed >= maxObbtColumnsPerNode || stop()) break
            if (!graph.isNonlinearArgument[col] || isColumnBounded(col)) continue
            changes.addAll(probeColumnObbt(col, stop) ?: return null)
            probed++
        }
        return changes
    }

    private fun tightenedBranch(node: BnbNode, changes: List<BnbBoundChange>, column: Int = -1) = BnbBranch(
        listOf(
            BnbBranchChild(
                changes, adapterState = node.adapterState, preferred = true, dualBoundCap = node.dualBoundCap,
            ),
        ),
        BnbBranchSource.ADAPTER, column,
    )

    private fun buildInfeasibleObbtBranch(col: Int) = BnbBranch(
        listOf(BnbBranchChild(listOf(BnbBoundChange(col, false, 1L), BnbBoundChange(col, true, 0L)), preferred = true)),
        BnbBranchSource.ADAPTER, col,
    )

    protected fun boxMidpointPrimal(): DoubleArray = DoubleArray(graph.numColumns) { col ->
        val box = nodeBoxes[col]
        when {
            box.isBounded -> box.midpoint()
            box.lower.isFinite() -> box.lower
            box.upper.isFinite() -> box.upper
            else -> 0.0
        }
    }

    protected fun BigFraction.fitsSpatialLp(): Boolean = maxBitLength() <= maxLpBits
}
