package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.counting
import com.eignex.klause.util.includingStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.concurrent.Mutex
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.acos
import kotlin.math.acosh
import kotlin.math.asin
import kotlin.math.asinh
import kotlin.math.atan
import kotlin.math.atan2
import kotlin.math.atanh
import kotlin.math.ceil
import kotlin.math.cos
import kotlin.math.cosh
import kotlin.math.exp
import kotlin.math.floor
import kotlin.math.ln
import kotlin.math.max
import kotlin.math.min
import kotlin.math.pow
import kotlin.math.round
import kotlin.math.sin
import kotlin.math.sinh
import kotlin.math.sqrt
import kotlin.math.tan
import kotlin.math.tanh
import kotlin.random.Random
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal enum class NumericalLsProfile {
    BALANCED,
    FEASIBILITY_JUMP,
    INTENSIFY_POLISH,
}

// Thread-safe adaptive budget pool shared across numerical LS arms in budgeted mixed mode.
// Every spent move and auxiliary work unit is billed directly to `parent.allowance`, strictly capped to
// both the pool's current earned allowance and `parent`'s remaining budget so LS can never overdraw into
// spatial branch-and-bound.
internal class NumericalLsBudgetGate(
    private val parent: NodeBudget,
    initialCap: Long,
    private val maxCap: Long,
    private val improvementGrant: Long,
    concurrent: Boolean,
) {
    private val lock = Mutex(concurrent = concurrent)
    private var cap: Long = initialCap.coerceIn(0L, maxCap)
    private var movesSpent: Long = 0L
    private var auxWorkSpent: Long = 0L

    private fun pricedMoves(m: Long): Long = (m / 4L) * 5L + (m % 4L) * 5L / 4L

    private fun workLeftUnlocked(): Long {
        val poolLeft = (cap - (auxWorkSpent + pricedMoves(movesSpent))).coerceAtLeast(0L)
        return minOf(poolLeft, parent.decisionsLeft())
    }

    private fun movesLeftUnlocked(): Long {
        val w = workLeftUnlocked()
        val poolMoves = w / 5L * 4L + (w % 5L * 4L + 3L) / 5L
        return minOf(poolMoves, parent.allowance.movesLeft())
    }

    fun exhausted(): Boolean = lock.withLock { workLeftUnlocked() <= 0L }

    fun movesExhausted(): Boolean = lock.withLock { movesLeftUnlocked() <= 0L }

    fun spendMoves(count: Long) {
        if (count <= 0L) return
        lock.withLock {
            val allowed = minOf(count, movesLeftUnlocked())
            if (allowed > 0L) {
                movesSpent += allowed
                parent.allowance.spendMoves(allowed)
            }
        }
    }

    fun spendWork(work: Long) {
        if (work <= 0L) return
        lock.withLock {
            val allowed = minOf(work, workLeftUnlocked())
            if (allowed > 0L) {
                auxWorkSpent += allowed
                parent.allowance.spendWork(allowed)
            }
        }
    }

    fun grantImprovement() {
        if (improvementGrant <= 0L) return
        lock.withLock {
            cap = minOf(maxCap, cap + improvementGrant)
        }
    }
}

// Pure binary64 local search over a presolved `SpatialBnbGraphBuild`.
//
// Operates directly on the spatial expression graph without exact arithmetic:
// - Unfolds a free single-column objective epigraph row into an explicit linear objective over columns and
//   operator outputs, so discrete and continuous moves evaluate objective deltas incrementally.
// - Maintains acyclic real operator outputs forward in topological order with zero-allocation stamp-based
//   trial evaluation (fast depth-1 path for quadratic/bilinear graphs, general topological worklist otherwise).
// - Combines adaptive-weight FeasibilityJump / tabu violation repair, feasible 1-move and 2-swap objective
//   descent, coupled Newton/projected-gradient `SpatialPointPolish` for continuous variables, and basin-hopping
//   restarts seeded from shared incumbents.
// - Never trusts internal residuals alone: every published witness passes `witnessChecker` against the source
//   under source tolerances, and this arm never claims proofs (Optimal / Infeasible / Unsat / Unbounded).
@Suppress("TooManyFunctions", "LargeClass")
internal class NumericalSpatialLocalSearch(
    private val build: SpatialBnbGraphBuild,
    private val config: SpatialBnbConfig,
    private val witnessChecker: SpatialWitnessChecker,
    private val nodeBudget: NodeBudget?,
    seed: Long,
    private val profile: NumericalLsProfile = NumericalLsProfile.BALANCED,
    private val budgetGate: NumericalLsBudgetGate? = null,
    private val maxMoves: Long = Long.MAX_VALUE,
    private val externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    private val readSharedPoint: () -> DoubleArray? = { null },
    private val onAcceptedPoint: ((DoubleArray, Double) -> Unit)? = null,
    private val lifetimeStop: ExecutionControl = ExecutionControl.Never,
    private val clock: TimeSource.WithComparableMarks = TimeSource.Monotonic,
) : InstructionSlicedSearch, InstructionSlicedSolve, ReseedGuard {

    private val graph = build.graph
    private val n = graph.numColumns
    private val tuning = config.tuning
    private val violTol = spatialLsViolationTolerance(config.feasibilityTolerance)
    private val strictMargin = spatialStrictBoundaryMargin(config.feasibilityTolerance)
    private val rng = Random(seed)
    private val sink = SolveStatsSink("numerical-spatial-ls", LpRoute.STANDALONE)

    // Column classification and unfolded objective.
    private val eliminated = BooleanArray(n)
    private val freeObjCol: Int
    private val freeObjRowIdx: Int
    private val freeObjRowTargetCoeff: Double
    private val effObjConst: Double
    private val effObjCoeffs = DoubleArray(n)
    private val hasObjective = !config.satisfactionOnly && graph.objective != null

    // Acyclic real operator definitions.
    private val opProducer = IntArray(n) { -1 }
    private val isDefinedOp = BooleanArray(graph.ops.size)
    private val topoRank = IntArray(graph.ops.size)
    private val definedOpsTopo: IntArray
    private val directDefinedOps: Array<IntArray>
    private val maxOpDepth: Int

    // Bounded defined operator outputs and non-defined operators (e.g. cycles or discrete outputs).
    private val boundIdxOfCol = IntArray(n) { -1 }
    private val boundedDefinedCols: IntArray
    private val nonDefOps: IntArray
    private val nonDefOpsByCol: Array<IntArray>

    // Active linear and guarded rows (excluding unfolded free objective row).
    private val numRows: Int
    private val rowCols: Array<IntArray>
    private val rowCoeffs: Array<DoubleArray>
    private val rowLo: DoubleArray
    private val rowHi: DoubleArray
    private val rowTol: DoubleArray
    private val rowScale: DoubleArray
    private val rowActivator: IntArray
    private val rowActiveWhenTrue: BooleanArray
    private val rowsByCol: Array<IntArray>
    private val rowPosByCol: Array<IntArray>
    private val activatorRows: Array<IntArray>

    // Decision columns (non-eliminated, non-fixed, non-defined).
    private val boolDecisions: IntArray
    private val intDecisions: IntArray
    private val realDecisions: IntArray
    private val allDecisions: IntArray
    private val discreteDecisions: IntArray
    private val decisionIndexOfCol = IntArray(n) { -1 }

    // Continuous polish helper (created lazily only if the graph has movable real variables).
    private val hasMovableReals: Boolean
    private val pointPolish by lazy(LazyThreadSafetyMode.NONE) {
        SpatialPointPolish(graph, strictMargin, tuning)
    }

    // Live walk state.
    private val point = DoubleArray(n)
    private val rowSums: DoubleArray
    private val rowWeights: DoubleArray
    private val boundWeights: DoubleArray
    private val nonDefOpWeights: DoubleArray
    private var rawViol = Double.POSITIVE_INFINITY
    private var weightedViol = Double.POSITIVE_INFINITY
    private var currentObj = Double.POSITIVE_INFINITY

    // Tabu and restart tracking.
    private val tabuUntil: LongArray
    private var stepCounter = 0L
    private var stalls = 0
    private var totalStalls = 0L
    private var restarts = 0L
    private var weightBumps = 0
    private var bestWalkViol = Double.POSITIVE_INFINITY
    private var bestWalkObj = Double.POSITIVE_INFINITY
    private val bestWalkPoint = DoubleArray(n)
    private var hasBestWalk = false
    private var objectiveCursor = 0
    private var lastAdoptedSharedVersion: DoubleArray? = null

    // Checked incumbent tracking.
    private var bestCheckedObj = Double.POSITIVE_INFINITY
    private var bestCheckedExact: BigFraction? = null
    private var bestCheckedSample: Sample? = null
    private var bestCheckedPoint: DoubleArray? = null
    private var checkedAtCurrentDiscrete = false
    private var uncheckedImprovingMoves = 0
    private var movesSinceGlobalImprovement = 0L
    private var initialized = false
    private var closed = false
    private var solvedSat: SolveResult.Sat? = null
    private var terminalResult: MinimizeResult? = null
    private var terminalSolveResult: SolveResult? = null

    // Scratch arrays for zero-allocation incremental move evaluation.
    private var evalStamp = 0
    private val colStamp = IntArray(n)
    private val trialVal = DoubleArray(n)
    private val touchedCols = IntArrayList()
    private val rowStamp: IntArray
    private val trialRowDelta: DoubleArray
    private val touchedRows = IntArrayList()
    private val opStamp = IntArray(graph.ops.size)
    private val opHeap = IntArray(max(8, graph.ops.size + 1))
    private val violatedRowBuf = IntArrayList()
    private val violatedBoundBuf = IntArrayList()
    private val violatedOpBuf = IntArrayList()

    // Work accounting.
    private var moves = 0L
    private var chargedMoves = 0L
    private var auxVisits = 0L
    private var chargedAuxWork = 0L

    override val canReseed: Boolean get() = false
    override val isDone: Boolean get() = terminalResult != null || terminalSolveResult != null
    override val chargedInstructions: Long get() = moves
    override val auxiliaryWork: Long get() = auxVisits / PROPAGATION_WORK_PER_NODE
    override val work: Long
        get() = ceil(moves / LS_INSTRUCTIONS_PER_WORK).toLong() + auxiliaryWork
    override val stats: SolveStats get() = sink.snapshot()

    init {
        for (def in graph.eliminatedLinearDefs) {
            if (def.targetColumn in 0 until n) eliminated[def.targetColumn] = true
        }
        for ((_, _, colW) in graph.eliminatedProducts) {
            if (colW in 0 until n) eliminated[colW] = true
        }

        // Detect and unfold a free single-column objective epigraph row (matches SpatialNumericalPresolve).
        var detectedFreeObjCol = -1
        var detectedFreeObjRow = -1
        var detectedTargetCoeff = 0.0
        val obj = graph.objective
        if (obj != null) {
            var single = -1
            var count = 0
            for (c in obj.coefficients.indices) {
                if (obj.coefficients[c] != 0.0) {
                    single = c
                    count++
                }
            }
            if (count == 1 && single in 0 until n && !eliminated[single]) {
                val spec = graph.columns[single]
                if (spec.kind == BnbColumnKind.REAL &&
                    !spec.lower.isFinite() && !spec.upper.isFinite() &&
                    graph.rowsByColumn[single].size == 1 &&
                    graph.opsByColumn[single].isEmpty() &&
                    graph.guardedRows.none { g -> g.activatorColumn == single || single in g.row.columns }
                ) {
                    val rIdx = graph.rowsByColumn[single][0]
                    val row = graph.linearRows[rIdx]
                    if (row.lower.isFinite() && row.lower == row.upper) {
                        var aCol = 0.0
                        for (k in row.columns.indices) {
                            if (row.columns[k] == single) aCol += row.coefficients[k]
                        }
                        if (aCol != 0.0 && aCol.isFinite()) {
                            detectedFreeObjCol = single
                            detectedFreeObjRow = rIdx
                            detectedTargetCoeff = aCol
                        }
                    }
                }
            }
        }
        freeObjCol = detectedFreeObjCol
        freeObjRowIdx = detectedFreeObjRow
        freeObjRowTargetCoeff = detectedTargetCoeff
        if (obj != null && freeObjCol >= 0) {
            val row = graph.linearRows[freeObjRowIdx]
            val cObj = obj.coefficients[freeObjCol]
            val scale = cObj / freeObjRowTargetCoeff
            effObjConst = obj.constant + scale * row.lower
            for (k in row.columns.indices) {
                val col = row.columns[k]
                if (col != freeObjCol && col in 0 until n) {
                    effObjCoeffs[col] -= scale * row.coefficients[k]
                }
            }
        } else if (obj != null) {
            effObjConst = obj.constant
            for (c in 0 until min(n, obj.coefficients.size)) effObjCoeffs[c] = obj.coefficients[c]
        } else {
            effObjConst = 0.0
        }

        // Acyclic operator definitions in topological order.
        val readByEarlier = BooleanArray(n)
        val definedList = IntArrayList()
        val nonDefList = IntArrayList()
        for ((rank, opIdx) in graph.topologicalOps.withIndex()) {
            topoRank[opIdx] = rank
            val op = graph.ops[opIdx]
            val res = op.result
            val selfRef = op.arguments.any { it == res }
            val canDefine = res in 0 until n &&
                graph.columns[res].kind == BnbColumnKind.REAL &&
                !eliminated[res] &&
                res != freeObjCol &&
                opProducer[res] < 0 &&
                !readByEarlier[res] &&
                !selfRef
            if (canDefine) {
                opProducer[res] = opIdx
                isDefinedOp[opIdx] = true
                definedList.add(opIdx)
            } else {
                nonDefList.add(opIdx)
            }
            for (arg in op.arguments) {
                if (arg in 0 until n) readByEarlier[arg] = true
            }
        }
        definedOpsTopo = definedList.toIntArray()
        nonDefOps = nonDefList.toIntArray()

        // Direct defined-op consumers per column and DAG depth.
        val defConsumers = Array(n) { IntArrayList() }
        for (opIdx in definedOpsTopo) {
            val op = graph.ops[opIdx]
            for (k in op.arguments.indices) {
                val arg = op.arguments[k]
                if (arg in 0 until n) {
                    var dup = false
                    for (prev in 0 until k) if (op.arguments[prev] == arg) dup = true
                    if (!dup) defConsumers[arg].add(opIdx)
                }
            }
        }
        directDefinedOps = Array(n) { defConsumers[it].toIntArray() }
        val depthOf = IntArray(n)
        var maxD = 0
        for (opIdx in definedOpsTopo) {
            val op = graph.ops[opIdx]
            var d = 1
            for (arg in op.arguments) {
                if (arg in 0 until n && depthOf[arg] + 1 > d) d = depthOf[arg] + 1
            }
            depthOf[op.result] = d
            if (d > maxD) maxD = d
        }
        maxOpDepth = maxD

        // Bounded defined columns.
        val boundedList = IntArrayList()
        for (c in 0 until n) {
            if (opProducer[c] >= 0) {
                val spec = graph.columns[c]
                if (spec.lower.isFinite() || spec.upper.isFinite()) {
                    boundIdxOfCol[c] = boundedList.size
                    boundedList.add(c)
                }
            }
        }
        boundedDefinedCols = boundedList.toIntArray()

        // Non-defined op occurrences.
        val nonDefByColLists = Array(n) { IntArrayList() }
        for (idx in nonDefOps.indices) {
            val op = graph.ops[nonDefOps[idx]]
            if (op.result in 0 until n) nonDefByColLists[op.result].add(idx)
            for (k in op.arguments.indices) {
                val arg = op.arguments[k]
                if (arg in 0 until n && arg != op.result) {
                    var dup = false
                    for (prev in 0 until k) if (op.arguments[prev] == arg) dup = true
                    if (!dup) nonDefByColLists[arg].add(idx)
                }
            }
        }
        nonDefOpsByCol = Array(n) { nonDefByColLists[it].toIntArray() }

        // Active linear + guarded rows.
        val totalRows = graph.linearRows.size - (if (freeObjRowIdx >= 0) 1 else 0) + graph.guardedRows.size
        numRows = totalRows
        rowCols = Array(totalRows) { IntArray(0) }
        rowCoeffs = Array(totalRows) { DoubleArray(0) }
        rowLo = DoubleArray(totalRows)
        rowHi = DoubleArray(totalRows)
        rowTol = DoubleArray(totalRows)
        rowScale = DoubleArray(totalRows)
        rowActivator = IntArray(totalRows) { -1 }
        rowActiveWhenTrue = BooleanArray(totalRows)
        val colRowLists = Array(n) { IntArrayList() }
        val colPosLists = Array(n) { IntArrayList() }
        val actLists = Array(n) { IntArrayList() }
        var rOut = 0
        fun registerRow(row: SpatialLinearRow, activator: Int, activeWhenTrue: Boolean) {
            rowCols[rOut] = row.columns
            rowCoeffs[rOut] = row.coefficients
            rowLo[rOut] = row.lower + if (row.strictLower) strictMargin else 0.0
            rowHi[rOut] = row.upper - if (row.strictUpper) strictMargin else 0.0
            var sc = 1.0
            for (coeff in row.coefficients) sc = max(sc, abs(coeff))
            if (row.lower.isFinite()) sc = max(sc, abs(row.lower))
            if (row.upper.isFinite()) sc = max(sc, abs(row.upper))
            rowScale[rOut] = sc
            val tol = max(
                config.feasibilityTolerance,
                max(row.rowAbsTol, row.rowRelTol * sc),
            )
            rowTol[rOut] = tol
            rowActivator[rOut] = activator
            rowActiveWhenTrue[rOut] = activeWhenTrue
            if (activator in 0 until n) actLists[activator].add(rOut)
            for (k in row.columns.indices) {
                val c = row.columns[k]
                if (c in 0 until n) {
                    colRowLists[c].add(rOut)
                    colPosLists[c].add(k)
                }
            }
            rOut++
        }
        for (i in graph.linearRows.indices) {
            if (i == freeObjRowIdx) continue
            registerRow(graph.linearRows[i], -1, false)
        }
        for (g in graph.guardedRows) {
            registerRow(g.row, g.activatorColumn, g.activeWhenTrue)
        }
        rowsByCol = Array(n) { colRowLists[it].toIntArray() }
        rowPosByCol = Array(n) { colPosLists[it].toIntArray() }
        activatorRows = Array(n) { actLists[it].toIntArray() }

        // Decision variables.
        val bools = IntArrayList()
        val ints = IntArrayList()
        val reals = IntArrayList()
        val all = IntArrayList()
        for (c in 0 until n) {
            val spec = graph.columns[c]
            if (eliminated[c] || c == freeObjCol || opProducer[c] >= 0) continue
            if (spec.lower >= spec.upper) continue
            decisionIndexOfCol[c] = all.size
            all.add(c)
            when (spec.kind) {
                BnbColumnKind.BOOLEAN -> bools.add(c)
                BnbColumnKind.INTEGER -> ints.add(c)
                BnbColumnKind.REAL -> reals.add(c)
            }
        }
        boolDecisions = bools.toIntArray()
        intDecisions = ints.toIntArray()
        realDecisions = reals.toIntArray()
        allDecisions = all.toIntArray()
        discreteDecisions = IntArray(boolDecisions.size + intDecisions.size) { idx ->
            if (idx < boolDecisions.size) boolDecisions[idx] else intDecisions[idx - boolDecisions.size]
        }
        hasMovableReals = (0 until n).any { c ->
            val spec = graph.columns[c]
            spec.kind == BnbColumnKind.REAL && spec.lower < spec.upper
        }

        rowSums = DoubleArray(numRows)
        rowWeights = DoubleArray(numRows) { 1.0 }
        boundWeights = DoubleArray(boundedDefinedCols.size) { 1.0 }
        nonDefOpWeights = DoubleArray(nonDefOps.size) { 1.0 }
        tabuUntil = LongArray(allDecisions.size)
        rowStamp = IntArray(numRows)
        trialRowDelta = DoubleArray(numRows)
    }

    // --- InstructionSlicedSearch ---

    override fun runScheduledSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceWork: Long,
        instructionsPerWork: Double,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = executeOptimizeSlice(global, sliceMillis, sliceInstructions, sliceWork, onIncumbent)

    override fun runInstructionSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = executeOptimizeSlice(global, sliceMillis, sliceInstructions, -1L, onIncumbent)

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val instructions = if (sliceNodes < 0L) Long.MAX_VALUE else ceil(sliceNodes * LS_INSTRUCTIONS_PER_WORK).toLong()
        return executeOptimizeSlice(global, sliceMillis, instructions, sliceNodes, onIncumbent)
    }

    // --- InstructionSlicedSolve ---

    override fun runScheduledSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceWork: Long,
        instructionsPerWork: Double,
    ): SolveResult? = executeSolveSlice(global, sliceMillis, sliceInstructions, sliceWork)

    override fun runInstructionSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
    ): SolveResult? = executeSolveSlice(global, sliceMillis, sliceInstructions, -1L)

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
    ): SolveResult? {
        val instructions = if (sliceNodes < 0L) Long.MAX_VALUE else ceil(sliceNodes * LS_INSTRUCTIONS_PER_WORK).toLong()
        return executeSolveSlice(global, sliceMillis, instructions, sliceNodes)
    }

    private fun budgetExhausted(): Boolean {
        if (moves >= maxMoves) return true
        val gate = budgetGate
        if (gate != null) {
            if (gate.exhausted() || gate.movesExhausted()) return true
            if (movesSinceGlobalImprovement >= tuning.spatialLsMaxBudgetedStalls.toLong()) return true
            return false
        }
        return nodeBudget?.allowance?.movesLeft() == 0L || nodeBudget?.exhausted() == true
    }

    private fun executeOptimizeSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceWork: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        terminalResult?.let { return it }
        check(!closed) { "numerical spatial local search is closed" }
        val stop = lifetimeStop.includingStop(global)
        if (stop()) return finishOptimize(stopReason(stop))
        if (budgetExhausted()) {
            return finishOptimize(TerminationReason.BudgetExhausted)
        }
        runSteps(stop, sliceMillis, sliceInstructions, sliceWork, onIncumbent)
        if (stop()) return finishOptimize(stopReason(stop))
        if (budgetExhausted()) {
            return finishOptimize(TerminationReason.BudgetExhausted)
        }
        return null
    }

    private fun executeSolveSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceWork: Long,
    ): SolveResult? {
        terminalSolveResult?.let { return it }
        check(!closed) { "numerical spatial local search is closed" }
        val stop = lifetimeStop.includingStop(global)
        if (stop()) return finishSolve(stopReason(stop))
        if (budgetExhausted()) {
            return finishSolve(TerminationReason.BudgetExhausted)
        }
        runSteps(stop, sliceMillis, sliceInstructions, sliceWork, onIncumbent = null)
        solvedSat?.let {
            terminalSolveResult = it
            sink.stop()
            return it
        }
        if (stop()) return finishSolve(stopReason(stop))
        if (budgetExhausted()) {
            return finishSolve(TerminationReason.BudgetExhausted)
        }
        return null
    }

    private fun runSteps(
        stop: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceWork: Long,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ) {
        val sliceDeadline = if (sliceMillis == Long.MAX_VALUE) null else clock.markNow() + sliceMillis.milliseconds
        val sliceStop = if (sliceDeadline == null) {
            stop
        } else {
            stop.includingStop(ExecutionControl.until(sliceDeadline))
        }
        val startMoves = moves
        val startWork = work

        fun sliceExhausted(): Boolean {
            if (sliceStop() || solvedSat != null) return true
            if (sliceInstructions != Long.MAX_VALUE && (moves - startMoves) >= sliceInstructions) return true
            if (sliceWork > 0L && (work - startWork) >= sliceWork) return true
            return budgetExhausted()
        }

        if (!initialized) {
            sink.start()
            initialized = true
            if (allDecisions.isEmpty()) {
                initializePoint(startIndex = 0)
                checkCandidate(sliceStop, onIncumbent)
                recordMove()
                flushBudget()
                return
            }
            initializePoint(startIndex = 0)
            if (rawViol <= violTol) {
                checkCandidate(sliceStop, onIncumbent)
            } else if (hasMovableReals && discreteDecisions.isEmpty()) {
                tryPolishAndCheck(sliceStop, onIncumbent)
            }
            recordMove()
            flushBudget()
        }

        while (!sliceExhausted()) {
            if (discreteDecisions.isEmpty()) {
                stepPureContinuous(sliceStop, onIncumbent)
            } else if (rawViol > violTol) {
                stepInfeasible(sliceStop, onIncumbent)
            } else {
                stepFeasible(sliceStop, onIncumbent)
            }
            recordMove()
            flushBudget()
        }
        // Flush any batched improving move before yielding the slice so the best reached point is checked.
        if (!checkedAtCurrentDiscrete && rawViol <= violTol && solvedSat == null && !stop()) {
            if (bestCheckedSample == null || !hasObjective || currentObj < bestCheckedObj) {
                checkCandidate(stop, onIncumbent)
                flushBudget()
            }
        }
        sink.ls.recordWork(moves = moves, restarts = restarts, stalls = totalStalls)
    }

    // --- Pure continuous multi-start + FeasibilityJump + Newton/projected-descent polish ---

    private fun stepPureContinuous(
        stop: ExecutionControl,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ) {
        if (rawViol > violTol) {
            // Try a continuous FeasibilityJump repair step, then Newton polish onto nonlinear equations.
            val improved = tryInfeasibleRepairMove(stop)
            if (!improved || (stalls > 0 && stalls % tuning.spatialLsPolishCadence == 0)) {
                val polished = tryPolishAndCheck(stop, onIncumbent)
                if (!polished) {
                    bumpWeights()
                    stalls++
                    totalStalls++
                }
            }
            if (rawViol <= violTol) {
                checkCandidate(stop, onIncumbent)
            } else if (stalls >= tuning.spatialLsMaxStallsBeforeRestart) {
                restartSearch(stop)
            }
            return
        }
        // Feasible continuous point: check source, then descend with polish and coordinate steps.
        if (!checkedAtCurrentDiscrete) {
            checkCandidate(stop, onIncumbent)
            if (solvedSat != null || stop()) return
        }
        if (!hasObjective) {
            restartSearch(stop)
            return
        }
        val polished = tryRepeatedContinuousPolish(stop, onIncumbent)
        if (polished || solvedSat != null || stop()) return
        if (tryContinuousCoordinateDescent(stop)) {
            checkedAtCurrentDiscrete = false
            checkCandidate(stop, onIncumbent)
            return
        }
        stalls++
        totalStalls++
        restartSearch(stop)
    }

    // --- Mixed / discrete infeasible phase ---

    private fun stepInfeasible(
        stop: ExecutionControl,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ) {
        val shared = readSharedPoint()
        if (shared != null && shared.size == n && shared !== lastAdoptedSharedVersion) {
            lastAdoptedSharedVersion = shared
            loadPoint(shared)
            stalls = 0
            if (rawViol <= violTol) {
                checkCandidate(stop, onIncumbent)
            }
            return
        }
        if (tryInfeasibleRepairMove(stop)) {
            if (rawViol <= violTol) {
                stalls = 0
                checkCandidate(stop, onIncumbent)
                if (solvedSat == null && !stop() && hasMovableReals && !checkedAtCurrentDiscrete) {
                    tryPolishAndCheck(stop, onIncumbent)
                }
            }
            return
        }
        // Stalled on violated constraints: bump weights, optionally run Newton polish on continuous vars.
        bumpWeights()
        stalls++
        totalStalls++
        if (hasMovableReals && (stalls % tuning.spatialLsPolishCadence == 0)) {
            if (tryPolishAndCheck(stop, onIncumbent)) {
                if (rawViol <= violTol) stalls = 0
                return
            }
        }
        if (stalls >= tuning.spatialLsMaxStallsBeforeRestart) {
            restartSearch(stop)
            return
        }
        // Escape with a random repair move from a violated constraint.
        applyRandomViolatedMove(stop)
        if (rawViol <= violTol) {
            checkCandidate(stop, onIncumbent)
        }
    }

    // --- Mixed / discrete feasible phase ---

    private fun stepFeasible(
        stop: ExecutionControl,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ) {
        if (!checkedAtCurrentDiscrete) {
            val accepted = checkCandidate(stop, onIncumbent)
            if (solvedSat != null || stop()) return
            if (!accepted && hasMovableReals) {
                tryPolishAndCheck(stop, onIncumbent)
                if (solvedSat != null || stop()) return
            }
            if (!hasObjective) {
                restartSearch(stop)
                return
            }
        }
        if (!hasObjective) {
            restartSearch(stop)
            return
        }
        // 1. Feasible 1-variable improving move over a rotating window of decision variables.
        if (tryFeasibleSingleDescent(stop)) {
            stalls = 0
            checkedAtCurrentDiscrete = false
            uncheckedImprovingMoves++
            if (bestCheckedSample == null ||
                (uncheckedImprovingMoves >= tuning.spatialLsCheckCadence && currentObj < bestCheckedObj)
            ) {
                checkCandidate(stop, onIncumbent)
            }
            return
        }
        // 2. If continuous variables exist, try coupled projected-gradient polish.
        if (hasMovableReals && tryRepeatedContinuousPolish(stop, onIncumbent)) {
            stalls = 0
            return
        }
        // 3. Try 2-variable discrete pair swaps to cross equality/cardinality plateaus.
        if (discreteDecisions.size >= 2 && tuning.spatialLsPairSwapSample > 0 && tryFeasiblePairSwap(stop)) {
            stalls = 0
            checkedAtCurrentDiscrete = false
            if (currentObj < bestCheckedObj || bestCheckedSample == null) {
                checkCandidate(stop, onIncumbent)
            }
            return
        }
        // Local optimum reached: check current point if unchecked, then basin-hop / perturb.
        if (!checkedAtCurrentDiscrete) {
            checkCandidate(stop, onIncumbent)
            if (solvedSat != null || stop()) return
        }
        stalls++
        totalStalls++
        // On unconstrained or nearly-unconstrained QUBOs, a short tabu non-improving 1-flip escapes local
        // minima smoothly before a larger basin-hopping restart.
        val escapeThreshold = when (profile) {
            NumericalLsProfile.INTENSIFY_POLISH -> tuning.spatialLsMaxStallsBeforeRestart / 2
            NumericalLsProfile.FEASIBILITY_JUMP -> tuning.spatialLsMaxStallsBeforeRestart / 4
            NumericalLsProfile.BALANCED -> tuning.spatialLsMaxStallsBeforeRestart / 2
        }.coerceAtLeast(tuning.spatialLsEscapeMinStalls)
        if (stalls < escapeThreshold && tryTabuFeasibleEscape(stop)) {
            checkedAtCurrentDiscrete = false
            return
        }
        restartSearch(stop)
    }

    // --- Move selection implementations ---

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun tryInfeasibleRepairMove(stop: ExecutionControl): Boolean {
        collectViolatedConstraints()
        val totalViolated = violatedRowBuf.size + violatedBoundBuf.size + violatedOpBuf.size
        if (totalViolated == 0) return false

        val sampleCount = min(totalViolated, tuning.spatialLsSampleViolatedRows)
        var bestCol = -1
        var bestVal = 0.0
        var bestScore = Double.POSITIVE_INFINITY
        var bestNewRawViol = Double.POSITIVE_INFINITY
        var bestNewObj = Double.POSITIVE_INFINITY

        fun considerMove(col: Int, candidateVal: Double) {
            if (!candidateVal.isFinite()) return
            val clamped = clampDecision(col, candidateVal)
            if (clamped == point[col]) return
            val ev = evaluateSingle(col, clamped)
            if (!ev.valid) return
            val newRaw = max(0.0, rawViol + ev.rawViolDelta)
            val newWeighted = max(0.0, weightedViol + ev.weightedViolDelta)
            val dIdx = decisionIndexOfCol[col]
            val isTabu = dIdx >= 0 && stepCounter < tabuUntil[dIdx]
            val aspiration = newRaw <= violTol ||
                newRaw < bestWalkViol * (1.0 - SPATIAL_LS_ASPIRATION_REL_MARGIN)
            if (isTabu && !aspiration) return
            // Primary criterion: weighted violation reduction; tiny objective tie-break when close.
            val objTie = if (hasObjective && ev.objDelta.isFinite()) {
                SPATIAL_LS_OBJ_TIE_WEIGHT * ev.objDelta / max(1.0, abs(currentObj))
            } else 0.0
            val score = ev.weightedViolDelta + objTie
            if (score < bestScore - SPATIAL_LS_SCORE_TOL ||
                (abs(score - bestScore) <= SPATIAL_LS_SCORE_TOL && newRaw < bestNewRawViol)
            ) {
                bestScore = score
                bestCol = col
                bestVal = clamped
                bestNewRawViol = newRaw
                bestNewObj = currentObj + ev.objDelta
            }
        }

        val noiseProb = when (profile) {
            NumericalLsProfile.FEASIBILITY_JUMP -> tuning.spatialLsFjumpNoiseProb
            NumericalLsProfile.INTENSIFY_POLISH -> tuning.spatialLsPolishNoiseProb
            NumericalLsProfile.BALANCED -> tuning.spatialLsBalancedNoiseProb
        }
        for (s in 0 until sampleCount) {
            if (stop()) break
            val pick = rng.nextInt(totalViolated)
            when {
                pick < violatedRowBuf.size -> {
                    val r = violatedRowBuf[pick]
                    proposeRowRepairs(r, ::considerMove)
                }
                pick < violatedRowBuf.size + violatedBoundBuf.size -> {
                    val bIdx = violatedBoundBuf[pick - violatedRowBuf.size]
                    val col = boundedDefinedCols[bIdx]
                    val op = graph.ops[opProducer[col]]
                    proposeOpArgRepairs(op, ::considerMove)
                }
                else -> {
                    val ndIdx = violatedOpBuf[pick - violatedRowBuf.size - violatedBoundBuf.size]
                    val op = graph.ops[nonDefOps[ndIdx]]
                    proposeOpArgRepairs(op, ::considerMove)
                    val res = op.result
                    if (decisionIndexOfCol[res] >= 0) {
                        val target = evalOperator(op, useTrial = false)
                        if (target.isFinite()) considerMove(res, target)
                    }
                }
            }
        }

        if (bestCol < 0) return false
        val strictDrop = bestScore < -SPATIAL_LS_SCORE_TOL || bestNewRawViol < rawViol - SPATIAL_LS_SCORE_TOL
        if (!strictDrop && rng.nextDouble() >= noiseProb) return false
        commitSingle(bestCol, bestVal)
        return strictDrop
    }

    private fun proposeRowRepairs(r: Int, offer: (Int, Double) -> Unit) {
        val sum = rowSums[r]
        val residual = when {
            sum < rowLo[r] -> rowLo[r] - sum
            sum > rowHi[r] -> rowHi[r] - sum
            else -> return
        }
        val act = rowActivator[r]
        if (act >= 0 && decisionIndexOfCol[act] >= 0) {
            offer(act, if (point[act] >= 0.5) 0.0 else 1.0)
        }
        val cols = rowCols[r]
        val coeffs = rowCoeffs[r]
        val limit = min(cols.size, tuning.spatialLsMaxRowRepairVars)
        val start = if (cols.size > limit) rng.nextInt(cols.size) else 0
        for (i in 0 until limit) {
            val k = (start + i) % cols.size
            val col = cols[k]
            val a = coeffs[k]
            if (a == 0.0) continue
            if (decisionIndexOfCol[col] >= 0) {
                proposeLinearColumnRepair(col, a, residual, offer)
            } else if (opProducer[col] >= 0) {
                // Defined op output appears in this row: propose repairs on its arguments.
                val op = graph.ops[opProducer[col]]
                proposeOpArgRepairs(op, offer)
            }
        }
    }

    private fun proposeLinearColumnRepair(col: Int, coeff: Double, residual: Double, offer: (Int, Double) -> Unit) {
        val spec = graph.columns[col]
        val cur = point[col]
        val delta = residual / coeff
        if (!delta.isFinite()) return
        when (spec.kind) {
            BnbColumnKind.BOOLEAN -> offer(col, if (cur >= 0.5) 0.0 else 1.0)
            BnbColumnKind.INTEGER -> {
                val target = cur + delta
                val loInt = floor(target)
                val hiInt = ceil(target)
                offer(col, loInt)
                if (hiInt != loInt) offer(col, hiInt)
                if (delta > 0.0) offer(col, cur + 1.0) else if (delta < 0.0) offer(col, cur - 1.0)
            }
            BnbColumnKind.REAL -> {
                offer(col, cur + delta)
                offer(col, cur + 0.5 * delta)
            }
        }
    }

    private fun proposeOpArgRepairs(op: SpatialOpNode, offer: (Int, Double) -> Unit) {
        for (arg in op.arguments) {
            if (decisionIndexOfCol[arg] < 0) continue
            val spec = graph.columns[arg]
            val cur = point[arg]
            when (spec.kind) {
                BnbColumnKind.BOOLEAN -> offer(arg, if (cur >= 0.5) 0.0 else 1.0)
                BnbColumnKind.INTEGER -> {
                    offer(arg, cur + 1.0)
                    offer(arg, cur - 1.0)
                    if (spec.lower.isFinite()) offer(arg, spec.lower)
                    if (spec.upper.isFinite()) offer(arg, spec.upper)
                }
                BnbColumnKind.REAL -> {
                    val span = finiteSpan(spec, cur)
                    val step = tuning.spatialLsRealStepFraction * span
                    offer(arg, cur + step)
                    offer(arg, cur - step)
                    if (spec.lower.isFinite() && spec.upper.isFinite()) {
                        offer(arg, 0.5 * (spec.lower + spec.upper))
                    }
                }
            }
        }
    }

    private fun applyRandomViolatedMove(stop: ExecutionControl) {
        collectViolatedConstraints()
        val total = violatedRowBuf.size + violatedBoundBuf.size + violatedOpBuf.size
        if (total == 0 || stop()) return
        val pick = rng.nextInt(total)
        val candidates = IntArrayList()
        when {
            pick < violatedRowBuf.size -> {
                val r = violatedRowBuf[pick]
                for (c in rowCols[r]) {
                    if (decisionIndexOfCol[c] >= 0) candidates.add(c)
                    else if (opProducer[c] >= 0) {
                        for (arg in graph.ops[opProducer[c]].arguments) {
                            if (decisionIndexOfCol[arg] >= 0) candidates.add(arg)
                        }
                    }
                }
                val act = rowActivator[r]
                if (act >= 0 && decisionIndexOfCol[act] >= 0) candidates.add(act)
            }
            pick < violatedRowBuf.size + violatedBoundBuf.size -> {
                val col = boundedDefinedCols[violatedBoundBuf[pick - violatedRowBuf.size]]
                for (arg in graph.ops[opProducer[col]].arguments) {
                    if (decisionIndexOfCol[arg] >= 0) candidates.add(arg)
                }
            }
            else -> {
                val op = graph.ops[nonDefOps[violatedOpBuf[pick - violatedRowBuf.size - violatedBoundBuf.size]]]
                if (decisionIndexOfCol[op.result] >= 0) candidates.add(op.result)
                for (arg in op.arguments) if (decisionIndexOfCol[arg] >= 0) candidates.add(arg)
            }
        }
        if (candidates.isEmpty()) return
        val col = candidates[rng.nextInt(candidates.size)]
        val nextVal = randomMoveValue(col)
        if (nextVal != point[col] && evaluateSingle(col, nextVal).valid) {
            commitSingle(col, nextVal)
        }
    }

    private fun tryFeasibleSingleDescent(stop: ExecutionControl): Boolean {
        val count = allDecisions.size
        if (count == 0) return false
        val window = min(count, tuning.spatialLsObjectiveWindow)
        val minImprove = POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(currentObj))
        var bestCol = -1
        var bestVal = 0.0
        var bestDelta = -minImprove

        fun considerFeasible(col: Int, candidateVal: Double) {
            if (!candidateVal.isFinite()) return
            val clamped = clampDecision(col, candidateVal)
            if (clamped == point[col]) return
            val ev = evaluateSingle(col, clamped)
            if (!ev.valid) return
            val newRaw = max(0.0, rawViol + ev.rawViolDelta)
            if (newRaw > violTol) return
            val dIdx = decisionIndexOfCol[col]
            val isTabu = dIdx >= 0 && stepCounter < tabuUntil[dIdx]
            val aspiration = currentObj + ev.objDelta < bestCheckedObj - minImprove
            if (isTabu && !aspiration) return
            if (ev.objDelta < bestDelta) {
                bestDelta = ev.objDelta
                bestCol = col
                bestVal = clamped
            }
        }

        for (i in 0 until window) {
            if (stop()) break
            val col = allDecisions[objectiveCursor % count]
            objectiveCursor = (objectiveCursor + 1) % count
            val spec = graph.columns[col]
            val cur = point[col]
            when (spec.kind) {
                BnbColumnKind.BOOLEAN -> considerFeasible(col, if (cur >= 0.5) 0.0 else 1.0)
                BnbColumnKind.INTEGER -> {
                    var step = 1.0
                    while (step <= 64.0) {
                        val up = cur + step
                        val down = cur - step
                        if (up <= spec.upper) considerFeasible(col, up)
                        if (down >= spec.lower) considerFeasible(col, down)
                        step *= 2.0
                    }
                    if (spec.lower.isFinite() && cur != spec.lower) considerFeasible(col, spec.lower)
                    if (spec.upper.isFinite() && cur != spec.upper) considerFeasible(col, spec.upper)
                }
                BnbColumnKind.REAL -> {
                    val span = finiteSpan(spec, cur)
                    var step = span * tuning.spatialLsRealStepFraction
                    repeat(4) {
                        considerFeasible(col, cur + step)
                        considerFeasible(col, cur - step)
                        step *= tuning.spatialLsRealStepFraction
                    }
                    if (spec.lower.isFinite() && cur != spec.lower) considerFeasible(col, spec.lower)
                    if (spec.upper.isFinite() && cur != spec.upper) considerFeasible(col, spec.upper)
                }
            }
        }
        if (bestCol < 0) return false
        commitSingle(bestCol, bestVal)
        return true
    }

    private fun tryContinuousCoordinateDescent(stop: ExecutionControl): Boolean {
        if (realDecisions.isEmpty()) return false
        val window = min(realDecisions.size, tuning.spatialLsObjectiveWindow)
        val minImprove = POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(currentObj))
        var bestCol = -1
        var bestVal = 0.0
        var bestDelta = -minImprove

        for (i in 0 until window) {
            if (stop()) break
            val col = realDecisions[(objectiveCursor + i) % realDecisions.size]
            val spec = graph.columns[col]
            val cur = point[col]
            val span = finiteSpan(spec, cur)
            var step = span * 0.5
            repeat(6) {
                for (sign in doubleArrayOf(1.0, -1.0)) {
                    val candidate = clampDecision(col, cur + sign * step)
                    if (candidate == cur) continue
                    val ev = evaluateSingle(col, candidate)
                    if (ev.valid && max(0.0, rawViol + ev.rawViolDelta) <= violTol && ev.objDelta < bestDelta) {
                        bestDelta = ev.objDelta
                        bestCol = col
                        bestVal = candidate
                    }
                }
                step *= tuning.spatialLsRealStepFraction
            }
        }
        objectiveCursor = (objectiveCursor + window) % max(1, realDecisions.size)
        if (bestCol < 0) return false
        commitSingle(bestCol, bestVal)
        return true
    }

    // 2-variable discrete swap for feasible local optima (crosses cardinality/equality plateaus like sum x_i = k).
    private fun tryFeasiblePairSwap(stop: ExecutionControl): Boolean {
        val m = discreteDecisions.size
        if (m < 2) return false
        val minImprove = POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(currentObj))
        var bestCol1 = -1
        var bestVal1 = 0.0
        var bestCol2 = -1
        var bestVal2 = 0.0
        var bestDelta = -minImprove

        val samples = tuning.spatialLsPairSwapSample
        for (s in 0 until samples) {
            if (stop()) break
            val i1 = rng.nextInt(m)
            var i2 = rng.nextInt(m - 1)
            if (i2 >= i1) i2++
            val c1 = discreteDecisions[i1]
            val c2 = discreteDecisions[i2]
            val spec1 = graph.columns[c1]
            val spec2 = graph.columns[c2]
            val v1 = point[c1]
            val v2 = point[c2]
            val n1: Double
            val n2: Double
            if (spec1.kind == BnbColumnKind.BOOLEAN && spec2.kind == BnbColumnKind.BOOLEAN) {
                n1 = if (v1 >= 0.5) 0.0 else 1.0
                n2 = if (v2 >= 0.5) 0.0 else 1.0
            } else {
                val dir = if (rng.nextBoolean()) 1.0 else -1.0
                n1 = clampDecision(c1, v1 + dir)
                n2 = clampDecision(c2, v2 - dir)
            }
            if (n1 == v1 || n2 == v2) continue
            val ev = evaluatePair(c1, n1, c2, n2)
            if (!ev.valid) continue
            if (max(0.0, rawViol + ev.rawViolDelta) > violTol) continue
            if (ev.objDelta < bestDelta) {
                bestDelta = ev.objDelta
                bestCol1 = c1
                bestVal1 = n1
                bestCol2 = c2
                bestVal2 = n2
            }
        }
        if (bestCol1 < 0) return false
        commitSingle(bestCol1, bestVal1)
        commitSingle(bestCol2, bestVal2)
        return true
    }

    // Least-degrading non-tabu feasible 1-move to escape local optima on QUBOs / lightly-constrained MIQPs.
    private fun tryTabuFeasibleEscape(stop: ExecutionControl): Boolean {
        val count = discreteDecisions.size
        if (count == 0) return false
        val window = min(count, tuning.spatialLsObjectiveWindow)
        var bestCol = -1
        var bestVal = 0.0
        var bestDelta = Double.POSITIVE_INFINITY
        for (i in 0 until window) {
            if (stop()) break
            val col = discreteDecisions[(objectiveCursor + i) % count]
            val dIdx = decisionIndexOfCol[col]
            if (dIdx >= 0 && stepCounter < tabuUntil[dIdx]) continue
            val spec = graph.columns[col]
            val cur = point[col]
            val cand = when (spec.kind) {
                BnbColumnKind.BOOLEAN -> if (cur >= 0.5) 0.0 else 1.0
                BnbColumnKind.INTEGER -> {
                    val step = if (rng.nextBoolean()) 1.0 else -1.0
                    val first = clampDecision(col, cur + step)
                    if (first != cur) first else clampDecision(col, cur - step)
                }
                else -> continue
            }
            if (cand == cur) continue
            val ev = evaluateSingle(col, cand)
            if (!ev.valid) continue
            if (max(0.0, rawViol + ev.rawViolDelta) > violTol) continue
            if (ev.objDelta < bestDelta) {
                bestDelta = ev.objDelta
                bestCol = col
                bestVal = cand
            }
        }
        objectiveCursor = (objectiveCursor + window) % count
        if (bestCol < 0) return false
        commitSingle(bestCol, bestVal)
        return true
    }

    // --- Continuous Newton / projected-gradient polish ---

    private fun tryPolishAndCheck(
        stop: ExecutionControl,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ): Boolean {
        if (!hasMovableReals || stop()) return false
        val start = buildFullCandidate()
        for (c in 0 until n) {
            val spec = graph.columns[c]
            if (spec.lower <= spec.upper) start[c] = start[c].coerceIn(spec.lower, spec.upper)
        }
        var polishCharge = 0L
        val countedStop = stop.counting { polishCharge += it }
        val polished = pointPolish.polish(start, countedStop)
        auxVisits += polishCharge
        if (polished == null || stop()) return false
        val repaired = graph.repairForwardNumerical(polished, stop)
        val beforeViol = rawViol
        val beforeObj = currentObj
        // Check source acceptance directly on the polished point.
        val accepted = checkPointAgainstSource(repaired, stop, onIncumbent)
        // Adopt polished point if it improved feasibility or feasible objective.
        val saved = point.copyOf()
        loadPoint(repaired)
        val improvedFeas = rawViol < beforeViol - SPATIAL_LS_SCORE_TOL
        val improvedObj = rawViol <= violTol &&
            (beforeViol > violTol || currentObj < beforeObj - SPATIAL_LS_SCORE_TOL)
        if (accepted || improvedFeas || improvedObj) {
            checkedAtCurrentDiscrete = true
            return true
        }
        loadPoint(saved)
        return false
    }

    private fun tryRepeatedContinuousPolish(
        stop: ExecutionControl,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ): Boolean {
        var anyImproved = false
        var rounds = 0
        while (rounds++ < tuning.spatialLsMaxConsecutivePolishSteps && !stop() && solvedSat == null) {
            val before = bestCheckedObj
            val beforeLive = currentObj
            if (!tryPolishAndCheck(stop, onIncumbent)) break
            val improved = bestCheckedObj < before - POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(before)) ||
                currentObj < beforeLive - POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(beforeLive))
            if (!improved) break
            anyImproved = true
        }
        return anyImproved
    }

    // --- Source checking & incumbent publication ---

    private fun checkCandidate(
        stop: ExecutionControl,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ): Boolean {
        checkedAtCurrentDiscrete = true
        uncheckedImprovingMoves = 0
        if (stop()) return false
        val candidate = buildFullCandidate()
        val repaired = graph.repairForwardNumerical(candidate, stop)
        return checkPointAgainstSource(repaired, stop, onIncumbent)
    }

    private fun checkPointAgainstSource(
        candidate: DoubleArray,
        stop: ExecutionControl,
        onIncumbent: ((MinimizeResult.WithSample) -> Unit)?,
    ): Boolean {
        if (stop()) return false
        // Skip redundant check if we already have a strictly better checked objective and no improvement possible.
        val extBefore = externalCutoff()
        val estObj = evaluateUnfoldedObjective(candidate)
        if (hasObjective && bestCheckedSample != null && estObj.isFinite()) {
            val cutoff = min(bestCheckedObj, extBefore)
            val skipMargin = max(config.feasibilityTolerance, SPATIAL_LS_CUTOFF_SKIP_REL_MARGIN * abs(cutoff))
            if (cutoff.isFinite() && estObj >= cutoff + skipMargin) {
                return false
            }
        }
        var checkWork = 0L
        val counted = stop.counting { checkWork += it }
        val outcome = witnessChecker.check(candidate, null, counted)
        auxVisits += checkWork
        if (outcome !is SpatialWitnessOutcome.Accepted) return false
        val sample = outcome.witness as? Sample ?: return false
        val obj = outcome.objective
        val exact = outcome.exactObjective
        val prevExact = bestCheckedExact
        val improvesLocal = bestCheckedSample == null ||
            (exact != null && prevExact != null && exact < prevExact) ||
            obj < bestCheckedObj
        val improvesGlobal = !extBefore.isFinite() ||
            (hasObjective && obj < extBefore - SPATIAL_LS_GLOBAL_IMPROVE_REL_TOL * max(1.0, abs(extBefore)))
        if (improvesGlobal) {
            movesSinceGlobalImprovement = 0L
            budgetGate?.grantImprovement()
        }
        if (improvesLocal) {
            bestCheckedObj = obj
            bestCheckedExact = exact
            bestCheckedSample = sample
            bestCheckedPoint = candidate.copyOf()
            sink.ls.recordIncumbent(
                objective = if (hasObjective) obj else Double.NaN,
                violation = 0.0,
                foundAtMs = sink.elapsedMs(),
            )
            onAcceptedPoint?.invoke(candidate.copyOf(), obj)
        }
        if (config.satisfactionOnly) {
            solvedSat = SolveResult.Sat(sample, sink.snapshot())
            return true
        }
        if (improvesLocal) {
            onIncumbent?.invoke(MinimizeResult.BestFound(sample, obj, TerminationReason.BudgetExhausted))
        }
        return true
    }

    // --- Initialization & restarts ---

    private fun initializePoint(startIndex: Long) {
        val shared = readSharedPoint()
        val useShared = shared != null && shared.size == n &&
            (shared !== lastAdoptedSharedVersion || profile == NumericalLsProfile.INTENSIFY_POLISH)
        if (useShared) {
            lastAdoptedSharedVersion = shared
            loadPoint(shared)
            if (startIndex > 0L) {
                val frac = if (profile == NumericalLsProfile.INTENSIFY_POLISH) {
                    tuning.spatialLsSharedIntensifyPerturb
                } else {
                    tuning.spatialLsSharedPerturb
                }
                perturbCurrentPoint(strengthFraction = frac)
            }
            return
        }
        val anchor = bestCheckedPoint
        if (anchor != null && startIndex > 0L &&
            (profile == NumericalLsProfile.INTENSIFY_POLISH || rng.nextDouble() < tuning.spatialLsAnchorRestartProb)
        ) {
            loadPoint(anchor)
            val frac = when (profile) {
                NumericalLsProfile.INTENSIFY_POLISH ->
                    tuning.spatialLsIntensifyPerturbBase * (1L + (startIndex % 3L))
                NumericalLsProfile.FEASIBILITY_JUMP -> tuning.spatialLsFjumpPerturb
                NumericalLsProfile.BALANCED ->
                    tuning.spatialLsBalancedPerturbBase + tuning.spatialLsBalancedPerturbStep * (startIndex % 3L)
            }
            perturbCurrentPoint(frac)
            return
        }
        // Fresh start inside variable boxes.
        val raw = DoubleArray(n)
        for (c in 0 until n) {
            val spec = graph.columns[c]
            raw[c] = when {
                spec.lower >= spec.upper -> spec.lower
                eliminated[c] || c == freeObjCol || opProducer[c] >= 0 -> 0.0
                startIndex == 0L && profile == NumericalLsProfile.BALANCED -> deterministicSeed(spec)
                else -> randomSeed(spec)
            }
        }
        loadPoint(raw)
    }

    private fun restartSearch(stop: ExecutionControl) {
        if (stop()) return
        restarts++
        stalls = 0
        tabuUntil.fill(0L)
        if (restarts % tuning.spatialLsWeightResetRestarts == 0L) {
            rowWeights.fill(1.0)
            boundWeights.fill(1.0)
            nonDefOpWeights.fill(1.0)
        }
        initializePoint(restarts)
        checkedAtCurrentDiscrete = false
    }

    private fun perturbCurrentPoint(strengthFraction: Double) {
        if (allDecisions.isEmpty()) return
        val k = max(1, ceil(allDecisions.size * strengthFraction).toInt())
        val updated = point.copyOf()
        repeat(k) {
            val col = allDecisions[rng.nextInt(allDecisions.size)]
            val spec = graph.columns[col]
            updated[col] = when (spec.kind) {
                BnbColumnKind.BOOLEAN -> if (updated[col] >= 0.5) 0.0 else 1.0
                BnbColumnKind.INTEGER -> {
                    val span = finiteSpan(spec, updated[col])
                    val scale = tuning.spatialLsIntPerturbBase + tuning.spatialLsIntPerturbSpan * rng.nextDouble()
                    val jump = max(1.0, round(span * scale))
                    clampDecision(col, updated[col] + if (rng.nextBoolean()) jump else -jump)
                }
                BnbColumnKind.REAL -> {
                    val span = finiteSpan(spec, updated[col])
                    val delta = (2.0 * rng.nextDouble() - 1.0) * tuning.spatialLsRealStepFraction * span
                    clampDecision(col, updated[col] + delta)
                }
            }
        }
        loadPoint(updated)
    }

    private fun deterministicSeed(spec: SpatialColumnSpec): Double = when (spec.kind) {
        BnbColumnKind.BOOLEAN -> if (rng.nextBoolean()) 1.0 else 0.0
        BnbColumnKind.INTEGER -> when {
            spec.lower.isFinite() && spec.upper.isFinite() -> round(0.5 * (spec.lower + spec.upper))
            spec.lower.isFinite() -> ceil(spec.lower)
            spec.upper.isFinite() -> floor(spec.upper)
            else -> 0.0
        }
        BnbColumnKind.REAL -> when {
            spec.lower.isFinite() && spec.upper.isFinite() -> 0.5 * (spec.lower + spec.upper)
            spec.lower.isFinite() -> spec.lower + 1.0
            spec.upper.isFinite() -> spec.upper - 1.0
            else -> 0.0
        }
    }

    private fun randomSeed(spec: SpatialColumnSpec): Double = when (spec.kind) {
        BnbColumnKind.BOOLEAN -> if (rng.nextBoolean()) 1.0 else 0.0
        BnbColumnKind.INTEGER -> {
            val intSpan = tuning.spatialLsUnboundedIntSeedSpan
            when {
                spec.lower.isFinite() && spec.upper.isFinite() -> {
                    val span = spec.upper - spec.lower
                    if (span < Int.MAX_VALUE.toDouble()) {
                        spec.lower + rng.nextInt(span.toInt() + 1).toDouble()
                    } else {
                        round(spec.lower + rng.nextDouble() * span)
                    }
                }
                spec.lower.isFinite() -> ceil(spec.lower) + rng.nextInt(intSpan).toDouble()
                spec.upper.isFinite() -> floor(spec.upper) - rng.nextInt(intSpan).toDouble()
                else -> (rng.nextInt(2 * intSpan + 1) - intSpan).toDouble()
            }
        }
        BnbColumnKind.REAL -> {
            val realSpan = tuning.spatialLsUnboundedRealSeedSpan
            when {
                spec.lower.isFinite() && spec.upper.isFinite() ->
                    spec.lower + rng.nextDouble() * (spec.upper - spec.lower)
                spec.lower.isFinite() -> spec.lower + rng.nextDouble() * realSpan
                spec.upper.isFinite() -> spec.upper - rng.nextDouble() * realSpan
                else -> (rng.nextDouble() * 2.0 - 1.0) * realSpan
            }
        }
    }

    private fun randomMoveValue(col: Int): Double {
        val spec = graph.columns[col]
        val cur = point[col]
        return when (spec.kind) {
            BnbColumnKind.BOOLEAN -> if (cur >= 0.5) 0.0 else 1.0
            BnbColumnKind.INTEGER -> {
                val step = if (rng.nextBoolean()) 1.0 else -1.0
                val next = clampDecision(col, cur + step)
                if (next != cur) next else clampDecision(col, cur - step)
            }
            BnbColumnKind.REAL -> {
                val span = finiteSpan(spec, cur)
                clampDecision(col, cur + (2.0 * rng.nextDouble() - 1.0) * tuning.spatialLsRealStepFraction * span)
            }
        }
    }

    // --- Full state load & incremental evaluation ---

    private fun loadPoint(source: DoubleArray) {
        for (c in 0 until n) {
            val spec = graph.columns[c]
            point[c] = when {
                spec.lower >= spec.upper -> spec.lower
                eliminated[c] || c == freeObjCol || opProducer[c] >= 0 -> source[c]
                else -> clampDecision(c, source[c])
            }
        }
        for (opIdx in definedOpsTopo) {
            val op = graph.ops[opIdx]
            val v = evalOperator(op, useTrial = false)
            point[op.result] = if (v.isFinite()) v else 0.0
        }
        for (r in 0 until numRows) {
            var s = 0.0
            val cols = rowCols[r]
            val coeffs = rowCoeffs[r]
            for (k in cols.indices) s += coeffs[k] * point[cols[k]]
            rowSums[r] = s
        }
        recomputeTotals()
        checkedAtCurrentDiscrete = false
        auxVisits += n.toLong() + numRows.toLong() + definedOpsTopo.size.toLong()
    }

    private fun recomputeTotals() {
        var rViol = 0.0
        var wViol = 0.0
        for (r in 0 until numRows) {
            val v = rowViolation(r, rowSums[r], isRowActive(r, useTrial = false))
            rViol += v
            wViol += rowWeights[r] * v
        }
        for (bIdx in boundedDefinedCols.indices) {
            val c = boundedDefinedCols[bIdx]
            val v = boundViolation(c, point[c])
            rViol += v
            wViol += boundWeights[bIdx] * v
        }
        for (ndIdx in nonDefOps.indices) {
            val v = nonDefOpViolation(nonDefOps[ndIdx], useTrial = false)
            rViol += v
            wViol += nonDefOpWeights[ndIdx] * v
        }
        rawViol = rViol
        weightedViol = wViol
        currentObj = evaluateUnfoldedObjective(point)
        if (rViol < bestWalkViol || (rViol <= violTol && currentObj < bestWalkObj)) {
            bestWalkViol = min(bestWalkViol, rViol)
            if (rViol <= violTol) bestWalkObj = min(bestWalkObj, currentObj)
            point.copyInto(bestWalkPoint)
            hasBestWalk = true
        }
    }

    private fun evaluateUnfoldedObjective(values: DoubleArray): Double {
        if (!hasObjective) return 0.0
        var total = effObjConst
        for (c in 0 until n) {
            val coeff = effObjCoeffs[c]
            if (coeff != 0.0) total += coeff * values[c]
        }
        return total
    }

    private fun buildFullCandidate(): DoubleArray {
        val candidate = point.copyOf()
        if (freeObjCol >= 0) {
            val row = graph.linearRows[freeObjRowIdx]
            var rhs = row.lower
            for (k in row.columns.indices) {
                val c = row.columns[k]
                if (c != freeObjCol) rhs -= row.coefficients[k] * candidate[c]
            }
            candidate[freeObjCol] = rhs / freeObjRowTargetCoeff
        }
        return candidate
    }

    private class MoveEval(
        var valid: Boolean = false,
        var rawViolDelta: Double = 0.0,
        var weightedViolDelta: Double = 0.0,
        var objDelta: Double = 0.0,
    )

    private val evalOut = MoveEval()

    private fun nextEvalStamp(): Int {
        evalStamp++
        if (evalStamp == Int.MAX_VALUE) {
            colStamp.fill(0)
            rowStamp.fill(0)
            opStamp.fill(0)
            evalStamp = 1
        }
        touchedCols.clear()
        touchedRows.clear()
        return evalStamp
    }

    private fun evaluateSingle(col: Int, newVal: Double): MoveEval {
        val stamp = nextEvalStamp()
        var objDelta = 0.0
        var rawDelta = 0.0
        var weightedDelta = 0.0

        fun touchRow(r: Int, delta: Double) {
            if (rowStamp[r] != stamp) {
                rowStamp[r] = stamp
                trialRowDelta[r] = delta
                touchedRows.add(r)
            } else {
                trialRowDelta[r] += delta
            }
        }

        fun applyColChange(c: Int, value: Double) {
            val delta = value - point[c]
            colStamp[c] = stamp
            trialVal[c] = value
            touchedCols.add(c)
            if (delta == 0.0) return
            val objCoeff = effObjCoeffs[c]
            if (objCoeff != 0.0) objDelta += objCoeff * delta
            val rList = rowsByCol[c]
            val pList = rowPosByCol[c]
            for (i in rList.indices) {
                val r = rList[i]
                touchRow(r, rowCoeffs[r][pList[i]] * delta)
            }
            for (r in activatorRows[c]) touchRow(r, 0.0)
        }

        applyColChange(col, newVal)
        val direct = directDefinedOps[col]
        if (direct.isNotEmpty()) {
            if (maxOpDepth == 1) {
                for (opIdx in direct) {
                    val op = graph.ops[opIdx]
                    val nextV = evalOperator(op, useTrial = true)
                    if (!nextV.isFinite()) {
                        evalOut.valid = false
                        return evalOut
                    }
                    val res = op.result
                    val oldV = point[res]
                    if (nextV != oldV) {
                        val bIdx = boundIdxOfCol[res]
                        if (bIdx >= 0) {
                            val dB = boundViolation(res, nextV) - boundViolation(res, oldV)
                            rawDelta += dB
                            weightedDelta += boundWeights[bIdx] * dB
                        }
                        applyColChange(res, nextV)
                    }
                }
            } else {
                var heapSize = 0
                fun heapPush(opIdx: Int) {
                    if (opStamp[opIdx] == stamp) return
                    opStamp[opIdx] = stamp
                    var idx = ++heapSize
                    val rank = topoRank[opIdx]
                    while (idx > 1) {
                        val parent = idx ushr 1
                        if (topoRank[opHeap[parent]] <= rank) break
                        opHeap[idx] = opHeap[parent]
                        idx = parent
                    }
                    opHeap[idx] = opIdx
                }
                fun heapPop(): Int {
                    val top = opHeap[1]
                    val last = opHeap[heapSize--]
                    if (heapSize > 0) {
                        var idx = 1
                        val rank = topoRank[last]
                        while (true) {
                            val left = idx shl 1
                            if (left > heapSize) break
                            val right = left + 1
                            val best = if (right <= heapSize && topoRank[opHeap[right]] < topoRank[opHeap[left]]) {
                                right
                            } else left
                            if (topoRank[opHeap[best]] >= rank) break
                            opHeap[idx] = opHeap[best]
                            idx = best
                        }
                        opHeap[idx] = last
                    }
                    return top
                }
                for (opIdx in direct) heapPush(opIdx)
                while (heapSize > 0) {
                    val opIdx = heapPop()
                    val op = graph.ops[opIdx]
                    val nextV = evalOperator(op, useTrial = true)
                    if (!nextV.isFinite()) {
                        evalOut.valid = false
                        return evalOut
                    }
                    val res = op.result
                    val oldV = if (colStamp[res] == stamp) trialVal[res] else point[res]
                    if (nextV != oldV) {
                        val bIdx = boundIdxOfCol[res]
                        if (bIdx >= 0) {
                            val dB = boundViolation(res, nextV) - boundViolation(res, point[res])
                            rawDelta += dB
                            weightedDelta += boundWeights[bIdx] * dB
                        }
                        applyColChange(res, nextV)
                        for (child in directDefinedOps[res]) heapPush(child)
                    }
                }
            }
        }

        // Accumulate row violation deltas.
        for (i in 0 until touchedRows.size) {
            val r = touchedRows[i]
            val oldV = rowViolation(r, rowSums[r], isRowActive(r, useTrial = false))
            val newV = rowViolation(r, rowSums[r] + trialRowDelta[r], isRowActive(r, useTrial = true))
            val dV = newV - oldV
            rawDelta += dV
            weightedDelta += rowWeights[r] * dV
        }

        // Accumulate non-defined operator violation deltas.
        if (nonDefOps.isNotEmpty()) {
            for (i in 0 until touchedCols.size) {
                val c = touchedCols[i]
                for (ndIdx in nonDefOpsByCol[c]) {
                    val opIdx = nonDefOps[ndIdx]
                    if (opStamp[opIdx] == stamp) continue
                    opStamp[opIdx] = stamp
                    val oldV = nonDefOpViolation(opIdx, useTrial = false)
                    val newV = nonDefOpViolation(opIdx, useTrial = true)
                    if (!newV.isFinite()) {
                        evalOut.valid = false
                        return evalOut
                    }
                    val dV = newV - oldV
                    rawDelta += dV
                    weightedDelta += nonDefOpWeights[ndIdx] * dV
                }
            }
        }

        auxVisits += (touchedCols.size + touchedRows.size).toLong().coerceAtLeast(1L)
        evalOut.valid = objDelta.isFinite() && rawDelta.isFinite() && weightedDelta.isFinite()
        evalOut.rawViolDelta = rawDelta
        evalOut.weightedViolDelta = weightedDelta
        evalOut.objDelta = objDelta
        return evalOut
    }

    private fun evaluatePair(col1: Int, val1: Double, col2: Int, val2: Double): MoveEval {
        val old1 = point[col1]
        val ev1 = evaluateSingle(col1, val1)
        if (!ev1.valid) return ev1
        val raw1 = ev1.rawViolDelta
        val w1 = ev1.weightedViolDelta
        val obj1 = ev1.objDelta
        // Temporarily apply col1, evaluate col2, then revert col1 cleanly.
        val savedPoint = DoubleArray(touchedCols.size) { point[touchedCols[it]] }
        val savedCols = IntArray(touchedCols.size) { touchedCols[it] }
        val savedRows = IntArray(touchedRows.size) { touchedRows[it] }
        val savedRowSums = DoubleArray(touchedRows.size) { rowSums[touchedRows[it]] }
        for (i in savedCols.indices) point[savedCols[i]] = trialVal[savedCols[i]]
        for (i in savedRows.indices) rowSums[savedRows[i]] += trialRowDelta[savedRows[i]]
        val ev2 = evaluateSingle(col2, val2)
        val valid = ev2.valid
        val totalRaw = raw1 + ev2.rawViolDelta
        val totalW = w1 + ev2.weightedViolDelta
        val totalObj = obj1 + ev2.objDelta
        for (i in savedCols.indices) point[savedCols[i]] = savedPoint[i]
        for (i in savedRows.indices) rowSums[savedRows[i]] = savedRowSums[i]
        point[col1] = old1
        evalOut.valid = valid && totalRaw.isFinite() && totalW.isFinite() && totalObj.isFinite()
        evalOut.rawViolDelta = totalRaw
        evalOut.weightedViolDelta = totalW
        evalOut.objDelta = totalObj
        return evalOut
    }

    private fun commitSingle(col: Int, newVal: Double) {
        val ev = evaluateSingle(col, newVal)
        if (!ev.valid) return
        for (i in 0 until touchedCols.size) {
            val c = touchedCols[i]
            point[c] = trialVal[c]
        }
        for (i in 0 until touchedRows.size) {
            val r = touchedRows[i]
            rowSums[r] += trialRowDelta[r]
        }
        stepCounter++
        val dIdx = decisionIndexOfCol[col]
        if (dIdx >= 0 && tuning.spatialLsTabuTenure > 0) {
            val jitter = if (tuning.spatialLsTabuJitter > 0) rng.nextInt(tuning.spatialLsTabuJitter + 1) else 0
            tabuUntil[dIdx] = stepCounter + tuning.spatialLsTabuTenure + jitter
        }
        // Recompute totals periodically to avoid floating-point drift on accumulated deltas.
        if (stepCounter % tuning.spatialLsRecomputeCadence == 0L) {
            recomputeTotals()
        } else {
            rawViol = max(0.0, rawViol + ev.rawViolDelta)
            weightedViol = max(0.0, weightedViol + ev.weightedViolDelta)
            currentObj += ev.objDelta
            if (rawViol < bestWalkViol || (rawViol <= violTol && currentObj < bestWalkObj)) {
                bestWalkViol = min(bestWalkViol, rawViol)
                if (rawViol <= violTol) bestWalkObj = min(bestWalkObj, currentObj)
                point.copyInto(bestWalkPoint)
                hasBestWalk = true
            }
        }
    }

    // --- Constraint violations & adaptive weights ---

    private fun isRowActive(r: Int, useTrial: Boolean): Boolean {
        val act = rowActivator[r]
        if (act < 0) return true
        val v = if (useTrial && colStamp[act] == evalStamp) trialVal[act] else point[act]
        return (v >= 0.5) == rowActiveWhenTrue[r]
    }

    private fun rowViolation(r: Int, sum: Double, active: Boolean): Double {
        if (!active) return 0.0
        val tol = rowTol[r]
        val excess = when {
            sum < rowLo[r] - tol -> rowLo[r] - sum
            sum > rowHi[r] + tol -> sum - rowHi[r]
            else -> 0.0
        }
        return if (excess == 0.0) 0.0 else excess / rowScale[r]
    }

    private fun boundViolation(col: Int, value: Double): Double {
        val spec = graph.columns[col]
        val tol = config.feasibilityTolerance
        val excess = when {
            spec.lower.isFinite() && value < spec.lower - tol -> spec.lower - value
            spec.upper.isFinite() && value > spec.upper + tol -> value - spec.upper
            else -> 0.0
        }
        if (excess == 0.0) return 0.0
        val loMag = if (spec.lower.isFinite()) abs(spec.lower) else 0.0
        val hiMag = if (spec.upper.isFinite()) abs(spec.upper) else 0.0
        val scale = max(1.0, max(loMag, hiMag))
        return excess / scale
    }

    private fun nonDefOpViolation(opIdx: Int, useTrial: Boolean): Double {
        val op = graph.ops[opIdx]
        val expected = evalOperator(op, useTrial)
        if (!expected.isFinite()) return Double.POSITIVE_INFINITY
        val actual = if (useTrial && colStamp[op.result] == evalStamp) trialVal[op.result] else point[op.result]
        val diff = abs(actual - expected)
        val scale = max(1.0, max(abs(actual), abs(expected)))
        return if (diff <= violTol * scale) 0.0 else diff / scale
    }

    private fun collectViolatedConstraints() {
        violatedRowBuf.clear()
        violatedBoundBuf.clear()
        violatedOpBuf.clear()
        for (r in 0 until numRows) {
            if (rowViolation(r, rowSums[r], isRowActive(r, useTrial = false)) > 0.0) violatedRowBuf.add(r)
        }
        for (bIdx in boundedDefinedCols.indices) {
            if (boundViolation(boundedDefinedCols[bIdx], point[boundedDefinedCols[bIdx]]) > 0.0) {
                violatedBoundBuf.add(bIdx)
            }
        }
        for (ndIdx in nonDefOps.indices) {
            if (nonDefOpViolation(nonDefOps[ndIdx], useTrial = false) > 0.0) violatedOpBuf.add(ndIdx)
        }
    }

    private fun bumpWeights() {
        collectViolatedConstraints()
        for (i in 0 until violatedRowBuf.size) rowWeights[violatedRowBuf[i]] += 1.0
        for (i in 0 until violatedBoundBuf.size) boundWeights[violatedBoundBuf[i]] += 1.0
        for (i in 0 until violatedOpBuf.size) nonDefOpWeights[violatedOpBuf[i]] += 1.0
        weightBumps++
        if (weightBumps % tuning.spatialLsWeightSmoothCadence == 0) {
            val f = tuning.spatialLsWeightSmoothFactor
            val bias = 1.0 - f
            for (r in rowWeights.indices) rowWeights[r] = rowWeights[r] * f + bias
            for (b in boundWeights.indices) boundWeights[b] = boundWeights[b] * f + bias
            for (o in nonDefOpWeights.indices) nonDefOpWeights[o] = nonDefOpWeights[o] * f + bias
        }
        recomputeTotals()
    }

    // --- Fast binary64 operator evaluation (zero allocation) ---

    @Suppress("CyclomaticComplexMethod")
    private fun evalOperator(op: SpatialOpNode, useTrial: Boolean): Double {
        fun arg(i: Int): Double {
            val c = op.arguments[i]
            return if (useTrial && colStamp[c] == evalStamp) trialVal[c] else point[c]
        }
        return when (val kind = op.operator) {
            NonlinearOperator.Product -> arg(0) * arg(1)
            NonlinearOperator.Square -> {
                val x = arg(0)
                x * x
            }
            NonlinearOperator.Reciprocal -> {
                val x = arg(0)
                if (x == 0.0) Double.NaN else 1.0 / x
            }
            NonlinearOperator.Quotient -> {
                val b = arg(1)
                if (b == 0.0) Double.NaN else arg(0) / b
            }
            is NonlinearOperator.IntPower -> arg(0).pow(kind.exponent)
            NonlinearOperator.Sqrt -> {
                val x = arg(0)
                if (x < 0.0) Double.NaN else sqrt(x)
            }
            is NonlinearOperator.RationalPower -> {
                val x = arg(0)
                val e = kind.exponent.toDouble()
                when {
                    x == 0.0 && e > 0.0 -> 0.0
                    x <= 0.0 -> Double.NaN
                    else -> x.pow(e)
                }
            }
            is NonlinearOperator.SignedPower -> {
                val x = arg(0)
                val e = kind.exponent.toDouble()
                when {
                    x == 0.0 -> 0.0
                    x < 0.0 -> -((-x).pow(e))
                    else -> x.pow(e)
                }
            }
            NonlinearOperator.VariablePower -> {
                val a = arg(0)
                if (a <= 0.0) Double.NaN else a.pow(arg(1))
            }
            NonlinearOperator.Exp -> exp(arg(0))
            is NonlinearOperator.ExpBase -> kind.base.toDouble().pow(arg(0))
            NonlinearOperator.Log -> {
                val x = arg(0)
                if (x <= 0.0) Double.NaN else ln(x)
            }
            is NonlinearOperator.LogBase -> {
                val x = arg(0)
                if (x <= 0.0) Double.NaN else ln(x) / ln(kind.base.toDouble())
            }
            NonlinearOperator.Logistic -> {
                val x = arg(0)
                val d = exp(-abs(x))
                (if (x < 0.0) d else 1.0) / (1.0 + d)
            }
            NonlinearOperator.Sin -> sin(arg(0))
            NonlinearOperator.Cos -> cos(arg(0))
            NonlinearOperator.Tan -> tan(arg(0))
            NonlinearOperator.Asin -> asin(arg(0))
            NonlinearOperator.Acos -> acos(arg(0))
            NonlinearOperator.Atan -> atan(arg(0))
            is NonlinearOperator.Atan2 -> atan2(arg(0), arg(1))
            NonlinearOperator.Sinh -> sinh(arg(0))
            NonlinearOperator.Cosh -> cosh(arg(0))
            NonlinearOperator.Tanh -> tanh(arg(0))
            NonlinearOperator.Asinh -> asinh(arg(0))
            NonlinearOperator.Acosh -> acosh(arg(0))
            NonlinearOperator.Atanh -> atanh(arg(0))
            is NonlinearOperator.EuclideanNorm -> {
                var sumSq = 0.0
                for (i in op.arguments.indices) {
                    val v = arg(i)
                    sumSq += v * v
                }
                sqrt(sumSq)
            }
            NonlinearOperator.Abs -> abs(arg(0))
            is NonlinearOperator.Minimum -> {
                var m = arg(0)
                for (i in 1 until op.arguments.size) m = min(m, arg(i))
                m
            }
            is NonlinearOperator.Maximum -> {
                var m = arg(0)
                for (i in 1 until op.arguments.size) m = max(m, arg(i))
                m
            }
        }
    }

    // --- Helpers & termination ---

    private fun clampDecision(col: Int, value: Double): Double {
        val spec = graph.columns[col]
        val clamped = value.coerceIn(spec.lower, spec.upper)
        return when (spec.kind) {
            BnbColumnKind.BOOLEAN -> if (clamped >= 0.5) 1.0 else 0.0
            BnbColumnKind.INTEGER -> round(clamped).coerceIn(spec.lower, spec.upper)
            BnbColumnKind.REAL -> clamped
        }
    }

    private fun finiteSpan(spec: SpatialColumnSpec, cur: Double): Double = when {
        spec.lower.isFinite() && spec.upper.isFinite() -> max(1.0, spec.upper - spec.lower)
        else -> max(1.0, abs(cur))
    }

    private fun recordMove() {
        moves++
        movesSinceGlobalImprovement++
    }

    private fun flushBudget() {
        val dm = moves - chargedMoves
        val curAuxWork = auxVisits / PROPAGATION_WORK_PER_NODE
        val da = curAuxWork - chargedAuxWork
        val gate = budgetGate
        if (gate != null) {
            if (dm > 0L) {
                chargedMoves = moves
                gate.spendMoves(dm)
            }
            if (da > 0L) {
                chargedAuxWork = curAuxWork
                gate.spendWork(da)
            }
            return
        }
        val nb = nodeBudget ?: return
        if (dm > 0L) {
            chargedMoves = moves
            val allowedMoves = minOf(dm, nb.allowance.movesLeft())
            if (allowedMoves > 0L) nb.allowance.spendMoves(allowedMoves)
        }
        if (da > 0L) {
            chargedAuxWork = curAuxWork
            val allowedWork = minOf(da, nb.decisionsLeft())
            if (allowedWork > 0L) nb.allowance.spendWork(allowedWork)
        }
    }

    private fun stopReason(stop: ExecutionControl): TerminationReason = when {
        stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }

    private fun finishOptimize(reason: TerminationReason): MinimizeResult {
        flushBudget()
        sink.ls.recordWork(moves = moves, restarts = restarts, stalls = totalStalls)
        sink.stop()
        val snap = sink.snapshot()
        val best = bestCheckedSample
        val out = if (best != null && bestCheckedObj.isFinite()) {
            MinimizeResult.BestFound(best, bestCheckedObj, reason, snap)
        } else {
            MinimizeResult.Unknown(reason, snap)
        }
        terminalResult = out
        return out
    }

    private fun finishSolve(reason: TerminationReason): SolveResult {
        flushBudget()
        sink.ls.recordWork(moves = moves, restarts = restarts, stalls = totalStalls)
        sink.stop()
        val snap = sink.snapshot()
        val out = solvedSat ?: SolveResult.Unknown(reason, snap)
        terminalSolveResult = out
        return out
    }

    override fun close() {
        if (closed) return
        closed = true
        flushBudget()
        sink.ls.recordWork(moves = moves, restarts = restarts, stalls = totalStalls)
        sink.stop()
    }
}
