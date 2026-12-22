package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.isTranscendental
import com.eignex.klause.arithmetic.nonlinear.numericalQuotientBox
import com.eignex.klause.arithmetic.nonlinear.outwardAddLower
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

/** Premise recorded for a column bound change during spatial FBBT or branching. */
internal sealed interface SpatialPremise {
    data object Root : SpatialPremise
    data class Decision(
        val column: Int,
        val upper: Boolean,
        val bound: ExactLpNumber,
        val kind: BnbColumnKind,
    ) : SpatialPremise
    class LinearRow(val rowIndex: Int, val parentIds: IntArray) : SpatialPremise
    class Operator(val opIndex: Int, val parentIds: IntArray) : SpatialPremise
}

/**
 * Conflict explanation produced when spatial propagation empties a column box.
 *
 * Integer-row cutting-planes learning is valid ONLY when [allowsIntegerRowLearning] is `true`
 * (every premise in the conflict chain involves only integer or Boolean bounds, never a real-column
 * bound or nonlinear operator deduction).
 */
internal data class SpatialConflictExplanation(
    val conflictColumn: Int,
    val decisions: List<SpatialPremise.Decision>,
    val involvesRealBound: Boolean,
    val numericalSessionOnly: Boolean,
) {
    /** Cutting-planes integer-row rounding is permitted iff no real bound or nonlinear deduction participated. */
    val allowsIntegerRowLearning: Boolean get() = !involvesRealBound
}

internal class SpatialPremiseLog(numColumns: Int, private val graph: SpatialExpressionGraph) {
    private val nodes = ArrayList<SpatialPremise>(64).apply { add(SpatialPremise.Root) }
    private val lowerPremiseId = IntArray(numColumns)
    private val upperPremiseId = IntArray(numColumns)

    fun recordDecision(column: Int, upper: Boolean, bound: ExactLpNumber) {
        val kind = graph.columns[column].kind
        val id = nodes.size
        nodes.add(SpatialPremise.Decision(column, upper, bound, kind))
        if (upper) upperPremiseId[column] = id else lowerPremiseId[column] = id
    }

    fun addLinearRow(rowIndex: Int, row: SpatialLinearRow): Int {
        val parents = IntArrayList(row.columns.size * 2)
        for (c in row.columns) appendColumnPremises(c, parents)
        val id = nodes.size
        nodes.add(SpatialPremise.LinearRow(rowIndex, parents.toIntArray()))
        return id
    }

    fun addOperator(opIndex: Int, op: SpatialOpNode): Int {
        val parents = IntArrayList((op.arguments.size + 1) * 2)
        for (c in op.arguments) appendColumnPremises(c, parents)
        appendColumnPremises(op.result, parents)
        val id = nodes.size
        nodes.add(SpatialPremise.Operator(opIndex, parents.toIntArray()))
        return id
    }

    fun recordLower(column: Int, premiseId: Int) {
        lowerPremiseId[column] = premiseId
    }

    fun recordUpper(column: Int, premiseId: Int) {
        upperPremiseId[column] = premiseId
    }

    fun explainConflict(
        conflictColumn: Int,
        extraPremiseId: Int = 0,
        numericalSessionOnly: Boolean,
        forceInvolvesReal: Boolean = false,
        stop: ExecutionControl = ExecutionControl.Never,
    ): SpatialConflictExplanation {
        val visited = BooleanArray(nodes.size)
        val stack = IntArrayDeque(initialCapacity = 16)
        val decisions = LinkedHashSet<SpatialPremise.Decision>()
        var involvesReal = forceInvolvesReal || graph.columns[conflictColumn].kind == BnbColumnKind.REAL
        fun push(id: Int) {
            if (id > 0 && !visited[id]) {
                visited[id] = true
                stack.addLast(id)
            }
        }
        push(lowerPremiseId[conflictColumn])
        push(upperPremiseId[conflictColumn])
        push(extraPremiseId)
        while (stack.isNotEmpty()) {
            if (stop()) {
                involvesReal = true
                break
            }
            when (val cur = nodes[stack.removeLast()]) {
                SpatialPremise.Root -> Unit
                is SpatialPremise.Decision -> {
                    if (cur.kind == BnbColumnKind.REAL) involvesReal = true
                    decisions.add(cur)
                }
                is SpatialPremise.LinearRow -> {
                    val row = graph.linearRows[cur.rowIndex]
                    for (c in row.columns) {
                        if (graph.columns[c].kind == BnbColumnKind.REAL) involvesReal = true
                    }
                    for (p in cur.parentIds) push(p)
                }
                is SpatialPremise.Operator -> {
                    involvesReal = true
                    for (p in cur.parentIds) push(p)
                }
            }
        }
        return SpatialConflictExplanation(
            conflictColumn = conflictColumn,
            decisions = decisions.toList(),
            involvesRealBound = involvesReal,
            numericalSessionOnly = numericalSessionOnly,
        )
    }

    private fun appendColumnPremises(column: Int, out: IntArrayList) {
        val lo = lowerPremiseId[column]
        val hi = upperPremiseId[column]
        if (lo != 0) out.add(lo)
        if (hi != 0 && hi != lo) out.add(hi)
    }
}

internal sealed interface SpatialPropagationResult {
    data class Tightened(val changedColumns: IntArray) : SpatialPropagationResult
    data class Conflict(val explanation: SpatialConflictExplanation) : SpatialPropagationResult
}

/**
 * Worklist feasibility-based bound tightening (FBBT) over [SpatialExpressionGraph] linear rows and
 * nonlinear operators from [NonlinearFunctionTable], supporting both outward binary64 numerical mode
 * and certified rational exact mode.
 */
internal object SpatialPropagator {
    private const val MAX_PROPAGATION_STEPS = 4096
    private const val MAX_EXACT_PROPAGATION_STEPS = 128
    private const val MIN_REL_IMPROVEMENT = 1e-9
    private const val MIN_EXACT_REL_IMPROVEMENT = 1e-4

    fun propagateNumerical(
        graph: SpatialExpressionGraph,
        boxes: Array<RealBox>,
        premiseLog: SpatialPremiseLog? = null,
        integralityTol: Double = 1e-7,
        activeGuardedRows: List<SpatialLinearRow> = emptyList(),
        operatorAbsTol: Double = 0.0,
        operatorRelTol: Double = 0.0,
        stop: ExecutionControl = ExecutionControl.Never,
    ): SpatialPropagationResult {
        val n = graph.numColumns
        val inQueue = BooleanArray(n)
        val queue = IntArrayDeque(initialCapacity = n.coerceAtLeast(8))
        val touched = BooleanArray(n)
        val strictLower = BooleanArray(n) { graph.columns[it].strictLower }
        val strictUpper = BooleanArray(n) { graph.columns[it].strictUpper }
        val liveGuarded = ArrayList<SpatialLinearRow>(activeGuardedRows)
        val guardedActivated = BooleanArray(graph.guardedRows.size)

        fun enqueue(col: Int) {
            if (!inQueue[col]) {
                inQueue[col] = true
                queue.addLast(col)
            }
        }

        fun activateGuardedFor(col: Int) {
            if (graph.guardedRows.isEmpty()) return
            for (gIdx in graph.guardedRows.indices) {
                if (guardedActivated[gIdx]) continue
                val g = graph.guardedRows[gIdx]
                if (g.activatorColumn != col) continue
                val active = if (g.activeWhenTrue) boxes[col].lower >= 0.5 else boxes[col].upper <= 0.5
                if (active) {
                    guardedActivated[gIdx] = true
                    liveGuarded.add(g.row)
                    for (rc in g.row.columns) enqueue(rc)
                }
            }
        }

        // First enforce discrete integrality on initial boxes and seed the worklist.
        for (col in 0 until n) {
            val tightened = tightenDiscreteNumerical(graph.columns[col].kind, boxes[col], integralityTol)
            val nextStrictLo = if (tightened.lower > boxes[col].lower) false else strictLower[col]
            val nextStrictHi = if (tightened.upper < boxes[col].upper) false else strictUpper[col]
            if (tightened.isEmpty || (tightened.isPoint && (nextStrictLo || nextStrictHi))) {
                val expl = premiseLog?.explainConflict(col, numericalSessionOnly = true, stop = stop)
                    ?: SpatialConflictExplanation(col, emptyList(), graph.columns[col].kind == BnbColumnKind.REAL, true)
                return SpatialPropagationResult.Conflict(expl)
            }
            if (tightened != boxes[col]) {
                strictLower[col] = nextStrictLo
                strictUpper[col] = nextStrictHi
                boxes[col] = tightened
                touched[col] = true
            }
            activateGuardedFor(col)
            enqueue(col)
        }

        var steps = 0
        while (queue.isNotEmpty() && steps < MAX_PROPAGATION_STEPS && !stop()) {
            val col = queue.removeFirst()
            inQueue[col] = false
            steps++
            activateGuardedFor(col)

            // 1. Propagate incident linear rows.
            for (rowIdx in graph.rowsByColumn[col]) {
                if (stop()) break
                val conflictCol = propagateLinearRowNumerical(
                    graph, graph.linearRows[rowIdx], rowIdx, boxes, strictLower, strictUpper,
                    premiseLog, integralityTol, ::enqueue, touched,
                )
                if (conflictCol >= 0) {
                    val expl = premiseLog?.explainConflict(
                        conflictCol,
                        premiseLog.addLinearRow(rowIdx, graph.linearRows[rowIdx]),
                        numericalSessionOnly = true,
                        stop = stop,
                    ) ?: SpatialConflictExplanation(conflictCol, emptyList(), true, true)
                    return SpatialPropagationResult.Conflict(expl)
                }
            }
            if (liveGuarded.isNotEmpty()) {
                var gIdx = 0
                while (gIdx < liveGuarded.size) {
                    if (stop()) break
                    val gRow = liveGuarded[gIdx++]
                    if (col !in gRow.columns) continue
                    val conflictCol = propagateLinearRowNumerical(
                        graph, gRow, -1, boxes, strictLower, strictUpper,
                        premiseLog, integralityTol, ::enqueue, touched,
                    )
                    if (conflictCol >= 0) {
                        val rowHasReal = gRow.columns.any { graph.columns[it].kind == BnbColumnKind.REAL }
                        val expl = premiseLog?.explainConflict(
                            conflictCol,
                            numericalSessionOnly = true,
                            forceInvolvesReal = rowHasReal,
                            stop = stop,
                        ) ?: SpatialConflictExplanation(conflictCol, emptyList(), true, true)
                        return SpatialPropagationResult.Conflict(expl)
                    }
                }
            }

            // 2. Propagate incident nonlinear operators (forward + backward via unified table).
            for (opIdx in graph.opsByColumn[col]) {
                if (stop()) break
                val op = graph.ops[opIdx]
                val effectiveOp = refineStrictOperator(op, boxes, strictLower, strictUpper)
                val argBoxes = List(op.arguments.size) { boxes[op.arguments[it]] }
                val fwd = NonlinearFunctionTable.forwardNumerical(effectiveOp, argBoxes) { stop.charge(1L) }
                if (fwd.isEmpty) {
                    val expl = premiseLog?.explainConflict(
                        op.result,
                        premiseLog.addOperator(opIdx, op),
                        numericalSessionOnly = true,
                        stop = stop,
                    ) ?: SpatialConflictExplanation(op.result, emptyList(), true, true)
                    return SpatialPropagationResult.Conflict(expl)
                }
                val relaxedFwd = relaxImageBox(fwd, operatorAbsTol, operatorRelTol)
                val nextRes = tightenDiscreteNumerical(
                    graph.columns[op.result].kind,
                    boxes[op.result].intersect(relaxedFwd),
                    integralityTol,
                )
                val nextResStrictLo = if (nextRes.lower > boxes[op.result].lower) false else strictLower[op.result]
                val nextResStrictHi = if (nextRes.upper < boxes[op.result].upper) false else strictUpper[op.result]
                if (nextRes.isEmpty || (nextRes.isPoint && (nextResStrictLo || nextResStrictHi))) {
                    val expl = premiseLog?.explainConflict(
                        op.result,
                        premiseLog.addOperator(opIdx, op),
                        numericalSessionOnly = true,
                        stop = stop,
                    ) ?: SpatialConflictExplanation(op.result, emptyList(), true, true)
                    return SpatialPropagationResult.Conflict(expl)
                }
                if (isMeaningfulTightening(boxes[op.result], nextRes)) {
                    val loMoved = nextRes.lower > boxes[op.result].lower
                    val hiMoved = nextRes.upper < boxes[op.result].upper
                    if (premiseLog != null && (loMoved || hiMoved)) {
                        val premId = premiseLog.addOperator(opIdx, op)
                        if (loMoved) premiseLog.recordLower(op.result, premId)
                        if (hiMoved) premiseLog.recordUpper(op.result, premId)
                    }
                    strictLower[op.result] = nextResStrictLo
                    strictUpper[op.result] = nextResStrictHi
                    boxes[op.result] = nextRes
                    touched[op.result] = true
                    activateGuardedFor(op.result)
                    enqueue(op.result)
                }

                val targetImg = relaxImageBox(boxes[op.result], operatorAbsTol, operatorRelTol)
                val bwd = NonlinearFunctionTable.backwardNumerical(effectiveOp, argBoxes, targetImg) {
                    stop.charge(1L)
                }
                if (bwd == null) {
                    val targetCol = op.arguments.firstOrNull() ?: op.result
                    val expl = premiseLog?.explainConflict(
                        targetCol,
                        premiseLog.addOperator(opIdx, op),
                        numericalSessionOnly = true,
                        stop = stop,
                    ) ?: SpatialConflictExplanation(targetCol, emptyList(), true, true)
                    return SpatialPropagationResult.Conflict(expl)
                }
                for (k in op.arguments.indices) {
                    val argCol = op.arguments[k]
                    val nextArg = tightenDiscreteNumerical(
                        graph.columns[argCol].kind,
                        boxes[argCol].intersect(bwd[k]),
                        integralityTol,
                    )
                    val nextArgStrictLo = if (nextArg.lower > boxes[argCol].lower) false else strictLower[argCol]
                    val nextArgStrictHi = if (nextArg.upper < boxes[argCol].upper) false else strictUpper[argCol]
                    if (nextArg.isEmpty || (nextArg.isPoint && (nextArgStrictLo || nextArgStrictHi))) {
                        val expl = premiseLog?.explainConflict(
                            argCol,
                            premiseLog.addOperator(opIdx, op),
                            numericalSessionOnly = true,
                            stop = stop,
                        ) ?: SpatialConflictExplanation(argCol, emptyList(), true, true)
                        return SpatialPropagationResult.Conflict(expl)
                    }
                    if (isMeaningfulTightening(boxes[argCol], nextArg)) {
                        val loMoved = nextArg.lower > boxes[argCol].lower
                        val hiMoved = nextArg.upper < boxes[argCol].upper
                        if (premiseLog != null && (loMoved || hiMoved)) {
                            val premId = premiseLog.addOperator(opIdx, op)
                            if (loMoved) premiseLog.recordLower(argCol, premId)
                            if (hiMoved) premiseLog.recordUpper(argCol, premId)
                        }
                        strictLower[argCol] = nextArgStrictLo
                        strictUpper[argCol] = nextArgStrictHi
                        boxes[argCol] = nextArg
                        touched[argCol] = true
                        activateGuardedFor(argCol)
                        enqueue(argCol)
                    }
                }
            }
        }

        val changed = IntArrayList()
        for (col in 0 until n) if (touched[col]) changed.add(col)
        return SpatialPropagationResult.Tightened(changed.toIntArray())
    }

    private fun refineStrictOperator(
        op: SpatialOpNode,
        boxes: Array<RealBox>,
        strictLower: BooleanArray,
        strictUpper: BooleanArray,
    ): NonlinearOperator {
        val atan2 = op.operator as? NonlinearOperator.Atan2 ?: return op.operator
        val ordCol = op.arguments[0]
        val absCol = op.arguments[1]
        val ordExcludesZero = (boxes[ordCol].lower == 0.0 && strictLower[ordCol]) ||
            (boxes[ordCol].upper == 0.0 && strictUpper[ordCol])
        val absExcludesZero = (boxes[absCol].lower == 0.0 && strictLower[absCol]) ||
            (boxes[absCol].upper == 0.0 && strictUpper[absCol])
        if (!ordExcludesZero && !absExcludesZero) return atan2
        return atan2.copy(
            ordinateIncludesZero = atan2.ordinateIncludesZero && !ordExcludesZero,
            abscissaIncludesZero = atan2.abscissaIncludesZero && !absExcludesZero,
        )
    }

    @Suppress("LongParameterList", "CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun propagateLinearRowNumerical(
        graph: SpatialExpressionGraph,
        row: SpatialLinearRow,
        rowIdx: Int,
        boxes: Array<RealBox>,
        strictLower: BooleanArray,
        strictUpper: BooleanArray,
        premiseLog: SpatialPremiseLog?,
        integralityTol: Double,
        enqueue: (Int) -> Unit,
        touched: BooleanArray,
    ): Int {
        val m = row.columns.size
        if (m == 0) return -1
        var totalLo = 0.0
        var totalHi = 0.0
        var infLoCount = 0
        var infHiCount = 0
        val termLo = DoubleArray(m)
        val termHi = DoubleArray(m)
        var maxMag = 0.0
        var magFinite = true
        for (k in 0 until m) {
            val coeffBox = row.coeffBox(k)
            if (coeffBox.isPoint && coeffBox.lower == 0.0) continue
            val term = coeffBox.timesOutward(boxes[row.columns[k]])
            termLo[k] = term.lower
            termHi[k] = term.upper
            if (term.lower.isFinite()) totalLo = outwardAddLower(totalLo, term.lower)
            else infLoCount++
            if (term.upper.isFinite()) totalHi = outwardAddUpper(totalHi, term.upper)
            else infHiCount++
            if (row.readsSlack && row.rowRelTol > 0.0 && magFinite) {
                if (term.lower.isFinite() && term.upper.isFinite()) {
                    maxMag = outwardAddUpper(maxMag, maxOf(abs(term.lower), abs(term.upper)))
                } else {
                    magFinite = false
                }
            }
        }
        val effLower: Double
        val effUpper: Double
        if (!row.readsSlack || (row.rowAbsTol <= 0.0 && row.rowRelTol <= 0.0)) {
            effLower = row.lower
            effUpper = row.upper
        } else if (row.rowRelTol >= 1.0) {
            effLower = if (row.strictLower) row.lower else Double.NEGATIVE_INFINITY
            effUpper = if (row.strictUpper) row.upper else Double.POSITIVE_INFINITY
        } else if (row.rowRelTol > 0.0 && !magFinite) {
            if (m == 1) {
                effLower = if (row.lower.isFinite() && !row.strictLower) {
                    singleTermRelaxedLowerDouble(row.lower, row.rowAbsTol, row.rowRelTol)
                } else {
                    row.lower
                }
                effUpper = if (row.upper.isFinite() && !row.strictUpper) {
                    singleTermRelaxedUpperDouble(row.upper, row.rowAbsTol, row.rowRelTol)
                } else {
                    row.upper
                }
            } else {
                effLower = if (row.strictLower) row.lower else Double.NEGATIVE_INFINITY
                effUpper = if (row.strictUpper) row.upper else Double.POSITIVE_INFINITY
            }
        } else {
            effLower = if (row.lower.isFinite() && !row.strictLower) {
                val relSlack = if (row.rowRelTol > 0.0) {
                    (row.rowRelTol * maxOf(abs(row.lower), maxMag)).nextUp()
                } else {
                    0.0
                }
                outwardAddLower(row.lower, -maxOf(row.rowAbsTol, relSlack))
            } else {
                row.lower
            }
            effUpper = if (row.upper.isFinite() && !row.strictUpper) {
                val relSlack = if (row.rowRelTol > 0.0) {
                    (row.rowRelTol * maxOf(abs(row.upper), maxMag)).nextUp()
                } else {
                    0.0
                }
                outwardAddUpper(row.upper, maxOf(row.rowAbsTol, relSlack))
            } else {
                row.upper
            }
        }
        // Check row activity feasibility (including strict boundary violations).
        if (infHiCount == 0 && effLower.isFinite() &&
            (totalHi < effLower || (row.strictLower && totalHi == effLower))
        ) {
            return row.columns[0]
        }
        if (infLoCount == 0 && effUpper.isFinite() &&
            (totalLo > effUpper || (row.strictUpper && totalLo == effUpper))
        ) {
            return row.columns[0]
        }

        for (k in 0 until m) {
            val coeffBox = row.coeffBox(k)
            if (coeffBox.isPoint && coeffBox.lower == 0.0) continue
            val col = row.columns[k]
            val rhsLo: Double
            val rhsHi: Double
            if (m == 1) {
                rhsLo = effLower
                rhsHi = effUpper
            } else {
                val restLo = when {
                    infLoCount == 0 -> outwardAddLower(totalLo, -termLo[k])
                    infLoCount == 1 && !termLo[k].isFinite() -> totalLo
                    else -> Double.NEGATIVE_INFINITY
                }
                val restHi = when {
                    infHiCount == 0 -> outwardAddUpper(totalHi, -termHi[k])
                    infHiCount == 1 && !termHi[k].isFinite() -> totalHi
                    else -> Double.POSITIVE_INFINITY
                }
                rhsLo = if (effLower.isFinite() && restHi.isFinite()) {
                    outwardAddLower(effLower, -restHi)
                } else {
                    Double.NEGATIVE_INFINITY
                }
                rhsHi = if (effUpper.isFinite() && restLo.isFinite()) {
                    outwardAddUpper(effUpper, -restLo)
                } else {
                    Double.POSITIVE_INFINITY
                }
            }
            if (!rhsLo.isFinite() && !rhsHi.isFinite()) continue
            val implied = numericalQuotientBox(RealBox(rhsLo, rhsHi), coeffBox)
            val next = tightenDiscreteNumerical(
                graph.columns[col].kind,
                boxes[col].intersect(implied),
                integralityTol,
            )
            if (next.isEmpty) return col
            val loMoved = next.lower > boxes[col].lower
            val hiMoved = next.upper < boxes[col].upper
            val impStrictLo = m == 1 &&
                ((coeffBox.lower > 0.0 && row.strictLower) || (coeffBox.upper < 0.0 && row.strictUpper)) &&
                implied.lower.isFinite() && next.lower == implied.lower
            val impStrictHi = m == 1 &&
                ((coeffBox.lower > 0.0 && row.strictUpper) || (coeffBox.upper < 0.0 && row.strictLower)) &&
                implied.upper.isFinite() && next.upper == implied.upper
            val nextStrictLo = if (loMoved) impStrictLo else (strictLower[col] || impStrictLo)
            val nextStrictHi = if (hiMoved) impStrictHi else (strictUpper[col] || impStrictHi)
            if (next.isPoint && (nextStrictLo || nextStrictHi)) return col
            if (isMeaningfulTightening(boxes[col], next)) {
                if (rowIdx >= 0 && premiseLog != null && (loMoved || hiMoved)) {
                    val premId = premiseLog.addLinearRow(rowIdx, row)
                    if (loMoved) premiseLog.recordLower(col, premId)
                    if (hiMoved) premiseLog.recordUpper(col, premId)
                }
                strictLower[col] = nextStrictLo
                strictUpper[col] = nextStrictHi
                boxes[col] = next
                touched[col] = true
                enqueue(col)
            } else {
                var strictChanged = false
                if (!loMoved && nextStrictLo && !strictLower[col]) {
                    strictLower[col] = true
                    strictChanged = true
                }
                if (!hiMoved && nextStrictHi && !strictUpper[col]) {
                    strictUpper[col] = true
                    strictChanged = true
                }
                if (strictChanged) enqueue(col)
            }
        }
        return -1
    }

    @Suppress("LongParameterList")
    fun propagateExact(
        graph: SpatialExpressionGraph,
        boxes: Array<ExactBox>,
        arithmetic: TranscendentalArithmetic,
        premiseLog: SpatialPremiseLog? = null,
        terms: Int = 8,
        pointOnlyTranscendentalOps: Boolean = false,
        stop: ExecutionControl = ExecutionControl.Never,
    ): SpatialPropagationResult {
        val n = graph.numColumns
        val inQueue = BooleanArray(n)
        val queue = IntArrayDeque(initialCapacity = n.coerceAtLeast(8))
        val touched = BooleanArray(n)
        val opDirty = BooleanArray(graph.ops.size) { true }

        fun markOpsDirty(col: Int, excludeOp: Int = -1) {
            for (o in graph.opsByColumn[col]) {
                if (o != excludeOp) opDirty[o] = true
            }
        }

        fun enqueue(col: Int) {
            if (!inQueue[col]) {
                inQueue[col] = true
                queue.addLast(col)
            }
        }

        for (col in 0 until n) {
            val tightened = tightenDiscreteExact(graph.columns[col].kind, boxes[col])
            if (tightened.isEmpty) {
                val expl = premiseLog?.explainConflict(col, numericalSessionOnly = false, stop = stop)
                    ?: SpatialConflictExplanation(
                        col,
                        emptyList(),
                        graph.columns[col].kind == BnbColumnKind.REAL,
                        false,
                    )
                return SpatialPropagationResult.Conflict(expl)
            }
            if (tightened != boxes[col]) {
                boxes[col] = tightened
                touched[col] = true
            }
            enqueue(col)
        }

        var steps = 0
        while (queue.isNotEmpty() && steps < MAX_EXACT_PROPAGATION_STEPS && !stop()) {
            val col = queue.removeFirst()
            inQueue[col] = false
            steps++

            for (rowIdx in graph.rowsByColumn[col]) {
                if (stop()) break
                val conflictCol = propagateLinearRowExact(
                    graph,
                    rowIdx,
                    boxes,
                    premiseLog,
                    { changedCol ->
                        markOpsDirty(changedCol)
                        enqueue(changedCol)
                    },
                    touched,
                )
                if (conflictCol >= 0) {
                    val expl = premiseLog?.explainConflict(
                        conflictCol,
                        premiseLog.addLinearRow(rowIdx, graph.linearRows[rowIdx]),
                        numericalSessionOnly = false,
                        stop = stop,
                    ) ?: SpatialConflictExplanation(conflictCol, emptyList(), true, false)
                    return SpatialPropagationResult.Conflict(expl)
                }
            }

            for (opIdx in graph.opsByColumn[col]) {
                if (stop()) break
                if (!opDirty[opIdx]) continue
                opDirty[opIdx] = false
                val op = graph.ops[opIdx]
                val argBoxes = List(op.arguments.size) { boxes[op.arguments[it]] }
                val skipSeries = pointOnlyTranscendentalOps && op.operator.isTranscendental()
                val rawFwd = if (skipSeries && !argBoxes.all { it.isPoint }) {
                    exactStaticRange(op.operator)
                } else {
                    try {
                        NonlinearFunctionTable.forwardExact(op.operator, argBoxes, arithmetic, terms)
                    } catch (_: com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit) {
                        continue
                    }
                }
                val fwd = roundExactBoxOutward(rawFwd, arithmetic)
                val nextRes = tightenDiscreteExact(graph.columns[op.result].kind, boxes[op.result].intersect(fwd))
                if (nextRes.isEmpty) {
                    val expl = premiseLog?.explainConflict(
                        op.result,
                        premiseLog.addOperator(opIdx, op),
                        numericalSessionOnly = false,
                        stop = stop,
                    ) ?: SpatialConflictExplanation(op.result, emptyList(), true, false)
                    return SpatialPropagationResult.Conflict(expl)
                }
                if (isExactTightening(boxes[op.result], nextRes)) {
                    val loMoved = nextRes.lower != boxes[op.result].lower
                    val hiMoved = nextRes.upper != boxes[op.result].upper
                    if (premiseLog != null && (loMoved || hiMoved)) {
                        val premId = premiseLog.addOperator(opIdx, op)
                        if (loMoved) premiseLog.recordLower(op.result, premId)
                        if (hiMoved) premiseLog.recordUpper(op.result, premId)
                    }
                    boxes[op.result] = nextRes
                    touched[op.result] = true
                    markOpsDirty(op.result, excludeOp = opIdx)
                    enqueue(op.result)
                }

                if (skipSeries) {
                    val staticDom = exactStaticArgDomain(op.operator, argBoxes, boxes[op.result])
                    if (staticDom == null) {
                        val targetCol = op.arguments.firstOrNull() ?: op.result
                        val expl = premiseLog?.explainConflict(
                            targetCol,
                            premiseLog.addOperator(opIdx, op),
                            numericalSessionOnly = false,
                            stop = stop,
                        ) ?: SpatialConflictExplanation(targetCol, emptyList(), true, false)
                        return SpatialPropagationResult.Conflict(expl)
                    }
                    for (k in op.arguments.indices) {
                        val argCol = op.arguments[k]
                        val nextArg = tightenDiscreteExact(graph.columns[argCol].kind, staticDom[k])
                        if (nextArg.isEmpty) {
                            val expl = premiseLog?.explainConflict(
                                argCol,
                                premiseLog.addOperator(opIdx, op),
                                numericalSessionOnly = false,
                                stop = stop,
                            ) ?: SpatialConflictExplanation(argCol, emptyList(), true, false)
                            return SpatialPropagationResult.Conflict(expl)
                        }
                        if (isExactTightening(boxes[argCol], nextArg)) {
                            boxes[argCol] = nextArg
                            touched[argCol] = true
                            markOpsDirty(argCol, excludeOp = opIdx)
                            enqueue(argCol)
                        }
                    }
                    continue
                }

                val bwd = try {
                    NonlinearFunctionTable.backwardExact(
                        op.operator, argBoxes, boxes[op.result], arithmetic, terms,
                    )
                } catch (_: com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit) {
                    continue
                }
                if (bwd == null) {
                    val targetCol = op.arguments.firstOrNull() ?: op.result
                    val expl = premiseLog?.explainConflict(
                        targetCol,
                        premiseLog.addOperator(opIdx, op),
                        numericalSessionOnly = false,
                        stop = stop,
                    ) ?: SpatialConflictExplanation(targetCol, emptyList(), true, false)
                    return SpatialPropagationResult.Conflict(expl)
                }
                for (k in op.arguments.indices) {
                    val argCol = op.arguments[k]
                    val roundedArg = roundExactBoxOutward(bwd[k], arithmetic)
                    val nextArg = tightenDiscreteExact(
                        graph.columns[argCol].kind,
                        boxes[argCol].intersect(roundedArg),
                    )
                    if (nextArg.isEmpty) {
                        val expl = premiseLog?.explainConflict(
                            argCol,
                            premiseLog.addOperator(opIdx, op),
                            numericalSessionOnly = false,
                            stop = stop,
                        ) ?: SpatialConflictExplanation(argCol, emptyList(), true, false)
                        return SpatialPropagationResult.Conflict(expl)
                    }
                    if (isExactTightening(boxes[argCol], nextArg)) {
                        val loMoved = nextArg.lower != boxes[argCol].lower
                        val hiMoved = nextArg.upper != boxes[argCol].upper
                        if (premiseLog != null && (loMoved || hiMoved)) {
                            val premId = premiseLog.addOperator(opIdx, op)
                            if (loMoved) premiseLog.recordLower(argCol, premId)
                            if (hiMoved) premiseLog.recordUpper(argCol, premId)
                        }
                        boxes[argCol] = nextArg
                        touched[argCol] = true
                        markOpsDirty(argCol, excludeOp = opIdx)
                        enqueue(argCol)
                    }
                }
            }
        }

        val changed = IntArrayList()
        for (col in 0 until n) if (touched[col]) changed.add(col)
        return SpatialPropagationResult.Tightened(changed.toIntArray())
    }

    private fun propagateLinearRowExact(
        graph: SpatialExpressionGraph,
        rowIdx: Int,
        boxes: Array<ExactBox>,
        premiseLog: SpatialPremiseLog?,
        enqueue: (Int) -> Unit,
        touched: BooleanArray,
    ): Int {
        val row = graph.linearRows[rowIdx]
        val m = row.columns.size
        if (m == 0) return -1
        var totalLo = BigFraction.ZERO
        var totalHi = BigFraction.ZERO
        var infLoCount = 0
        var infHiCount = 0
        val coeffs = Array(m) { row.exactCoeff(it) }
        val termLo = arrayOfNulls<BigFraction>(m)
        val termHi = arrayOfNulls<BigFraction>(m)
        for (k in 0 until m) {
            val a = coeffs[k]
            if (a.isZero) continue
            val b = boxes[row.columns[k]]
            val lo = if (a.signum() > 0) b.lower?.times(a) else b.upper?.times(a)
            val hi = if (a.signum() > 0) b.upper?.times(a) else b.lower?.times(a)
            termLo[k] = lo
            termHi[k] = hi
            if (lo != null) totalLo += lo else infLoCount++
            if (hi != null) totalHi += hi else infHiCount++
        }
        val rowLo = row.exactLower
        val rowHi = row.exactUpper
        if (infHiCount == 0 && rowLo != null && (totalHi < rowLo || (row.strictLower && totalHi == rowLo))) {
            return row.columns[0]
        }
        if (infLoCount == 0 && rowHi != null && (totalLo > rowHi || (row.strictUpper && totalLo == rowHi))) {
            return row.columns[0]
        }
        for (k in 0 until m) {
            val a = coeffs[k]
            if (a.isZero) continue
            val col = row.columns[k]
            val restLo = when {
                infLoCount == 0 -> totalLo - requireNotNull(termLo[k])
                infLoCount == 1 && termLo[k] == null -> totalLo
                else -> null
            }
            val restHi = when {
                infHiCount == 0 -> totalHi - requireNotNull(termHi[k])
                infHiCount == 1 && termHi[k] == null -> totalHi
                else -> null
            }
            val rhsLo = if (rowLo != null && restHi != null) rowLo - restHi else null
            val rhsHi = if (rowHi != null && restLo != null) rowHi - restLo else null
            if (rhsLo == null && rhsHi == null) continue
            val invA = a.reciprocal()
            val implied = if (a.signum() > 0) {
                ExactBox(rhsLo?.times(invA), rhsHi?.times(invA))
            } else {
                ExactBox(rhsHi?.times(invA), rhsLo?.times(invA))
            }
            val next = tightenDiscreteExact(graph.columns[col].kind, boxes[col].intersect(implied))
            if (next.isEmpty) return col
            if (isExactTightening(boxes[col], next)) {
                val loMoved = next.lower != boxes[col].lower
                val hiMoved = next.upper != boxes[col].upper
                if (premiseLog != null && (loMoved || hiMoved)) {
                    val premId = premiseLog.addLinearRow(rowIdx, row)
                    if (loMoved) premiseLog.recordLower(col, premId)
                    if (hiMoved) premiseLog.recordUpper(col, premId)
                }
                boxes[col] = next
                touched[col] = true
                enqueue(col)
            }
        }
        return -1
    }

    private fun singleTermRelaxedLowerDouble(lo: Double, absTol: Double, relTol: Double): Double {
        val byAbs = outwardAddLower(lo, -absTol)
        val byRelBound = outwardAddLower(lo, -(relTol * abs(lo)).nextUp())
        val byRelVal = if (lo >= 0.0) {
            (lo / (1.0 + relTol).nextUp()).nextDown()
        } else {
            (lo / (1.0 - relTol).nextDown()).nextDown()
        }
        return minOf(byAbs, byRelBound, byRelVal)
    }

    private fun singleTermRelaxedUpperDouble(hi: Double, absTol: Double, relTol: Double): Double {
        val byAbs = outwardAddUpper(hi, absTol)
        val byRelBound = outwardAddUpper(hi, (relTol * abs(hi)).nextUp())
        val byRelVal = if (hi >= 0.0) {
            (hi / (1.0 - relTol).nextDown()).nextUp()
        } else {
            (hi / (1.0 + relTol).nextUp()).nextUp()
        }
        return maxOf(byAbs, byRelBound, byRelVal)
    }

    private fun relaxImageBox(box: RealBox, absTol: Double, relTol: Double): RealBox {
        if (box.isEmpty || (absTol <= 0.0 && relTol <= 0.0)) return box
        if (relTol >= 1.0) return RealBox.ENTIRE
        val effRel = if (relTol > 0.0) ((2.0 * relTol) / (1.0 - relTol)).nextUp() else 0.0
        val lo = if (box.lower.isFinite()) {
            val slack = maxOf(absTol, (effRel * abs(box.lower)).nextUp())
            outwardAddLower(box.lower, -slack)
        } else {
            Double.NEGATIVE_INFINITY
        }
        val hi = if (box.upper.isFinite()) {
            val slack = maxOf(absTol, (effRel * abs(box.upper)).nextUp())
            outwardAddUpper(box.upper, slack)
        } else {
            Double.POSITIVE_INFINITY
        }
        return RealBox(lo, hi)
    }

    private fun tightenDiscreteNumerical(kind: BnbColumnKind, box: RealBox, tol: Double): RealBox {
        if (box.isEmpty || kind == BnbColumnKind.REAL) return box
        var lo = if (box.lower.isFinite()) ceil(box.lower - tol) else box.lower
        var hi = if (box.upper.isFinite()) floor(box.upper + tol) else box.upper
        if (kind == BnbColumnKind.BOOLEAN) {
            lo = maxOf(lo, 0.0)
            hi = minOf(hi, 1.0)
        }
        return RealBox(lo, hi)
    }

    private fun tightenDiscreteExact(kind: BnbColumnKind, box: ExactBox): ExactBox {
        if (box.isEmpty || kind == BnbColumnKind.REAL) return box
        var lo = box.lower?.ceil()
        var hi = box.upper?.floor()
        if (kind == BnbColumnKind.BOOLEAN) {
            lo = if (lo == null || lo < BigFraction.ZERO) BigFraction.ZERO else lo
            hi = if (hi == null || hi > BigFraction.ONE) BigFraction.ONE else hi
        }
        return ExactBox(lo, hi)
    }

    // A bound that leaves zero counts at any size: an operand kept off zero bounds what it divides, and a large operand
    // can turn the smallest one into a conflict. Each side leaves zero once, so this adds no slow convergence.
    private fun isMeaningfulTightening(old: RealBox, next: RealBox): Boolean {
        if ((old.lower <= 0.0 && next.lower > 0.0) || (old.upper >= 0.0 && next.upper < 0.0)) return true
        if (next.isEmpty || (!old.isPoint && next.isPoint)) return true
        val loImproved = (!old.lower.isFinite() && next.lower.isFinite()) ||
            (next.lower > old.lower && (next.lower - old.lower) > MIN_REL_IMPROVEMENT * maxOf(1.0, abs(old.lower)))
        val hiImproved = (!old.upper.isFinite() && next.upper.isFinite()) ||
            (next.upper < old.upper && (old.upper - next.upper) > MIN_REL_IMPROVEMENT * maxOf(1.0, abs(old.upper)))
        return loImproved || hiImproved
    }

    private fun isExactTightening(old: ExactBox, next: ExactBox): Boolean {
        if (next.isEmpty || (!old.isPoint && next.isPoint)) return true
        val loImproved = (old.lower == null && next.lower != null) ||
            (old.lower != null && next.lower != null && next.lower > old.lower &&
                significantExactMove(old.lower, next.lower))
        val hiImproved = (old.upper == null && next.upper != null) ||
            (old.upper != null && next.upper != null && next.upper < old.upper &&
                significantExactMove(old.upper, next.upper))
        return loImproved || hiImproved
    }

    private fun significantExactMove(old: BigFraction, next: BigFraction): Boolean {
        val oldD = old.toDouble()
        val nextD = next.toDouble()
        if (!oldD.isFinite() || !nextD.isFinite()) return true
        return abs(nextD - oldD) > MIN_EXACT_REL_IMPROVEMENT * maxOf(1.0, abs(oldD))
    }

    private fun roundExactBoxOutward(box: ExactBox, arithmetic: TranscendentalArithmetic): ExactBox {
        if (box.isEmpty || box.isPoint) return box
        val lo = box.lower?.let { roundOutwardIfWide(it, upper = false, arithmetic) }
        val hi = box.upper?.let { roundOutwardIfWide(it, upper = true, arithmetic) }
        return if (lo === box.lower && hi === box.upper) box else ExactBox(lo, hi)
    }

    private fun roundOutwardIfWide(
        value: BigFraction,
        upper: Boolean,
        arithmetic: TranscendentalArithmetic,
    ): BigFraction {
        if (value.maxBitLength() <= 64) return value
        val scale = BigFraction.ofLong(1L shl 32)
        val scaled = arithmetic.multiply(if (upper) value else value.negated(), scale)
        val ceiled = scaled.ceil()
        return arithmetic.divide(if (upper) ceiled else ceiled.negated(), scale)
    }

    private fun exactStaticRange(op: NonlinearOperator): ExactBox = when (op) {
        NonlinearOperator.Exp, is NonlinearOperator.ExpBase -> ExactBox.NONNEGATIVE
        NonlinearOperator.Sin, NonlinearOperator.Cos, NonlinearOperator.Tanh -> ExactBox.UNIT
        NonlinearOperator.Logistic -> ExactBox(BigFraction.ZERO, BigFraction.ONE)
        NonlinearOperator.Cosh -> ExactBox(BigFraction.ONE, null)
        else -> ExactBox.ENTIRE
    }

    private fun exactStaticArgDomain(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
    ): List<ExactBox>? = when (op) {
        NonlinearOperator.Exp, is NonlinearOperator.ExpBase ->
            if (image.upper != null && image.upper.signum() <= 0) null else args
        NonlinearOperator.Log, is NonlinearOperator.LogBase -> {
            val tightened = args[0].intersect(ExactBox.NONNEGATIVE)
            if (tightened.isEmpty || (tightened.upper != null && tightened.upper.signum() <= 0)) null
            else listOf(tightened)
        }
        NonlinearOperator.Asin, NonlinearOperator.Acos -> {
            val tightened = args[0].intersect(ExactBox.UNIT)
            if (tightened.isEmpty) null else listOf(tightened)
        }
        NonlinearOperator.Logistic ->
            if ((image.upper != null && image.upper.signum() <= 0) ||
                (image.lower != null && image.lower >= BigFraction.ONE)
            ) null else args
        else -> args
    }
}
