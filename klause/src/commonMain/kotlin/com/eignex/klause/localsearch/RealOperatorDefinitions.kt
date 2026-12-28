package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.arithmetic.proposeRealFunctionInverseTargets
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Move
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs
import kotlin.math.pow
import kotlin.math.sqrt

// Acyclic topological DAG of defined real operator outputs (`y = f(args)`). Maintaining defined real columns
// automatically during probes and committed moves prevents single-variable steps on an input from breaking every
// downstream real definition, while clamping outputs into their declared bounds keeps out-of-range evaluations
// penalized through the defining factor's violation degree.
internal class RealOperatorDefinitions private constructor(
    private val factorIds: IntArray,
    private val outputs: IntArray,
    private val computed: Array<ComputedReal>,
    private val realConsumers: Array<IntArray>,
    private val intConsumers: Array<IntArray>,
    private val nodeOfReal: IntArray,
    private val definingFactorMask: BooleanArray,
    private val readsRealArr: BooleanArray,
    private val readsIntArr: BooleanArray,
) {
    val size: Int get() = outputs.size

    // Reusable per-state min-heap and visit stamps for zero-allocation cone traversal.
    private var stamp = 0
    private val nodeStamp = IntArray(outputs.size)
    private val heap = IntArray(maxOf(8, outputs.size + 1))
    private var heapSize = 0

    fun isDefined(realVar: Int): Boolean = realVar in nodeOfReal.indices && nodeOfReal[realVar] >= 0

    fun definingFactor(realVar: Int): Int {
        val idx = if (realVar in nodeOfReal.indices) nodeOfReal[realVar] else -1
        return if (idx >= 0) factorIds[idx] else -1
    }

    fun isDefiningFactor(factorId: Int): Boolean =
        factorId in definingFactorMask.indices && definingFactorMask[factorId]

    fun readsReal(realVar: Int): Boolean = realVar in readsRealArr.indices && readsRealArr[realVar]

    fun readsInt(intVar: Int): Boolean = intVar in readsIntArr.indices && readsIntArr[intVar]

    // Recomputes every defined real output in topological order directly on the assignment before factor init.
    fun sweep(state: LocalSearchState) {
        val reader = RealReader { state.assignment.realValue(it) }
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        for (idx in outputs.indices) {
            val raw = computed[idx].value(state, reader)
            if (raw.isFinite()) {
                val r = outputs[idx]
                state.assignment.setReal(r, raw.coerceIn(lower[r], upper[r]))
            }
        }
    }

    fun forEachAffected(
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
        action: (realVar: Int) -> Unit,
    ) {
        seedCone(move, net, affected)
        while (heapSize > 0) {
            val idx = heapPop()
            val r = outputs[idx]
            action(r)
            enqueueConsumers(realConsumers[r])
        }
    }

    fun propagate(
        state: LocalSearchState,
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
        onUpdatedReal: ((Int) -> Unit)? = null,
    ) {
        seedCone(move, net, affected)
        val reader = RealReader { state.assignment.realValue(it) }
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        while (heapSize > 0) {
            val idx = heapPop()
            val r = outputs[idx]
            if (!moveSetsRealVar(move, r)) {
                val raw = computed[idx].value(state, reader)
                if (raw.isFinite()) {
                    val target = raw.coerceIn(lower[r], upper[r])
                    if (target.toRawBits() != state.assignment.realValue(r).toRawBits()) {
                        state.applyRealSet(r, target)
                        onUpdatedReal?.invoke(r)
                    }
                }
            }
            enqueueConsumers(realConsumers[r])
        }
    }

    // Picks one searched ancestor input of defined real `realVar`, or -1 when none exists.
    fun randomSearchedInput(state: LocalSearchState, realVar: Int): Int {
        var cur = realVar
        repeat(state.tuning.repairMaxDepth) {
            val idx = nodeOfReal[cur]
            if (idx < 0) return cur
            val ops = computed[idx].operands
            if (ops.isEmpty()) return -1
            cur = ops[state.rng.nextInt(ops.size)]
        }
        return if (nodeOfReal[cur] < 0) cur else -1
    }

    // Translates a repair request `realVar := targetValue` backwards through defining operators onto searched inputs.
    fun proposeInverseRepairs(
        state: LocalSearchState,
        realVar: Int,
        targetValue: Double,
        sink: MoveSink,
        depth: Int = 0,
    ): Boolean {
        val idx = if (realVar in nodeOfReal.indices) nodeOfReal[realVar] else -1
        if (idx < 0 || depth >= state.tuning.repairMaxDepth || !targetValue.isFinite()) return false
        val factor = state.problem.factors[factorIds[idx]]
        var emitted = false
        fun offerReal(operand: Int, operandTarget: Double) {
            if (!operandTarget.isFinite()) return
            val clamped = operandTarget.coerceIn(state.problem.realLower[operand], state.problem.realUpper[operand])
            if (clamped == state.assignment.realValue(operand)) return
            if (isDefined(operand)) {
                if (proposeInverseRepairs(state, operand, clamped, sink, depth + 1)) emitted = true
            } else {
                sink.addRealSet(operand, clamped)
                emitted = true
            }
        }
        when (factor) {
            is RealFunction -> {
                val a0 = state.assignment.realValue(factor.arguments[0])
                val a1 = if (factor.arguments.size > 1) state.assignment.realValue(factor.arguments[1]) else 0.0
                proposeRealFunctionInverseTargets(
                    factor.kind, a0, a1, targetValue, state.realSolveTolerance,
                ) { pos, target -> offerReal(factor.arguments[pos], target) }
            }
            is Product -> proposeProductInverse(state, factor, targetValue, sink, ::offerReal)
            is Power -> proposePowerInverse(factor, targetValue, ::offerReal)
            is Abs -> if (factor.isReal && targetValue >= 0.0) {
                offerReal(factor.operand, targetValue)
                if (targetValue > 0.0) offerReal(factor.operand, -targetValue)
            }
            else -> Unit
        }
        return emitted
    }

    private fun proposeProductInverse(
        state: LocalSearchState,
        factor: Product,
        targetValue: Double,
        sink: MoveSink,
        offerReal: (Int, Double) -> Unit,
    ) {
        when (factor.kind) {
            Product.Kind.REAL -> {
                val a = factor.a
                val b = factor.b
                if (a == b) {
                    if (targetValue >= 0.0) {
                        val root = sqrt(targetValue)
                        offerReal(a, root)
                        if (root > 0.0) offerReal(a, -root)
                    }
                } else {
                    val va = state.assignment.realValue(a)
                    val vb = state.assignment.realValue(b)
                    if (vb != 0.0) offerReal(a, targetValue / vb)
                    if (va != 0.0) offerReal(b, targetValue / va)
                }
            }
            Product.Kind.MIXED -> {
                val iv = state.assignment.intValue(factor.intOperand).toDouble()
                val rv = state.assignment.realValue(factor.realOperand)
                if (iv != 0.0) offerReal(factor.realOperand, targetValue / iv)
                if (rv != 0.0) {
                    val raw = targetValue / rv
                    if (raw.isFinite() && abs(raw) < Long.MAX_VALUE.toDouble()) {
                        val clamped = state.rootDomains[factor.intOperand].clamp(raw.toLong())
                        if (clamped != state.assignment.intValue(factor.intOperand)) {
                            sink.addChannelingIntSet(state, factor.intOperand, clamped)
                        }
                    }
                }
            }
            Product.Kind.INTEGER -> Unit
        }
    }

    private fun proposePowerInverse(factor: Power, targetValue: Double, offerReal: (Int, Double) -> Unit) {
        val base = (factor.base as? Power.Coordinate.Real)?.id?.index ?: return
        val exp = factor.exponent
        if (exp <= 0) return
        if (targetValue >= 0.0 || (exp and 1) != 0) {
            val mag = abs(targetValue).pow(1.0 / exp)
            offerReal(base, if (targetValue < 0.0) -mag else mag)
            if (targetValue > 0.0 && (exp and 1) == 0) offerReal(base, -mag)
        }
    }

    private fun seedCone(move: Move, net: InvariantNetwork?, affected: IntArrayList?) {
        nextStamp()
        heapSize = 0
        fun seedMove(part: Move) {
            when (part) {
                is Move.RealSet -> if (readsRealArr[part.varId]) enqueueConsumers(realConsumers[part.varId])
                is Move.IntSet -> if (readsIntArr[part.varId]) enqueueConsumers(intConsumers[part.varId])
                is Move.BoolFlip -> Unit
                is Move.Compound -> for (sub in part.parts) seedMove(sub)
            }
        }
        seedMove(move)
        if (net != null && affected != null) {
            for (pos in 0 until affected.size) {
                val node = net.node(affected[pos])
                if (!node.outIsBool && readsIntArr[node.out]) enqueueConsumers(intConsumers[node.out])
            }
        }
    }

    private fun nextStamp() {
        stamp++
        if (stamp == Int.MAX_VALUE) {
            nodeStamp.fill(0)
            stamp = 1
        }
    }

    private fun enqueueConsumers(consumers: IntArray) {
        for (idx in consumers) {
            if (nodeStamp[idx] != stamp) {
                nodeStamp[idx] = stamp
                heapPush(idx)
            }
        }
    }

    private fun heapPush(nodeIdx: Int) {
        var pos = heapSize++
        heap[pos] = nodeIdx
        while (pos > 0) {
            val parent = (pos - 1) ushr 1
            if (heap[parent] <= nodeIdx) break
            heap[pos] = heap[parent]
            pos = parent
        }
        heap[pos] = nodeIdx
    }

    private fun heapPop(): Int {
        val top = heap[0]
        val last = heap[--heapSize]
        if (heapSize > 0) {
            var pos = 0
            val half = heapSize ushr 1
            while (pos < half) {
                var child = (pos shl 1) + 1
                val right = child + 1
                if (right < heapSize && heap[right] < heap[child]) child = right
                if (last <= heap[child]) break
                heap[pos] = heap[child]
                pos = child
            }
            heap[pos] = last
        }
        return top
    }

    companion object {
        fun detect(
            problem: Problem,
            linearDefs: RealLinearDefinitions?,
        ): RealOperatorDefinitions? {
            if (problem.numRealVars == 0) return null
            val candidates = collectCandidates(problem, linearDefs) ?: return null
            val topoRaw = topologicalOrder(candidates) ?: return null
            return assemble(problem, candidates, topoRaw)
        }

        private class CandidateSet(
            val rawReals: IntArrayList,
            val rawIndex: IntArray,
            val candidateFactor: IntArray,
            val computedByFactor: Array<ComputedReal?>,
        )

        private fun collectCandidates(
            problem: Problem,
            linearDefs: RealLinearDefinitions?,
        ): CandidateSet? {
            val candidateFactor = IntArray(problem.numRealVars) { -1 }
            val candidateCount = IntArray(problem.numRealVars)
            val computedByFactor = arrayOfNulls<ComputedReal>(problem.numFactors)
            for (fid in 0 until problem.numFactors) {
                val factor = problem.factors[fid]
                if (factor is Product && factor.finiteChoices != null) continue
                val computed = ComputedReal.of(factor) ?: continue
                val out = computed.result
                if (out !in 0 until problem.numRealVars) continue
                if (linearDefs != null && linearDefs.definingFactor(out) >= 0) continue
                if (problem.realLower[out] == problem.realUpper[out]) continue
                if (computed.operands.any { it == out }) continue
                computedByFactor[fid] = computed
                candidateCount[out]++
                candidateFactor[out] = if (candidateCount[out] == 1) fid else -1
            }
            val rawReals = IntArrayList()
            val rawIndex = IntArray(problem.numRealVars) { -1 }
            for (r in 0 until problem.numRealVars) {
                if (candidateFactor[r] >= 0) {
                    rawIndex[r] = rawReals.size
                    rawReals.add(r)
                }
            }
            return if (rawReals.size == 0) null else CandidateSet(rawReals, rawIndex, candidateFactor, computedByFactor)
        }

        private fun topologicalOrder(candidates: CandidateSet): IntArray? {
            val m = candidates.rawReals.size
            val inDegree = IntArray(m)
            val edges = Array(m) { IntArrayList() }
            for (i in 0 until m) {
                val out = candidates.rawReals[i]
                val comp = checkNotNull(candidates.computedByFactor[candidates.candidateFactor[out]])
                for (k in comp.operands.indices) {
                    val op = comp.operands[k]
                    if (hasEarlierDuplicate(comp.operands, k, op)) continue
                    val producer = candidates.rawIndex[op]
                    if (producer >= 0) {
                        edges[producer].add(i)
                        inDegree[i]++
                    }
                }
            }
            val queue = IntArray(m)
            var head = 0
            var tail = 0
            for (i in 0 until m) if (inDegree[i] == 0) queue[tail++] = i
            val topoRaw = IntArray(m)
            var topoCount = 0
            while (head < tail) {
                val u = queue[head++]
                topoRaw[topoCount++] = u
                val nexts = edges[u]
                for (k in 0 until nexts.size) {
                    val v = nexts[k]
                    if (--inDegree[v] == 0) queue[tail++] = v
                }
            }
            return if (topoCount == 0) null else topoRaw.copyOf(topoCount)
        }

        private fun assemble(
            problem: Problem,
            candidates: CandidateSet,
            topoRaw: IntArray,
        ): RealOperatorDefinitions {
            val topoCount = topoRaw.size
            val factorIds = IntArray(topoCount)
            val outputs = IntArray(topoCount)
            val computedArr = Array(topoCount) { pos ->
                val out = candidates.rawReals[topoRaw[pos]]
                val fid = candidates.candidateFactor[out]
                factorIds[pos] = fid
                outputs[pos] = out
                checkNotNull(candidates.computedByFactor[fid])
            }
            val nodeOfReal = IntArray(problem.numRealVars) { -1 }
            val definingMask = BooleanArray(problem.numFactors)
            val realConsumerLists = Array(problem.numRealVars) { IntArrayList() }
            val intConsumerLists = Array(problem.numIntVars) { IntArrayList() }
            val readsReal = BooleanArray(problem.numRealVars)
            val readsInt = BooleanArray(problem.numIntVars)
            for (pos in 0 until topoCount) {
                val out = outputs[pos]
                val fid = factorIds[pos]
                nodeOfReal[out] = pos
                definingMask[fid] = true
                val comp = computedArr[pos]
                for (k in comp.operands.indices) {
                    val op = comp.operands[k]
                    if (!hasEarlierDuplicate(comp.operands, k, op) && op in 0 until problem.numRealVars) {
                        readsReal[op] = true
                        realConsumerLists[op].add(pos)
                    }
                }
                for (iv in discreteInputsOf(problem.factors[fid])) {
                    if (iv in 0 until problem.numIntVars) {
                        readsInt[iv] = true
                        intConsumerLists[iv].add(pos)
                    }
                }
            }
            return RealOperatorDefinitions(
                factorIds = factorIds,
                outputs = outputs,
                computed = computedArr,
                realConsumers = Array(problem.numRealVars) {
                    if (realConsumerLists[it].size == 0) emptyIntArray() else realConsumerLists[it].toIntArray()
                },
                intConsumers = Array(problem.numIntVars) {
                    if (intConsumerLists[it].size == 0) emptyIntArray() else intConsumerLists[it].toIntArray()
                },
                nodeOfReal = nodeOfReal,
                definingFactorMask = definingMask,
                readsRealArr = readsReal,
                readsIntArr = readsInt,
            )
        }

        private fun hasEarlierDuplicate(values: IntArray, index: Int, value: Int): Boolean {
            for (prev in 0 until index) if (values[prev] == value) return true
            return false
        }

        private fun discreteInputsOf(factor: Factor): IntArray = when (factor) {
            is Product -> if (factor.kind == Product.Kind.MIXED) intArrayOf(factor.intOperand) else emptyIntArray()
            is Element -> if (factor.isReal) intArrayOf(factor.idx) else emptyIntArray()
            else -> emptyIntArray()
        }
    }
}

private fun moveSetsRealVar(move: Move, realVar: Int): Boolean = when (move) {
    is Move.RealSet -> move.varId == realVar
    is Move.Compound -> move.parts.any { moveSetsRealVar(it, realVar) }
    else -> false
}
