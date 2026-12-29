package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.arithmetic.proposeRealFunctionInverseTargets
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Move
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.CompensatedDoubleSum
import kotlin.math.abs
import kotlin.math.pow
import kotlin.math.roundToLong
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
    private val boolConsumers: Array<IntArray>,
    private val nodeOfReal: IntArray,
    private val definingFactorMask: BooleanArray,
    private val readsRealArr: BooleanArray,
    private val readsIntArr: BooleanArray,
    private val readsBoolArr: BooleanArray,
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

    fun readsBool(boolVar: Int): Boolean = boolVar in readsBoolArr.indices && readsBoolArr[boolVar]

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
        probe: LocalSearchProbe,
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
        action: (realVar: Int) -> Unit,
    ) {
        seedCone(probe, move, net, affected)
        while (heapSize > 0) {
            probe.checkWork()
            val idx = heapPop()
            val r = outputs[idx]
            action(r)
            enqueueConsumers(probe, realConsumers[r])
        }
    }

    fun propagate(
        state: LocalSearchState,
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
        onUpdatedReal: ((Int) -> Unit)? = null,
    ) {
        val probe = state.probe
        seedCone(probe, move, net, affected)
        val reader = RealReader { state.assignment.realValue(it) }
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        while (heapSize > 0) {
            probe.checkWork()
            val idx = heapPop()
            val r = outputs[idx]
            if (!probe.moveSetsReal(move, r)) {
                val comp = computed[idx]
                val raw = if (comp is LinearRealDefinition) {
                    comp.solveLive(state, factorIds[idx], reader)
                } else {
                    comp.value(state, reader)
                }
                if (raw.isFinite()) {
                    val target = raw.coerceIn(lower[r], upper[r])
                    if (target.toRawBits() != state.assignment.realValue(r).toRawBits()) {
                        state.applyRealSet(r, target)
                        onUpdatedReal?.invoke(r)
                    }
                }
            }
            enqueueConsumers(probe, realConsumers[r])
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
            is Linear -> {
                if (proposeDiscreteLinearInverse(state, factorIds[idx], targetValue, sink)) emitted = true
            }
            else -> Unit
        }
        return emitted
    }

    private fun proposeDiscreteLinearInverse(
        state: LocalSearchState,
        factorId: Int,
        targetValue: Double,
        sink: MoveSink,
    ): Boolean {
        val inv = state.factors[factorId] as? FloatLinearInvariant ?: return false
        val cReal = inv.realWeights[0]
        if (inv.intColumns.size == 1 && inv.boolLiterals.isEmpty()) {
            val v = inv.intColumns[0]
            val cInt = inv.intWeights[0]
            if (cInt == 0.0 || !cInt.isFinite()) return false
            val raw = (inv.rowBound - cReal * targetValue) / cInt
            if (!raw.isFinite() || abs(raw) >= Long.MAX_VALUE.toDouble()) return false
            val clamped = state.rootDomains[v].clamp(raw.roundToLong())
            if (clamped == state.assignment.intValue(v)) return false
            sink.addChannelingIntSet(state, v, clamped)
            return true
        }
        if (inv.boolLiterals.size == 1 && inv.intColumns.isEmpty()) {
            val lit = inv.boolLiterals[0]
            val b = Lit.variable(lit)
            val curTruth = state.assignment.boolValue(b)
            val flippedVal = (inv.rowBound - if (Lit.evaluate(lit, !curTruth)) inv.boolWeights[0] else 0.0) / cReal
            val curVal = (inv.rowBound - if (Lit.evaluate(lit, curTruth)) inv.boolWeights[0] else 0.0) / cReal
            if (flippedVal.isFinite() && abs(flippedVal - targetValue) < abs(curVal - targetValue)) {
                sink.addChannelingBoolFlip(state, b)
                return true
            }
        }
        return false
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

    private fun seedCone(
        probe: LocalSearchProbe,
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
    ) {
        nextStamp()
        heapSize = 0
        fun seedMove(part: Move) {
            probe.checkWork()
            when (part) {
                is Move.RealSet -> if (readsRealArr[part.varId]) enqueueConsumers(probe, realConsumers[part.varId])
                is Move.IntSet -> if (readsIntArr[part.varId]) enqueueConsumers(probe, intConsumers[part.varId])
                is Move.BoolFlip -> if (readsBoolArr[part.varId]) enqueueConsumers(probe, boolConsumers[part.varId])
                is Move.Compound -> for (sub in part.parts) seedMove(sub)
            }
        }
        seedMove(move)
        if (net != null && affected != null) {
            for (pos in 0 until affected.size) {
                probe.checkWork()
                val node = net.node(affected[pos])
                if (node.outIsBool) {
                    if (readsBoolArr[node.out]) enqueueConsumers(probe, boolConsumers[node.out])
                } else if (readsIntArr[node.out]) {
                    enqueueConsumers(probe, intConsumers[node.out])
                }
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

    private fun enqueueConsumers(probe: LocalSearchProbe, consumers: IntArray) {
        for (idx in consumers) {
            probe.checkWork()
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
            factors: Array<out Invariant>? = null,
        ): RealOperatorDefinitions? {
            if (problem.numRealVars == 0) return null
            val candidates = collectCandidates(problem, linearDefs, factors) ?: return null
            val seen = IntArray(problem.numRealVars)
            val topoRaw = topologicalOrder(candidates, seen) ?: return null
            return assemble(problem, candidates, topoRaw, seen)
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
            factors: Array<out Invariant>?,
        ): CandidateSet? {
            var hasOperator = false
            for (fid in 0 until problem.numFactors) {
                val factor = problem.factors[fid]
                if (factor is Product && factor.finiteChoices != null) continue
                if (ComputedReal.of(factor) != null) {
                    hasOperator = true
                    break
                }
            }
            if (!hasOperator) return null
            val realOccurrences = IntArray(problem.numRealVars)
            for (fid in 0 until problem.numFactors) {
                for (r in problem.factors[fid].variables.reals) {
                    if (r in realOccurrences.indices) realOccurrences[r]++
                }
            }
            val candidateFactor = IntArray(problem.numRealVars) { -1 }
            val candidateCount = IntArray(problem.numRealVars)
            val computedByFactor = arrayOfNulls<ComputedReal>(problem.numFactors)
            for (fid in 0 until problem.numFactors) {
                val factor = problem.factors[fid]
                if (factor is Product && factor.finiteChoices != null) continue
                val computed = ComputedReal.of(factor)
                    ?: linearRealDefinition(factor, factors?.get(fid), problem, linearDefs, realOccurrences)
                    ?: continue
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

        // Captures unconditional linear equalities that define a real column: either a discrete-to-real bridge
        // (the row's sole real column, e.g. `r_i = x_i`) or a single-occurrence auxiliary (such as a bounded
        // epigraph objective row `obj = c^T x + q^T w`).
        private fun linearRealDefinition(
            factor: Factor,
            invariant: Invariant?,
            problem: Problem,
            linearDefs: RealLinearDefinitions?,
            realOccurrences: IntArray,
        ): ComputedReal? {
            if (factor !is Linear) return null
            val inv = invariant as? FloatLinearInvariant ?: return null
            val cols = inv.realColumns
            val weights = inv.realWeights
            if (cols.isEmpty()) return null
            if (cols.size == 1) {
                if (factor.boolVars.isEmpty() && factor.intVars.isEmpty()) return null
                val out = cols[0]
                val w = weights[0]
                if (w == 0.0 || !w.isFinite() || !inv.canDefineReal(out)) return null
                return LinearRealDefinition(out, emptyIntArray(), inv, w, emptyDoubleArray())
            }
            var outIdx = -1
            for (i in cols.indices) {
                val r = cols[i]
                if (r !in 0 until problem.numRealVars) continue
                if (realOccurrences[r] != 1) continue
                if (linearDefs != null && linearDefs.definingFactor(r) >= 0) continue
                if (problem.realLower[r] == problem.realUpper[r]) continue
                val w = weights[i]
                if (w == 0.0 || !w.isFinite() || !inv.canDefineReal(r)) continue
                outIdx = i
                break
            }
            if (outIdx < 0) return null
            val ops = IntArray(cols.size - 1)
            val opWeights = DoubleArray(cols.size - 1)
            var pos = 0
            for (i in cols.indices) {
                if (i == outIdx) continue
                ops[pos] = cols[i]
                opWeights[pos] = weights[i]
                pos++
            }
            return LinearRealDefinition(cols[outIdx], ops, inv, weights[outIdx], opWeights)
        }

        private fun topologicalOrder(candidates: CandidateSet, seen: IntArray): IntArray? {
            val m = candidates.rawReals.size
            val inDegree = IntArray(m)
            val edges = Array(m) { IntArrayList() }
            var mark = 0
            for (i in 0 until m) {
                val out = candidates.rawReals[i]
                val comp = checkNotNull(candidates.computedByFactor[candidates.candidateFactor[out]])
                mark++
                for (op in comp.operands) {
                    if (op !in seen.indices || seen[op] == mark) continue
                    seen[op] = mark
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
            seen: IntArray,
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
            val boolConsumerLists = Array(problem.numBoolVars) { IntArrayList() }
            val readsReal = BooleanArray(problem.numRealVars)
            val readsInt = BooleanArray(problem.numIntVars)
            val readsBool = BooleanArray(problem.numBoolVars)
            seen.fill(0)
            var mark = 0
            for (pos in 0 until topoCount) {
                val out = outputs[pos]
                val fid = factorIds[pos]
                nodeOfReal[out] = pos
                definingMask[fid] = true
                val comp = computedArr[pos]
                mark++
                for (op in comp.operands) {
                    if (op in seen.indices && seen[op] != mark) {
                        seen[op] = mark
                        readsReal[op] = true
                        realConsumerLists[op].add(pos)
                    }
                }
                val factor = problem.factors[fid]
                for (iv in discreteIntInputsOf(factor)) {
                    if (iv in 0 until problem.numIntVars) {
                        readsInt[iv] = true
                        intConsumerLists[iv].add(pos)
                    }
                }
                for (bv in discreteBoolInputsOf(factor)) {
                    if (bv in 0 until problem.numBoolVars) {
                        readsBool[bv] = true
                        boolConsumerLists[bv].add(pos)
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
                boolConsumers = Array(problem.numBoolVars) {
                    if (boolConsumerLists[it].size == 0) emptyIntArray() else boolConsumerLists[it].toIntArray()
                },
                nodeOfReal = nodeOfReal,
                definingFactorMask = definingMask,
                readsRealArr = readsReal,
                readsIntArr = readsInt,
                readsBoolArr = readsBool,
            )
        }

        private fun discreteIntInputsOf(factor: Factor): IntArray = when (factor) {
            is Product -> if (factor.kind == Product.Kind.MIXED) intArrayOf(factor.intOperand) else emptyIntArray()
            is Element -> if (factor.isReal) intArrayOf(factor.idx) else emptyIntArray()
            is Linear -> factor.intVars
            else -> emptyIntArray()
        }

        private fun discreteBoolInputsOf(factor: Factor): IntArray = when (factor) {
            is Linear -> factor.boolVars
            else -> emptyIntArray()
        }
    }
}

private class LinearRealDefinition(
    result: Int,
    operands: IntArray,
    private val row: FloatLinearInvariant,
    private val outWeight: Double,
    private val operandWeights: DoubleArray,
) : ComputedReal(result, operands) {
    private val scratch = CompensatedDoubleSum()

    fun solveLive(state: LocalSearchState, factorId: Int, reals: RealReader): Double =
        if (state.refPayload[factorId] != null) row.solveForReal(state, factorId, result) else value(state, reals)

    override fun value(state: LocalSearchState, reals: RealReader): Double {
        scratch.clear()
        val boolLits = row.boolLiterals
        val boolWeights = row.boolWeights
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            if (Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))) {
                if (!scratch.add(boolWeights[k])) return Double.NaN
            }
        }
        val intCols = row.intColumns
        val intWeights = row.intWeights
        for (i in intCols.indices) {
            if (!scratch.add(intWeights[i] * state.assignment.intValue(intCols[i]).toDouble())) return Double.NaN
        }
        for (k in operands.indices) {
            if (!scratch.add(operandWeights[k] * reals.at(operands[k]))) return Double.NaN
        }
        val residual = scratch.negatedResidual(row.rowBound)
        return if (residual.isFinite()) residual / outWeight else Double.NaN
    }

    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double = -operandWeights[k] / outWeight
}
