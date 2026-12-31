package com.eignex.klause.bound

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.ceilDivLong
import com.eignex.klause.util.work.CONSTRUCTION_BATCH_SIZE
import com.eignex.klause.util.work.constructionIntArray
import com.eignex.klause.util.work.constructionLongArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.graph.MinCostAssignment
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.subExact
import kotlin.math.ceil

// Dualizes the linear rows linking pairwise variable-disjoint all-different blocks and solves each block as an
// exact min-cost assignment, capturing the all-different structure the LP relaxes loosely. Other factors are
// dropped, which only loosens the bound. Multipliers are integers over the denominator Q = LAGRANGIAN_SCALE,
// so every evaluated `L(λ)` is exact Long arithmetic and only the step uses floating point; overflow makes the bound
// unavailable.
@InternalKlauseApi
class LagrangianBound(
    private val problem: Problem,
    private val objective: LinearObjective?,
    deferred: Boolean = false,
) : LagrangianDualBound {
    private lateinit var vars: IntArray
    private lateinit var varPos: IntArray

    private lateinit var blockStart: IntArray

    private lateinit var linkVars: Array<IntArray>
    private lateinit var linkCoeffs: Array<LongArray>
    private lateinit var linkRhs: LongArray
    private lateinit var linkSign: IntArray // +1: λ≥0 (LE), -1: λ≤0 (GE), 0: free (EQ)
    private var linkNnz: Long = 0L

    private lateinit var intCoef: LongArray
    private lateinit var boolWeight: LongArray
    private var objConstant: Long = 0L

    var applicable: Boolean = false
        private set

    init {
        if (!deferred) preparation().forEach { }
    }

    fun preparation(): Iterator<Unit> = sequence {
        var visits = 0
        val numInt = problem.numIntVars
        var hasRealObjective = false
        if (objective != null) {
            for (v in objective.realCoefficientValues.indices) {
                if (objective.realCoefficientValues[v] != 0.0) {
                    hasRealObjective = true
                    break
                }
                if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            }
        }
        var blocks: List<IntArray> = emptyList()
        // Integer dual arithmetic and ceil rounding are sound only when the objective has no real terms.
        if (objective != null && !hasRealObjective) for (next in chooseBlocks(problem)) {
            if (next != null) blocks = next
            yield(Unit)
        }
        if (blocks.isEmpty()) {
            vars = emptyIntArray()
            varPos = IntArray(numInt) { -1 }
            blockStart = intArrayOf(0)
            linkVars = emptyArray()
            linkCoeffs = emptyArray()
            linkRhs = emptyLongArray()
            linkSign = emptyIntArray()
            linkNnz = 0L
            intCoef = emptyLongArray()
            boolWeight = emptyLongArray()
            objConstant = 0L
            applicable = false
        } else {
            val flat = IntArrayList()
            val starts = IntArrayList()
            starts.add(0)
            for (b in blocks) {
                if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
                for (v in b) flat.add(v)
                starts.add(flat.size)
            }
            vars = flat.toIntArray()
            blockStart = starts.toIntArray()
            varPos = IntArray(numInt) { -1 }
            for (i in vars.indices) varPos[vars[i]] = i
            val lv = ArrayList<IntArray>()
            val lc = ArrayList<LongArray>()
            val lr = LongArrayList()
            val ls = IntArrayList()
            var nnz = 0L
            for (f in problem.factors) {
                if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
                if (f !is Linear || !f.isPlainIntegerRow) continue
                val row = f.integerConstants ?: continue
                val sign = when (f.op) {
                    LinearOp.LE -> 1
                    LinearOp.GE -> -1
                    LinearOp.EQ -> 0
                    LinearOp.NE -> continue
                }
                var contained = true
                for (v in f.vars) {
                    if (varPos[v] < 0) {
                        contained = false
                        break
                    }
                    if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
                }
                if (!contained) continue
                lv.add(f.vars.copyOf())
                lc.add(row.coeffs)
                lr.add(row.bound)
                ls.add(sign)
                nnz = saturatedAdd(nnz, f.vars.size.toLong())
            }
            linkVars = lv.toTypedArray()
            linkCoeffs = lc.toTypedArray()
            linkRhs = constructionLongArray(lr.size) { lr[it] }
            linkSign = constructionIntArray(ls.size) { ls[it] }
            linkNnz = nnz
            val obj = objective ?: error("blocks chosen only when objective is non-null")
            intCoef = constructionLongArray(numInt) { obj.intCoefficientValues.getOrElse(it) { 0L } }
            boolWeight = constructionLongArray(problem.numBoolVars) { obj.boolWeightValues.getOrElse(it) { 0L } }
            objConstant = obj.constant
            applicable = true
        }
    }.iterator()

    private fun chooseBlocks(problem: Problem): Sequence<List<IntArray>?> = sequence {
        var visits = 0
        val chosen = ArrayList<IntArray>()
        val used = IntHashSet()
        for (f in problem.factors) {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(null)
            if (f !is AllDifferent || f.isAffine || f.vars.size < 2) continue
            // Excepted values may repeat and optional positions need not hold, so treating either as hard is unsound.
            if (f.exceptSet.isNotEmpty() || f.presents.isNotEmpty()) continue
            if (f.vars.any { it in used }) continue
            chosen.add(f.vars.copyOf())
            for (v in f.vars) used.add(v)
        }
        yield(chosen)
    }

    override val multiplierCount: Int get() = linkVars.size

    private val numBlocks: Int get() = blockStart.size - 1

    private class Eval(val feasible: Boolean, val stopped: Boolean, val cost: Long, val values: LongArray)

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "LongMethod", "ReturnCount", "LongParameterList")
    override fun evaluateBound(
        session: PropagationSession,
        incumbent: Double,
        startMultipliers: LongArray,
        iterations: Int,
        cancellation: ExecutionControl,
        workBudget: Long,
    ): LagrangianOutcome {
        if (!applicable) return LagrangianOutcome(null, completed = true, workSpent = 0L)

        val meter = BoundWorkMeter(cancellation, workBudget)
        val blockValueIndex = Array(numBlocks) { MutableLongIntMap() }
        val blockValueList = Array(numBlocks) { LongArrayList() }
        val varSpans = arrayOfNulls<IntSpan>(vars.size)
        var maxEdgePairs = 0
        for (j in 0 until numBlocks) {
            var options = 0L
            val index = blockValueIndex[j]
            val list = blockValueList[j]
            for (pos in blockStart[j] until blockStart[j + 1]) {
                val dom = session.intDomain(vars[pos])
                val span = dom.spanOrNull(meter.remaining)
                    ?: return LagrangianOutcome(null, completed = false, workSpent = meter.spent)
                if (!meter.charge(span.size.toLong().coerceAtLeast(1L))) {
                    return LagrangianOutcome(null, completed = false, workSpent = meter.spent)
                }
                varSpans[pos] = span
                options = saturatedAdd(options, span.size.toLong())
                var count = 0
                span.forEachValue { value ->
                    if ((++count and 0xFFF) == 0 && meter.pollCancelled()) {
                        return LagrangianOutcome(null, completed = false, workSpent = meter.spent)
                    }
                    if (!index.containsKey(value)) {
                        index.put(value, list.size)
                        list.add(value)
                    }
                }
            }
            val size = blockStart[j + 1] - blockStart[j]
            if (list.size < size) {
                return LagrangianOutcome(
                    LagrangianResult(
                        prune = true,
                        boundNumerator = 0L,
                        denominator = LAGRANGIAN_SCALE,
                        multipliers = startMultipliers,
                        infeasible = true,
                    ),
                    completed = true,
                    workSpent = meter.spent,
                )
            }
            val edgePairs = saturatedAdd(saturatedAdd(size.toLong(), list.size.toLong()), options)
            if (edgePairs > (Int.MAX_VALUE / 2).toLong() || !meter.canAfford(edgePairs)) {
                return LagrangianOutcome(null, completed = false, workSpent = meter.spent)
            }
            maxEdgePairs = maxOf(maxEdgePairs, edgePairs.toInt())
        }

        val p = LongArray(multiplierCount) { startMultipliers.getOrElse(it) { 0L } }
        var bestNum = Long.MIN_VALUE
        val prevDir = DoubleArray(multiplierCount)
        val adjustedWeights = LongArray(vars.size)
        var completed = true

        try {
            val rest = trivialRest(session)
            val steps = if (incumbent.isFinite()) iterations else 1
            val edges = MinCostAssignment.Edges(maxEdgePairs)
            for (step in 0 until steps) {
                val eval = evaluate(blockValueIndex, blockValueList, varSpans, adjustedWeights, edges, p, meter)
                if (eval.stopped) {
                    completed = false
                    break
                }
                if (!eval.feasible) {
                    return LagrangianOutcome(
                        LagrangianResult(true, 0L, LAGRANGIAN_SCALE, p, infeasible = true),
                        completed = true,
                        workSpent = meter.spent,
                    )
                }
                // L = (Σ_blocks M_block − Σ_r p_r·b_r + Q·rest) / Q.
                var num = eval.cost
                for (r in 0 until multiplierCount) num = subExact(num, mulExact(p[r], linkRhs[r]))
                num = addExact(num, mulExact(LAGRANGIAN_SCALE, rest))
                if (num > bestNum) bestNum = num
                if (ceilDivLong(num, LAGRANGIAN_SCALE) >= incumbentCeil(incumbent)) {
                    return LagrangianOutcome(
                        LagrangianResult(true, num, LAGRANGIAN_SCALE, p),
                        completed = true,
                        workSpent = meter.spent,
                    )
                }
                if (!incumbent.isFinite() || multiplierCount == 0) break
                if (!meter.charge(saturatedAdd(multiplierCount.toLong(), linkNnz))) {
                    completed = false
                    break
                }
                if (!subgradientStep(eval.values, p, num, incumbent, prevDir)) break
            }
        } catch (_: CheckedLongOverflowException) {
            if (bestNum == Long.MIN_VALUE) return LagrangianOutcome(null, completed = true, workSpent = meter.spent)
        }
        val result = if (bestNum == Long.MIN_VALUE) null else LagrangianResult(false, bestNum, LAGRANGIAN_SCALE, p)
        return LagrangianOutcome(result, completed = completed, workSpent = meter.spent)
    }

    // Adjusted coefficients `Wᵢ = Q·cᵢ + Σ_r p_r·a_ri`; infeasible as soon as any block is.
    @Suppress("LongParameterList")
    private fun evaluate(
        blockValueIndex: Array<MutableLongIntMap>,
        blockValueList: Array<LongArrayList>,
        varSpans: Array<IntSpan?>,
        adjustedWeights: LongArray,
        edges: MinCostAssignment.Edges,
        p: LongArray,
        meter: BoundWorkMeter,
    ): Eval {
        val values = LongArray(vars.size)
        if (!meter.charge(saturatedAdd(vars.size.toLong(), linkNnz))) {
            return Eval(feasible = false, stopped = true, cost = 0L, values = values)
        }
        for (i in vars.indices) adjustedWeights[i] = mulExact(LAGRANGIAN_SCALE, intCoef[vars[i]])
        for (r in 0 until multiplierCount) {
            val pr = p[r]
            if (pr == 0L) continue
            val vs = linkVars[r]
            val cs = linkCoeffs[r]
            for (k in vs.indices) {
                val pos = varPos[vs[k]]
                adjustedWeights[pos] = addExact(adjustedWeights[pos], mulExact(pr, cs[k]))
            }
        }
        var totalCost = 0L
        for (j in 0 until numBlocks) {
            val lo = blockStart[j]
            val size = blockStart[j + 1] - lo
            val assign = MinCostAssignment(size, blockValueList[j].size, edges)
            if (!addBlockOptions(assign, lo, size, blockValueIndex[j], varSpans, adjustedWeights, meter)) {
                return Eval(feasible = false, stopped = true, cost = 0L, values = values)
            }
            val res = assign.solve { work -> meter.charge(work) }
            if (res.stopped) return Eval(feasible = false, stopped = true, cost = 0L, values = values)
            if (!res.feasible) return Eval(feasible = false, stopped = false, cost = 0L, values = values)
            totalCost = addExact(totalCost, res.cost)
            for (idx in 0 until size) values[lo + idx] = blockValueList[j][res.assignedValue[idx]]
        }
        return Eval(feasible = true, stopped = false, cost = totalCost, values = values)
    }

    @Suppress("LongParameterList")
    private fun addBlockOptions(
        assign: MinCostAssignment,
        lo: Int,
        size: Int,
        valueIndex: MutableLongIntMap,
        varSpans: Array<IntSpan?>,
        adjustedWeights: LongArray,
        meter: BoundWorkMeter,
    ): Boolean {
        for (idx in 0 until size) {
            val pos = lo + idx
            val w = adjustedWeights[pos]
            val span = checkNotNull(varSpans[pos])
            if (!meter.charge(span.size.toLong().coerceAtLeast(1L))) return false
            var count = 0
            span.forEachValue { value ->
                if ((++count and 0xFFF) == 0 && meter.pollCancelled()) return false
                assign.addOption(idx, valueIndex.getOrDefault(value, -1), mulExact(w, value))
            }
        }
        return true
    }

    private fun subgradientStep(
        values: LongArray,
        p: LongArray,
        num: Long,
        incumbent: Double,
        prevDir: DoubleArray,
    ): Boolean {
        val g = LongArray(multiplierCount)
        for (r in 0 until multiplierCount) {
            var gr = subExact(0L, linkRhs[r])
            val vs = linkVars[r]
            val cs = linkCoeffs[r]
            for (k in vs.indices) {
                gr = addExact(gr, mulExact(cs[k], values[varPos[vs[k]]]))
            }
            g[r] = gr
        }
        return p.deflectedSubgradientStep(g, num, incumbent, prevDir, LAGRANGIAN_SCALE, linkSign)
    }

    private fun trivialRest(session: PropagationSession): Long {
        var total = objConstant
        for (b in boolWeight.indices) {
            val w = boolWeight[b]
            if (w == 0L) continue
            val pinned = session.boolValue(b)
            total = addExact(
                total,
                when {
                    pinned == true -> w

                    pinned == false -> 0L

                    w < 0L -> w

                    else -> 0L
                },
            )
        }
        for (i in intCoef.indices) {
            if (varPos[i] >= 0) continue
            val c = intCoef[i]
            if (c == 0L) continue
            val dom = session.intDomain(i)
            total = addExact(total, mulExact(c, if (c >= 0L) dom.min else dom.max))
        }
        return total
    }

    private fun incumbentCeil(incumbent: Double): Long =
        if (incumbent.isFinite()) ceil(incumbent).toLong() else Long.MAX_VALUE
}
