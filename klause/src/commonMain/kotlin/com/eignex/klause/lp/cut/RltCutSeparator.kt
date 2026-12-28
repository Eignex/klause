package com.eignex.klause.lp.cut

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.lp.statesLowerBound
import com.eignex.klause.lp.statesUpperBound
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.sqrt

// Affine representation of `x_a * x_b = sign * x[wCol] + ca * x_a + cb * x_b + c0` with `a <= b`.
internal class RltProductRep(
    val colA: Int,
    val colB: Int,
    val wCol: Int,
    val sign: Long = 1L,
    val ca: Long = 0L,
    val cb: Long = 0L,
    val c0: Long = 0L,
)

// One-sided linear inequality `sum_t coeffs[t] * x[cols[t]] <= rhs` eligible for RLT multiplication.
// Optional `coeffBoxes` and `rhsBox` carry outward binary64 enclosures of non-dyadic rational source values.
internal class RltLinearRow(
    val cols: IntArray,
    val coeffs: DoubleArray,
    val rhs: Double,
    val coeffBoxes: Array<RealBox>? = null,
    val rhsBox: RealBox? = null,
    val exactCoeffs: List<BigFraction>? = null,
    val exactRhs: BigFraction? = null,
    val intCoeffs: LongArray? = null,
    val intRhs: Long = 0L,
    val readsSlack: Boolean = false,
    val rowSource: Any? = null,
)

// One violated RLT inequality `sum_i coefficients[i] * x[columns[i]] <= rhs`.
internal class RltCut(
    val columns: IntArray,
    val coefficients: DoubleArray,
    val rhs: Double,
    val efficacy: Double,
    val signature: String,
    val exactCoefficients: List<BigFraction>? = null,
    val exactRhs: BigFraction? = null,
    val intCut: Cut? = null,
    val readsSlack: Boolean = false,
    val rowSource: Any? = null,
    val slackMultiplier: Double = 1.0,
)

// Reformulation-Linearization Technique (Sherali & Adams, 1990) linear-row-product separator over a set of
// linear inequalities and existing bilinear product columns.
internal class RltSystem(
    val numColumns: Int,
    val rows: List<RltLinearRow>,
    products: List<RltProductRep>,
) {
    val isEmpty: Boolean get() = rows.isEmpty() || productCount == 0

    private val productMap = MutableLongObjectMap<RltProductRep>(products.size.coerceAtLeast(8))
    private val productNeighbors: Array<IntArray>
    private val productCount: Int

    init {
        val adj = Array(numColumns) { IntArrayList() }
        val seenNbrs = Array(numColumns) { IntHashSet() }
        var count = 0
        for (p in products) {
            val a = minOf(p.colA, p.colB)
            val b = maxOf(p.colA, p.colB)
            if (a !in 0 until numColumns || b !in 0 until numColumns || p.wCol !in 0 until numColumns) continue
            val key = rltPairKey(a, b)
            if (!productMap.containsKey(key)) {
                val rep = if (p.colA <= p.colB) p else RltProductRep(a, b, p.wCol, p.sign, p.cb, p.ca, p.c0)
                productMap.put(key, rep)
                count++
                if (seenNbrs[a].add(b)) adj[a].add(b)
                if (a != b && seenNbrs[b].add(a)) adj[b].add(a)
            }
        }
        productCount = count
        productNeighbors = Array(numColumns) { adj[it].toIntArray() }
    }

    fun lookupProduct(k: Int, j: Int): RltProductRep? =
        productMap[rltPairKey(minOf(k, j), maxOf(k, j))]

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "LongParameterList")
    fun separate(
        lane: RltLane,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        onWork: (Long) -> Unit = {},
        seenKeys: MutableSet<String>? = null,
    ): List<RltCut> {
        if (isEmpty || maxCuts <= 0 || workLimit <= 0L || stop()) return emptyList()
        val isBinary = lane.isBinary
        val maxCandidates = maxOf(maxCuts * 2, lane.tuning.modelCutMaxCandidates)

        var spent = 0L
        var pending = 0L
        fun flush() {
            if (pending == 0L) return
            onWork(pending)
            stop.charge(pending)
            pending = 0L
        }
        fun charge(units: Long): Boolean {
            spent += units
            pending += units
            if (pending >= SEPARATOR_POLL_BATCH) {
                flush()
                if (stop()) return false
            }
            return spent < workLimit
        }

        // Tight rows yield the strongest cuts, so rows go by increasing slack at the point.
        val eligibleRows = ArrayList<RltLinearRow>()
        val eligibleSlacks = ArrayList<Double>()
        for (row in rows) {
            if (!charge(1L)) break
            val activity = eligibleActivity(row, lane) ?: continue
            eligibleRows.add(row)
            eligibleSlacks.add(maxOf(0.0, row.rhs - activity))
        }
        if (eligibleRows.isEmpty() || stop() || spent >= workLimit) {
            flush()
            return emptyList()
        }
        val rowOrder = argsortBy(eligibleRows.size) { a, b -> eligibleSlacks[a].compareTo(eligibleSlacks[b]) }

        val candidates = ArrayList<RltCut>()
        val localSeen = HashSet<String>()
        fun consider(cut: RltCut?) {
            if (cut == null || (seenKeys != null && cut.signature in seenKeys)) return
            if (localSeen.add(cut.signature)) candidates.add(cut)
        }

        val multHits = MutableIntLongMap()
        val multList = IntArrayList()
        outer@ for (rowIndex in rowOrder) {
            if (candidates.size >= maxCandidates) break
            val row = eligibleRows[rowIndex]
            if (!charge(1L + row.cols.size)) break
            multHits.clear()
            multList.clear()
            for (j in row.cols) {
                for (k in productNeighbors[j]) {
                    if (!multHits.containsKey(k)) multList.add(k)
                    multHits.addTo(k, 1L)
                }
            }
            if (multList.isEmpty()) continue
            val multOrder = argsortBy(multList.size) { a, b ->
                val ka = multList[a]
                val kb = multList[b]
                val byBin = isBinary[kb].compareTo(isBinary[ka])
                if (byBin != 0) byBin else multHits.getOrDefault(kb, 0L).compareTo(multHits.getOrDefault(ka, 0L))
            }
            for (multIndex in multOrder) {
                if (candidates.size >= maxCandidates || !charge(row.cols.size.toLong())) break@outer
                val k = multList[multIndex]
                consider(lane.multiply(this, row, k, fromUpper = false))
                consider(lane.multiply(this, row, k, fromUpper = true))
            }
        }
        flush()
        candidates.sortByDescending { it.efficacy }
        val maxCosine = lane.tuning.modelCutMaxCosine
        val selected = selectNonparallelCuts(candidates, maxCuts, maxCosine, cosine = ::rltCutCosine)
        seenKeys?.addAll(selected.map { it.signature })
        return selected
    }

    // Null when the lane cannot multiply the row, it reads no product column, or its activity is not finite.
    private fun eligibleActivity(row: RltLinearRow, lane: RltLane): Double? {
        if (row.cols.size < 2 || !lane.accepts(row)) return null
        val primal = lane.primal
        var activity = 0.0
        var hasProductCol = false
        for (t in row.cols.indices) {
            val c = row.cols[t]
            if (c !in primal.indices || !primal[c].isFinite()) return null
            activity += row.coeffs[t] * primal[c]
            if (productNeighbors[c].isNotEmpty()) hasProductCol = true
        }
        return if (hasProductCol && activity.isFinite()) activity else null
    }
}

internal class RltCutSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.RLT

    private var cachedRelaxation: LpRelaxation? = null
    private var cachedState: FiniteRltState? = null

    private class FiniteRltState(
        val system: RltSystem,
        val hasLower: BooleanArray,
        val lowerBounds: LongArray,
        val hasUpper: BooleanArray,
        val upperBounds: LongArray,
        val isBinary: BooleanArray,
    )

    override fun separate(ctx: CutContext): List<Cut> {
        val state = if (cachedRelaxation === ctx.relaxation) {
            cachedState
        } else {
            val built = buildFiniteRltState(ctx.problem, ctx.relaxation)
            cachedRelaxation = ctx.relaxation
            cachedState = built
            built
        } ?: return emptyList()
        if (state.system.isEmpty) return emptyList()
        return state.system.separate(
            LongRltLane(
                primal = ctx.primal,
                hasLower = state.hasLower,
                lowerBounds = state.lowerBounds,
                hasUpper = state.hasUpper,
                upperBounds = state.upperBounds,
                isBinary = state.isBinary,
                feasibilityTolerance = ctx.feasibilityTolerance,
                tuning = ctx.tuning,
            ),
            maxCuts = ctx.tuning.modelCutMaxCuts,
            workLimit = ctx.workLimit,
            stop = ctx.cancellation,
            onWork = ctx.onWork,
        ).mapNotNull { it.intCut }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun buildFiniteRltState(
        problem: Problem,
        relaxation: LpRelaxation,
    ): FiniteRltState? {
        val extracted = extractFiniteQuadraticProducts(problem, relaxation)
        if (extracted.productMap.isEmpty()) return null
        val n = relaxation.model.n
        val canonical = extracted.canonicalCol
        val hasLo = BooleanArray(n)
        val lo = LongArray(n)
        val hasHi = BooleanArray(n)
        val hi = LongArray(n)
        fun tightenLo(col: Int, value: Long) {
            val c = canonical[col]
            if (!hasLo[c] || value > lo[c]) {
                hasLo[c] = true
                lo[c] = value
            }
        }
        fun tightenHi(col: Int, value: Long) {
            val c = canonical[col]
            if (!hasHi[c] || value < hi[c]) {
                hasHi[c] = true
                hi[c] = value
            }
        }
        for (b in 0 until problem.numBoolVars) {
            val col = relaxation.boolColOf.getOrElse(b) { -1 }
            if (col >= 0) {
                tightenLo(col, 0L)
                tightenHi(col, 1L)
            }
        }
        for (v in 0 until problem.numIntVars) {
            val col = relaxation.intColOf.getOrElse(v) { -1 }
            if (col < 0) continue
            val dom = problem.rootDomainOf(v)
            if (problem.statesLowerBound(v)) tightenLo(col, dom.min)
            if (problem.statesUpperBound(v)) tightenHi(col, dom.max)
        }

        val rows = ArrayList<RltLinearRow>()
        val merged = MutableIntLongMap()

        fun emitRow(rhs: Long, flip: Boolean) {
            if (merged.size < 2) return
            val cols = IntArray(merged.size)
            var out = 0
            merged.forEach { c, _ -> cols[out++] = c }
            cols.sort()
            val longs = LongArray(cols.size)
            val dbls = DoubleArray(cols.size)
            val effectiveRhs = try {
                if (flip) mulExact(-1L, rhs) else rhs
            } catch (_: CheckedLongOverflowException) {
                return
            }
            for (i in cols.indices) {
                val raw = merged.getOrDefault(cols[i], 0L)
                val v = try {
                    if (flip) mulExact(-1L, raw) else raw
                } catch (_: CheckedLongOverflowException) {
                    return
                }
                longs[i] = v
                dbls[i] = v.toDouble()
            }
            rows.add(
                RltLinearRow(
                    cols = cols,
                    coeffs = dbls,
                    rhs = effectiveRhs.toDouble(),
                    intCoeffs = longs,
                    intRhs = effectiveRhs,
                ),
            )
        }

        for (factor in problem.factors) {
            if (factor is Linear && factor.isUnconditional && factor.isSingleComparison &&
                factor.realVars.isEmpty() && !factor.hasRealStorage && factor.size >= 2
            ) {
                val constants = factor.integerConstants ?: continue
                merged.clear()
                var rhs = constants.bound
                var idx = 0
                var ok = true
                try {
                    for (lit in factor.boolLits) {
                        val rawCol = relaxation.boolColOf.getOrElse(Lit.variable(lit)) { -1 }
                        if (rawCol < 0) {
                            ok = false
                            break
                        }
                        val col = canonical[rawCol]
                        val w = constants.coeff(idx++)
                        val signedW = if (Lit.isPositive(lit)) w else {
                            rhs = subExact(rhs, w)
                            mulExact(-1L, w)
                        }
                        val next = addExact(merged.getOrDefault(col, 0L), signedW)
                        if (next == 0L) merged.remove(col) else merged.put(col, next)
                    }
                    if (!ok) continue
                    for (v in factor.vars) {
                        val rawCol = relaxation.intColOf.getOrElse(v) { -1 }
                        if (rawCol < 0) {
                            ok = false
                            break
                        }
                        val col = canonical[rawCol]
                        val w = constants.coeff(idx++)
                        val next = addExact(merged.getOrDefault(col, 0L), w)
                        if (next == 0L) merged.remove(col) else merged.put(col, next)
                    }
                } catch (_: CheckedLongOverflowException) {
                    ok = false
                }
                if (!ok) continue
                if (factor.op == LinearOp.LE || factor.op == LinearOp.EQ) emitRow(rhs, flip = false)
                if (factor.op == LinearOp.GE || factor.op == LinearOp.EQ) emitRow(rhs, flip = true)
            } else if (factor is PseudoBoolean && permitsLongPseudoBoolean(factor.constants) &&
                factor.literals.size >= 2
            ) {
                merged.clear()
                var rhs = factor.bound
                var ok = true
                try {
                    for (i in factor.literals.indices) {
                        val lit = factor.literals[i]
                        val rawCol = relaxation.boolColOf.getOrElse(Lit.variable(lit)) { -1 }
                        if (rawCol < 0) {
                            ok = false
                            break
                        }
                        val col = canonical[rawCol]
                        val w = factor.weights[i]
                        val signedW = if (Lit.isPositive(lit)) w else {
                            rhs = subExact(rhs, w)
                            mulExact(-1L, w)
                        }
                        val next = addExact(merged.getOrDefault(col, 0L), signedW)
                        if (next == 0L) merged.remove(col) else merged.put(col, next)
                    }
                } catch (_: CheckedLongOverflowException) {
                    ok = false
                }
                if (!ok) continue
                if (factor.op == PbOp.LE || factor.op == PbOp.EQ) emitRow(rhs, flip = false)
                if (factor.op == PbOp.GE || factor.op == PbOp.EQ) emitRow(rhs, flip = true)
            }
        }
        if (rows.isEmpty()) return null
        val products = extracted.productMap.values.map { e ->
            RltProductRep(e.colA, e.colB, e.wCol, e.sign, e.ca, e.cb, e.c0)
        }
        return FiniteRltState(
            system = RltSystem(n, rows, products),
            hasLower = hasLo,
            lowerBounds = lo,
            hasUpper = hasHi,
            upperBounds = hi,
            isBinary = extracted.isBinaryCol,
        )
    }
}

private fun rltPairKey(a: Int, b: Int): Long = (a.toLong() shl 32) or (b.toLong() and 0xFFFF_FFFFL)

private fun rltCutCosine(a: RltCut, b: RltCut): Double {
    var i = 0
    var j = 0
    var dot = 0.0
    var normA = 0.0
    var normB = 0.0
    val ac = a.columns
    val av = a.coefficients
    val bc = b.columns
    val bv = b.coefficients
    for (k in av.indices) normA += av[k] * av[k]
    for (k in bv.indices) normB += bv[k] * bv[k]
    val denom = sqrt(normA * normB)
    if (denom <= 0.0) return 0.0
    while (i < ac.size && j < bc.size) {
        when {
            ac[i] < bc[j] -> i++
            bc[j] < ac[i] -> j++
            else -> {
                dot += av[i] * bv[j]
                i++
                j++
            }
        }
    }
    return dot / denom
}
