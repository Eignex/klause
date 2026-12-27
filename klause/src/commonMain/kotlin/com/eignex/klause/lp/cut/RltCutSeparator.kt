package com.eignex.klause.lp.cut

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.lp.statesBothBounds
import com.eignex.klause.lp.statesLowerBound
import com.eignex.klause.lp.statesUpperBound
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.nextUp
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
internal class RltLinearRow(
    val cols: IntArray,
    val coeffs: DoubleArray,
    val rhs: Double,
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

    private fun lookupProduct(k: Int, j: Int): RltProductRep? =
        productMap[rltPairKey(minOf(k, j), maxOf(k, j))]

    // Separate violated RLT cuts in numerical binary64 mode with outward-rounded RHS (zero exact fallback).
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "LongParameterList")
    fun separateNumerical(
        primal: DoubleArray,
        lowerBounds: DoubleArray,
        upperBounds: DoubleArray,
        isBinary: BooleanArray,
        feasibilityTolerance: Double,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        onWork: (Long) -> Unit = {},
        tuning: CutTuning = CutTuning.DEFAULT,
        seenKeys: MutableSet<String>? = null,
    ): List<RltCut> {
        if (isEmpty || maxCuts <= 0 || workLimit <= 0L || stop()) return emptyList()
        val tol = cutViolationTolerance(feasibilityTolerance)
        val efficacyFloor = minCutEfficacy(feasibilityTolerance, tuning.minCutEfficacy)
        val maxCandidates = maxOf(maxCuts * 2, tuning.modelCutMaxCandidates)
        val maxWidth = tuning.rltMaxRowWidth
        val maxRows = tuning.rltMaxRows
        val maxMults = tuning.rltMaxMultipliersPerRow
        if (maxWidth <= 0 || maxRows <= 0 || maxMults <= 0) return emptyList()

        var spent = 0L
        var pending = 0L
        fun charge(units: Long): Boolean {
            spent += units
            pending += units
            if (pending >= SEPARATOR_POLL_BATCH) {
                onWork(pending)
                stop.charge(pending)
                pending = 0L
                if (stop()) return false
            }
            return spent < workLimit
        }

        // Order candidate rows by smallest slack at `primal` (tight rows yield the strongest RLT cuts).
        val eligibleIndices = IntArrayList()
        val eligibleSlacks = ArrayList<Double>()
        for (rIdx in rows.indices) {
            if (!charge(1L)) break
            val row = rows[rIdx]
            if (row.cols.size !in 2..maxWidth) continue
            var act = 0.0
            var finite = true
            var hasProductCol = false
            for (t in row.cols.indices) {
                val c = row.cols[t]
                if (c !in primal.indices || !primal[c].isFinite()) {
                    finite = false
                    break
                }
                act += row.coeffs[t] * primal[c]
                if (productNeighbors[c].isNotEmpty()) hasProductCol = true
            }
            if (!finite || !hasProductCol || !act.isFinite() || !row.rhs.isFinite()) continue
            val slack = maxOf(0.0, row.rhs - act)
            eligibleIndices.add(rIdx)
            eligibleSlacks.add(slack)
        }
        if (eligibleIndices.isEmpty() || stop() || spent >= workLimit) {
            flushWork(pending, onWork, stop)
            return emptyList()
        }
        val rowOrder = argsortBy(eligibleIndices.size) { a, b ->
            eligibleSlacks[a].compareTo(eligibleSlacks[b])
        }
        val scanRows = minOf(rowOrder.size, maxRows)

        val candidates = ArrayList<RltCut>()
        val localSeen = HashSet<String>()
        val multHits = MutableIntLongMap()
        val multList = IntArrayList()
        val coeffBoxes = MutableIntObjectMap<RealBox>()

        fun addCoeffBox(col: Int, delta: RealBox) {
            if (delta.isPoint && delta.lower == 0.0) return
            val prev = coeffBoxes[col]
            val next = if (prev == null) delta else prev.plusOutward(delta)
            if (next.isPoint && next.lower == 0.0) coeffBoxes.remove(col) else coeffBoxes.put(col, next)
        }

        fun tryMultiplyNumerical(row: RltLinearRow, k: Int, fromUpper: Boolean) {
            val boundVal = if (fromUpper) upperBounds[k] else lowerBounds[k]
            if (!boundVal.isFinite()) return
            val kLo = lowerBounds[k]
            val kHi = upperBounds[k]
            if (kLo.isFinite() && kHi.isFinite() && kHi - kLo <= tol) return
            val slackMult = if (row.readsSlack) {
                if (kLo.isFinite() && kHi.isFinite()) (kHi - kLo).coerceAtLeast(1.0) else Double.POSITIVE_INFINITY
            } else {
                0.0
            }
            val boundBox = RealBox.point(boundVal)
            val rhsValBox = RealBox.point(row.rhs)
            coeffBoxes.clear()
            var rhsBox = if (fromUpper) {
                addCoeffBox(k, rhsValBox)
                rhsValBox.timesOutward(boundBox)
            } else {
                addCoeffBox(k, rhsValBox.negate())
                rhsValBox.timesOutward(boundBox).negate()
            }
            var representedProducts = 0
            for (t in row.cols.indices) {
                val j = row.cols[t]
                val a = row.coeffs[t]
                if (a == 0.0) continue
                val aBox = RealBox.point(a)
                if (j == k && isBinary[k]) {
                    representedProducts++
                    if (!fromUpper) {
                        val factor = RealBox.point(1.0).minusOutward(boundBox)
                        addCoeffBox(k, aBox.timesOutward(factor))
                    } else {
                        val factor = boundBox.minusOutward(RealBox.point(1.0))
                        addCoeffBox(k, aBox.timesOutward(factor))
                    }
                    continue
                }
                val rep = lookupProduct(k, j)
                if (rep != null) {
                    representedProducts++
                    val ck = if (rep.colA == k) rep.ca else rep.cb
                    val cj = if (rep.colA == k) rep.cb else rep.ca
                    if (!fromUpper) {
                        addCoeffBox(rep.wCol, aBox.timesOutward(RealBox.point(rep.sign.toDouble())))
                        if (ck != 0L) addCoeffBox(k, aBox.timesOutward(RealBox.point(ck.toDouble())))
                        val jFactor = RealBox.point(cj.toDouble()).minusOutward(boundBox)
                        addCoeffBox(j, aBox.timesOutward(jFactor))
                        if (rep.c0 != 0L) {
                            rhsBox = rhsBox.minusOutward(aBox.timesOutward(RealBox.point(rep.c0.toDouble())))
                        }
                    } else {
                        addCoeffBox(rep.wCol, aBox.timesOutward(RealBox.point((-rep.sign).toDouble())))
                        if (ck != 0L) addCoeffBox(k, aBox.timesOutward(RealBox.point((-ck).toDouble())))
                        val jFactor = boundBox.minusOutward(RealBox.point(cj.toDouble()))
                        addCoeffBox(j, aBox.timesOutward(jFactor))
                        if (rep.c0 != 0L) {
                            rhsBox = rhsBox.plusOutward(aBox.timesOutward(RealBox.point(rep.c0.toDouble())))
                        }
                    }
                } else {
                    // Sound relaxation of missing term `a * x_j * h(x_k) >= a * B_j * h(x_k)`.
                    val bj = if (a > 0.0) lowerBounds[j] else upperBounds[j]
                    if (!bj.isFinite()) return
                    if (bj == 0.0) continue
                    val abj = aBox.timesOutward(RealBox.point(bj))
                    if (!fromUpper) {
                        addCoeffBox(k, abj)
                        rhsBox = rhsBox.plusOutward(abj.timesOutward(boundBox))
                    } else {
                        addCoeffBox(k, abj.negate())
                        rhsBox = rhsBox.minusOutward(abj.timesOutward(boundBox))
                    }
                }
            }
            if (representedProducts == 0 || coeffBoxes.isEmpty() || !rhsBox.upper.isFinite()) return

            var nnz = 0
            coeffBoxes.forEach { _, box -> if (!box.isPoint || box.lower != 0.0) nnz++ }
            if (nnz < 2) return
            val cols = IntArray(nnz)
            var out = 0
            coeffBoxes.forEach { c, box -> if (!box.isPoint || box.lower != 0.0) cols[out++] = c }
            cols.sort()
            val coeffs = DoubleArray(nnz)
            var rhsAdj = rhsBox.upper
            var minAbs = Double.POSITIVE_INFINITY
            var maxAbs = 0.0
            var lhs = 0.0
            var normSq = 0.0
            for (i in 0 until nnz) {
                val col = cols[i]
                val box = coeffBoxes.getValue(col)
                if (!box.lower.isFinite() || !box.upper.isFinite()) return
                val mid = box.midpoint()
                if (!mid.isFinite()) return
                val err = maxOf(mid - box.lower, box.upper - mid)
                if (err > 0.0) {
                    val lo = lowerBounds[col]
                    val hi = upperBounds[col]
                    if (!lo.isFinite() || !hi.isFinite()) return
                    val mag = maxOf(abs(lo), abs(hi))
                    val termErr = (err * mag).nextUp()
                    if (!termErr.isFinite()) return
                    rhsAdj = outwardAddUpper(rhsAdj, termErr)
                    if (!rhsAdj.isFinite()) return
                }
                coeffs[i] = mid
                val absC = abs(mid)
                if (absC < MODEL_CUT_MIN_COEFF || absC > MODEL_CUT_MAX_COEFF) return
                if (absC < minAbs) minAbs = absC
                if (absC > maxAbs) maxAbs = absC
                lhs += mid * primal[col]
                normSq += mid * mid
            }
            if (minAbs <= 0.0 || maxAbs / minAbs > MODEL_CUT_MAX_DYNAMISM) return
            val viol = lhs - rhsAdj
            if (!viol.isFinite() || viol <= tol * maxOf(1.0, abs(rhsAdj))) return
            val norm = sqrt(normSq)
            if (norm <= 0.0) return
            val efficacy = viol / norm
            if (!efficacy.isFinite() || efficacy <= efficacyFloor) return
            val key = rltCutSignature(cols, coeffs, rhsAdj)
            if (seenKeys != null && key in seenKeys) return
            if (!localSeen.add(key)) return
            candidates.add(
                RltCut(
                    columns = cols,
                    coefficients = coeffs,
                    rhs = rhsAdj,
                    efficacy = efficacy,
                    readsSlack = row.readsSlack,
                    rowSource = row.rowSource,
                    slackMultiplier = slackMult,
                ),
            )
        }

        outer@ for (idx in 0 until scanRows) {
            if (candidates.size >= maxCandidates) break
            val row = rows[eligibleIndices[rowOrder[idx]]]
            if (!charge(1L + row.cols.size)) break
            multHits.clear()
            multList.clear()
            for (t in row.cols.indices) {
                val j = row.cols[t]
                val nbrs = productNeighbors[j]
                for (nIdx in nbrs.indices) {
                    val k = nbrs[nIdx]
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
            val limit = minOf(multOrder.size, maxMults)
            for (mIdx in 0 until limit) {
                if (candidates.size >= maxCandidates || !charge(row.cols.size.toLong())) break@outer
                val k = multList[multOrder[mIdx]]
                if (lowerBounds[k].isFinite()) tryMultiplyNumerical(row, k, fromUpper = false)
                if (upperBounds[k].isFinite()) tryMultiplyNumerical(row, k, fromUpper = true)
            }
        }
        flushWork(pending, onWork, stop)
        if (candidates.isEmpty()) return emptyList()
        candidates.sortByDescending { it.efficacy }
        val selected = selectNonparallelCuts(candidates, maxCuts, tuning.modelCutMaxCosine, cosine = ::rltCutCosine)
        if (seenKeys != null) {
            for (cut in selected) seenKeys.add(rltCutSignature(cut.columns, cut.coefficients, cut.rhs))
        }
        return selected
    }

    // Separate violated RLT cuts with exact BigFraction arithmetic (for exact-mode spatial B&B).
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "LongParameterList")
    fun separateExact(
        primal: DoubleArray,
        lowerBounds: Array<BigFraction?>,
        upperBounds: Array<BigFraction?>,
        isBinary: BooleanArray,
        maxBits: Int,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        onWork: (Long) -> Unit = {},
        tuning: CutTuning = CutTuning.DEFAULT,
        seenKeys: MutableSet<String>? = null,
    ): List<RltCut> {
        if (isEmpty || maxCuts <= 0 || workLimit <= 0L || stop()) return emptyList()
        val tol = cutViolationTolerance()
        val efficacyFloor = minCutEfficacy(minEfficacy = tuning.minCutEfficacy)
        val maxCandidates = maxOf(maxCuts * 2, tuning.modelCutMaxCandidates)
        val maxWidth = tuning.rltMaxRowWidth
        val maxRows = tuning.rltMaxRows
        val maxMults = tuning.rltMaxMultipliersPerRow
        if (maxWidth <= 0 || maxRows <= 0 || maxMults <= 0) return emptyList()

        var spent = 0L
        var pending = 0L
        fun charge(units: Long): Boolean {
            spent += units
            pending += units
            if (pending >= SEPARATOR_POLL_BATCH) {
                onWork(pending)
                stop.charge(pending)
                pending = 0L
                if (stop()) return false
            }
            return spent < workLimit
        }

        val eligibleIndices = IntArrayList()
        val eligibleSlacks = ArrayList<Double>()
        for (rIdx in rows.indices) {
            if (!charge(1L)) break
            val row = rows[rIdx]
            if (row.cols.size !in 2..maxWidth || row.exactCoeffs == null || row.exactRhs == null) continue
            var act = 0.0
            var finite = true
            var hasProductCol = false
            for (t in row.cols.indices) {
                val c = row.cols[t]
                if (c !in primal.indices || !primal[c].isFinite()) {
                    finite = false
                    break
                }
                act += row.coeffs[t] * primal[c]
                if (productNeighbors[c].isNotEmpty()) hasProductCol = true
            }
            if (!finite || !hasProductCol || !act.isFinite()) continue
            eligibleIndices.add(rIdx)
            eligibleSlacks.add(maxOf(0.0, row.rhs - act))
        }
        if (eligibleIndices.isEmpty() || stop() || spent >= workLimit) {
            flushWork(pending, onWork, stop)
            return emptyList()
        }
        val rowOrder = argsortBy(eligibleIndices.size) { a, b ->
            eligibleSlacks[a].compareTo(eligibleSlacks[b])
        }
        val scanRows = minOf(rowOrder.size, maxRows)

        val candidates = ArrayList<RltCut>()
        val localSeen = HashSet<String>()
        val multHits = MutableIntLongMap()
        val multList = IntArrayList()
        val exactMap = MutableIntObjectMap<BigFraction>()

        fun addExact(col: Int, delta: BigFraction) {
            if (delta.isZero) return
            val prev = exactMap[col]
            val next = if (prev == null) delta else prev + delta
            if (next.isZero) exactMap.remove(col) else exactMap.put(col, next)
        }

        fun tryMultiplyExact(row: RltLinearRow, k: Int, fromUpper: Boolean) {
            val rowExact = row.exactCoeffs ?: return
            val rowRhs = row.exactRhs ?: return
            val boundVal = if (fromUpper) upperBounds[k] else lowerBounds[k] ?: return
            if (boundVal == null) return
            val kLo = lowerBounds[k]
            val kHi = upperBounds[k]
            if (kLo != null && kHi != null && kLo >= kHi) return
            exactMap.clear()
            var rhsExact = if (fromUpper) {
                addExact(k, rowRhs)
                rowRhs * boundVal
            } else {
                addExact(k, rowRhs.negated())
                (rowRhs * boundVal).negated()
            }
            var representedProducts = 0
            for (t in row.cols.indices) {
                val j = row.cols[t]
                val a = rowExact[t]
                if (a.isZero) continue
                if (j == k && isBinary[k]) {
                    representedProducts++
                    val factor = if (!fromUpper) BigFraction.ONE - boundVal else boundVal - BigFraction.ONE
                    addExact(k, a * factor)
                    continue
                }
                val rep = lookupProduct(k, j)
                if (rep != null) {
                    representedProducts++
                    val ck = if (rep.colA == k) rep.ca else rep.cb
                    val cj = if (rep.colA == k) rep.cb else rep.ca
                    if (!fromUpper) {
                        addExact(rep.wCol, a * BigFraction.ofLong(rep.sign))
                        if (ck != 0L) addExact(k, a * BigFraction.ofLong(ck))
                        addExact(j, a * (BigFraction.ofLong(cj) - boundVal))
                        if (rep.c0 != 0L) rhsExact -= a * BigFraction.ofLong(rep.c0)
                    } else {
                        addExact(rep.wCol, a * BigFraction.ofLong(-rep.sign))
                        if (ck != 0L) addExact(k, a * BigFraction.ofLong(-ck))
                        addExact(j, a * (boundVal - BigFraction.ofLong(cj)))
                        if (rep.c0 != 0L) rhsExact += a * BigFraction.ofLong(rep.c0)
                    }
                } else {
                    val bj = (if (a.signum() > 0) lowerBounds[j] else upperBounds[j]) ?: return
                    if (bj.isZero) continue
                    val abj = a * bj
                    if (!fromUpper) {
                        addExact(k, abj)
                        rhsExact += abj * boundVal
                    } else {
                        addExact(k, abj.negated())
                        rhsExact -= abj * boundVal
                    }
                }
            }
            if (representedProducts == 0 || exactMap.size < 2 || rhsExact.maxBitLength() > maxBits) return
            val nnz = exactMap.size
            val cols = IntArray(nnz)
            var out = 0
            var fits = true
            exactMap.forEach { c, v ->
                if (v.maxBitLength() > maxBits) fits = false
                cols[out++] = c
            }
            if (!fits) return
            cols.sort()
            val exactList = ArrayList<BigFraction>(nnz)
            val dblCoeffs = DoubleArray(nnz)
            var lhs = 0.0
            var normSq = 0.0
            for (i in 0 until nnz) {
                val v = exactMap.getValue(cols[i])
                val d = v.toDouble()
                if (!d.isFinite()) return
                exactList.add(v)
                dblCoeffs[i] = d
                lhs += d * primal[cols[i]]
                normSq += d * d
            }
            val rhsD = rhsExact.toDouble()
            if (!rhsD.isFinite()) return
            val viol = lhs - rhsD
            if (!viol.isFinite() || viol <= tol * maxOf(1.0, abs(rhsD))) return
            val norm = sqrt(normSq)
            if (norm <= 0.0) return
            val efficacy = viol / norm
            if (!efficacy.isFinite() || efficacy <= efficacyFloor) return
            val key = rltCutSignature(cols, dblCoeffs, rhsD)
            if (seenKeys != null && key in seenKeys) return
            if (!localSeen.add(key)) return
            candidates.add(
                RltCut(
                    columns = cols,
                    coefficients = dblCoeffs,
                    rhs = rhsD,
                    efficacy = efficacy,
                    exactCoefficients = exactList,
                    exactRhs = rhsExact,
                ),
            )
        }

        outer@ for (idx in 0 until scanRows) {
            if (candidates.size >= maxCandidates) break
            val row = rows[eligibleIndices[rowOrder[idx]]]
            if (!charge(1L + row.cols.size)) break
            multHits.clear()
            multList.clear()
            for (t in row.cols.indices) {
                val j = row.cols[t]
                val nbrs = productNeighbors[j]
                for (nIdx in nbrs.indices) {
                    val k = nbrs[nIdx]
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
            val limit = minOf(multOrder.size, maxMults)
            for (mIdx in 0 until limit) {
                if (candidates.size >= maxCandidates || !charge(row.cols.size.toLong())) break@outer
                val k = multList[multOrder[mIdx]]
                if (lowerBounds[k] != null) tryMultiplyExact(row, k, fromUpper = false)
                if (upperBounds[k] != null) tryMultiplyExact(row, k, fromUpper = true)
            }
        }
        flushWork(pending, onWork, stop)
        if (candidates.isEmpty()) return emptyList()
        candidates.sortByDescending { it.efficacy }
        val selected = selectNonparallelCuts(candidates, maxCuts, tuning.modelCutMaxCosine, cosine = ::rltCutCosine)
        if (seenKeys != null) {
            for (cut in selected) seenKeys.add(rltCutSignature(cut.columns, cut.coefficients, cut.rhs))
        }
        return selected
    }

    // Separate violated exact Long RLT cuts (for finite integer `CutSeparator`).
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "LongParameterList")
    fun separateExactLong(
        primal: DoubleArray,
        hasLower: BooleanArray,
        lowerBounds: LongArray,
        hasUpper: BooleanArray,
        upperBounds: LongArray,
        isBinary: BooleanArray,
        feasibilityTolerance: Double,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        onWork: (Long) -> Unit = {},
        tuning: CutTuning = CutTuning.DEFAULT,
    ): List<Cut> {
        if (isEmpty || maxCuts <= 0 || workLimit <= 0L || stop()) return emptyList()
        val tol = cutViolationTolerance(feasibilityTolerance)
        val efficacyFloor = minCutEfficacy(feasibilityTolerance, tuning.minCutEfficacy)
        val maxCandidates = maxOf(maxCuts * 2, tuning.modelCutMaxCandidates)
        val maxWidth = tuning.rltMaxRowWidth
        val maxRows = tuning.rltMaxRows
        val maxMults = tuning.rltMaxMultipliersPerRow
        val maxCoeff = tuning.modelCutMaxIntCoeff
        val maxRhs = tuning.modelCutMaxIntRhs
        if (maxWidth <= 0 || maxRows <= 0 || maxMults <= 0) return emptyList()

        var spent = 0L
        var pending = 0L
        fun charge(units: Long): Boolean {
            spent += units
            pending += units
            if (pending >= SEPARATOR_POLL_BATCH) {
                onWork(pending)
                stop.charge(pending)
                pending = 0L
                if (stop()) return false
            }
            return spent < workLimit
        }

        val eligibleIndices = IntArrayList()
        val eligibleSlacks = ArrayList<Double>()
        for (rIdx in rows.indices) {
            if (!charge(1L)) break
            val row = rows[rIdx]
            if (row.cols.size !in 2..maxWidth || row.intCoeffs == null) continue
            var act = 0.0
            var finite = true
            var hasProductCol = false
            for (t in row.cols.indices) {
                val c = row.cols[t]
                if (c !in primal.indices || !primal[c].isFinite()) {
                    finite = false
                    break
                }
                act += row.coeffs[t] * primal[c]
                if (productNeighbors[c].isNotEmpty()) hasProductCol = true
            }
            if (!finite || !hasProductCol || !act.isFinite()) continue
            eligibleIndices.add(rIdx)
            eligibleSlacks.add(maxOf(0.0, row.rhs - act))
        }
        if (eligibleIndices.isEmpty() || stop() || spent >= workLimit) {
            flushWork(pending, onWork, stop)
            return emptyList()
        }
        val rowOrder = argsortBy(eligibleIndices.size) { a, b ->
            eligibleSlacks[a].compareTo(eligibleSlacks[b])
        }
        val scanRows = minOf(rowOrder.size, maxRows)

        val candidates = ArrayList<RltCut>()
        val localSeen = HashSet<String>()
        val multHits = MutableIntLongMap()
        val multList = IntArrayList()
        val coeffMap = MutableIntLongMap()

        fun addChecked(col: Int, delta: Long) {
            if (delta == 0L) return
            val prev = coeffMap.getOrDefault(col, 0L)
            val next = addExact(prev, delta)
            if (next == 0L) coeffMap.remove(col) else coeffMap.put(col, next)
        }

        fun tryMultiplyLong(row: RltLinearRow, k: Int, fromUpper: Boolean) {
            val intCoeffs = row.intCoeffs ?: return
            if (fromUpper && !hasUpper[k]) return
            if (!fromUpper && !hasLower[k]) return
            if (hasLower[k] && hasUpper[k] && lowerBounds[k] >= upperBounds[k]) return
            val boundVal = if (fromUpper) upperBounds[k] else lowerBounds[k]
            coeffMap.clear()
            var rhs = try {
                if (fromUpper) {
                    addChecked(k, row.intRhs)
                    mulExact(row.intRhs, boundVal)
                } else {
                    addChecked(k, mulExact(-1L, row.intRhs))
                    mulExact(-1L, mulExact(row.intRhs, boundVal))
                }
            } catch (_: CheckedLongOverflowException) {
                return
            }
            var representedProducts = 0
            try {
                for (t in row.cols.indices) {
                    val j = row.cols[t]
                    val a = intCoeffs[t]
                    if (a == 0L) continue
                    if (j == k && isBinary[k]) {
                        representedProducts++
                        val factor = if (!fromUpper) subExact(1L, boundVal) else subExact(boundVal, 1L)
                        addChecked(k, mulExact(a, factor))
                        continue
                    }
                    val rep = lookupProduct(k, j)
                    if (rep != null) {
                        representedProducts++
                        val ck = if (rep.colA == k) rep.ca else rep.cb
                        val cj = if (rep.colA == k) rep.cb else rep.ca
                        if (!fromUpper) {
                            addChecked(rep.wCol, mulExact(a, rep.sign))
                            if (ck != 0L) addChecked(k, mulExact(a, ck))
                            addChecked(j, mulExact(a, subExact(cj, boundVal)))
                            if (rep.c0 != 0L) rhs = subExact(rhs, mulExact(a, rep.c0))
                        } else {
                            addChecked(rep.wCol, mulExact(a, -rep.sign))
                            if (ck != 0L) addChecked(k, mulExact(a, -ck))
                            addChecked(j, mulExact(a, subExact(boundVal, cj)))
                            if (rep.c0 != 0L) rhs = addExact(rhs, mulExact(a, rep.c0))
                        }
                    } else {
                        val hasB = if (a > 0L) hasLower[j] else hasUpper[j]
                        if (!hasB) return
                        val bj = if (a > 0L) lowerBounds[j] else upperBounds[j]
                        if (bj == 0L) continue
                        val abj = mulExact(a, bj)
                        if (!fromUpper) {
                            addChecked(k, abj)
                            rhs = addExact(rhs, mulExact(abj, boundVal))
                        } else {
                            addChecked(k, mulExact(-1L, abj))
                            rhs = subExact(rhs, mulExact(abj, boundVal))
                        }
                    }
                }
            } catch (_: CheckedLongOverflowException) {
                return
            }
            if (representedProducts == 0 || coeffMap.size < 2 || abs(rhs) > maxRhs) return
            val nnz = coeffMap.size
            val cols = IntArray(nnz)
            var out = 0
            var withinCap = true
            coeffMap.forEach { c, v ->
                if (abs(v) > maxCoeff) withinCap = false
                cols[out++] = c
            }
            if (!withinCap) return
            cols.sort()
            val longs = LongArray(nnz)
            val dbls = DoubleArray(nnz)
            var lhs = 0.0
            var normSq = 0.0
            for (i in 0 until nnz) {
                val v = coeffMap.getOrDefault(cols[i], 0L)
                longs[i] = v
                val d = v.toDouble()
                dbls[i] = d
                lhs += d * primal[cols[i]]
                normSq += d * d
            }
            val rhsD = rhs.toDouble()
            val viol = lhs - rhsD
            if (!viol.isFinite() || viol <= tol * maxOf(1.0, abs(rhsD))) return
            val norm = sqrt(normSq)
            if (norm <= 0.0) return
            val efficacy = viol / norm
            if (!efficacy.isFinite() || efficacy <= efficacyFloor) return
            val key = rltLongCutSignature(cols, longs, rhs)
            if (!localSeen.add(key)) return
            val cut = Cut(
                SparseLongRow.takeSorted(cols, longs), Relation.LE, rhs, global = true, family = CutFamily.RLT,
            )
            candidates.add(RltCut(cols, dbls, rhsD, efficacy, intCut = cut))
        }

        outer@ for (idx in 0 until scanRows) {
            if (candidates.size >= maxCandidates) break
            val row = rows[eligibleIndices[rowOrder[idx]]]
            if (!charge(1L + row.cols.size)) break
            multHits.clear()
            multList.clear()
            for (t in row.cols.indices) {
                val j = row.cols[t]
                val nbrs = productNeighbors[j]
                for (nIdx in nbrs.indices) {
                    val k = nbrs[nIdx]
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
            val limit = minOf(multOrder.size, maxMults)
            for (mIdx in 0 until limit) {
                if (candidates.size >= maxCandidates || !charge(row.cols.size.toLong())) break@outer
                val k = multList[multOrder[mIdx]]
                if (hasLower[k]) tryMultiplyLong(row, k, fromUpper = false)
                if (hasUpper[k]) tryMultiplyLong(row, k, fromUpper = true)
            }
        }
        flushWork(pending, onWork, stop)
        if (candidates.isEmpty()) return emptyList()
        candidates.sortByDescending { it.efficacy }
        val selected = selectNonparallelCuts(candidates, maxCuts, tuning.modelCutMaxCosine, cosine = ::rltCutCosine)
        return selected.mapNotNull { it.intCut }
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
            val built = buildFiniteRltState(ctx.problem, ctx.relaxation, ctx.tuning)
            cachedRelaxation = ctx.relaxation
            cachedState = built
            built
        } ?: return emptyList()
        if (state.system.isEmpty) return emptyList()
        return state.system.separateExactLong(
            primal = ctx.primal,
            hasLower = state.hasLower,
            lowerBounds = state.lowerBounds,
            hasUpper = state.hasUpper,
            upperBounds = state.upperBounds,
            isBinary = state.isBinary,
            feasibilityTolerance = ctx.feasibilityTolerance,
            maxCuts = ctx.tuning.modelCutMaxCuts,
            workLimit = ctx.workLimit,
            stop = ctx.cancellation,
            onWork = ctx.onWork,
            tuning = ctx.tuning,
        )
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun buildFiniteRltState(
        problem: Problem,
        relaxation: LpRelaxation,
        tuning: CutTuning,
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

        val maxWidth = tuning.rltMaxRowWidth
        val rows = ArrayList<RltLinearRow>()
        val merged = MutableIntLongMap()

        fun emitRow(rhs: Long, flip: Boolean) {
            if (merged.size !in 2..maxWidth) return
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
                factor.realVars.isEmpty() && !factor.hasRealStorage && factor.size in 2..maxWidth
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
                factor.literals.size in 2..maxWidth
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

private fun flushWork(pending: Long, onWork: (Long) -> Unit, stop: ExecutionControl) {
    if (pending > 0L) {
        onWork(pending)
        stop.charge(pending)
    }
}

private fun rltCutSignature(cols: IntArray, coeffs: DoubleArray, rhs: Double): String {
    var scale = 0.0
    for (c in coeffs) {
        val a = abs(c)
        if (a > scale) scale = a
    }
    if (scale <= 0.0) return ""
    return buildString {
        append((rhs / scale * 1e6).toLong())
        for (i in cols.indices) {
            append(':').append(cols[i]).append(',').append((coeffs[i] / scale * 1e6).toLong())
        }
    }
}

private fun rltLongCutSignature(cols: IntArray, coeffs: LongArray, rhs: Long): String = buildString {
    append(rhs)
    for (i in cols.indices) append(':').append(cols[i]).append(',').append(coeffs[i])
}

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
