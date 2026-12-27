package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.util.DEKKER_MAX_NORMAL
import com.eignex.klause.util.DEKKER_MIN_NORMAL
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.VELTKAMP_SPLIT
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import kotlin.math.abs
import kotlin.math.hypot
import kotlin.math.nextDown
import kotlin.math.nextUp

/**
 * Sparse symmetric matrix stored as upper-triangular (row <= col) coalesced entries.
 * Represents the symmetric Hessian H in `0.5 * x^T H x + c^T x + d`.
 */
internal class SparseSymmetricMatrix(
    val dimension: Int,
    val rowIndices: IntArray,
    val colIndices: IntArray,
    val values: DoubleArray,
    val coalesceRowErrors: DoubleArray? = null,
    val errorEdgeRows: IntArray = IntArray(0),
    val errorEdgeCols: IntArray = IntArray(0),
) {
    init {
        require(dimension >= 0)
        require(rowIndices.size == colIndices.size && rowIndices.size == values.size)
    }

    val nnzUpper: Int get() = values.size

    private val rowPtr: IntArray by lazy(LazyThreadSafetyMode.NONE) {
        val counts = IntArray(dimension + 1)
        for (k in rowIndices.indices) counts[rowIndices[k] + 1]++
        for (r in 0 until dimension) counts[r + 1] += counts[r]
        counts
    }

    private val csrCols: IntArray by lazy(LazyThreadSafetyMode.NONE) {
        val ptr = rowPtr.copyOf()
        val out = IntArray(colIndices.size)
        for (k in rowIndices.indices) {
            val pos = ptr[rowIndices[k]]++
            out[pos] = colIndices[k]
        }
        out
    }

    private val csrVals: DoubleArray by lazy(LazyThreadSafetyMode.NONE) {
        val ptr = rowPtr.copyOf()
        val out = DoubleArray(values.size)
        for (k in rowIndices.indices) {
            val pos = ptr[rowIndices[k]]++
            out[pos] = values[k]
        }
        out
    }

    fun multiply(x: DoubleArray, out: DoubleArray) {
        out.fill(0.0)
        for (k in values.indices) {
            val r = rowIndices[k]
            val c = colIndices[k]
            val v = values[k]
            out[r] += v * x[c]
            if (r != c) out[c] += v * x[r]
        }
    }

    fun quadraticForm(x: DoubleArray): Double {
        var sum = 0.0
        for (k in values.indices) {
            val r = rowIndices[k]
            val c = colIndices[k]
            val v = values[k]
            sum += if (r == c) 0.5 * v * x[r] * x[r] else v * x[r] * x[c]
        }
        return sum
    }

    /**
     * Connected components of variables that appear in at least one nonzero entry of H.
     * Linear-only variables (all-zero row/column in H) are omitted.
     */
    @Suppress("NestedBlockDepth")
    fun connectedComponents(stop: ExecutionControl = ExecutionControl.Never): List<IntArray>? {
        val active = BooleanArray(dimension)
        val adj = Array(dimension) { IntArrayList() }
        for (k in values.indices) {
            if (stop.stoppedAfter()) return null
            if (values[k] == 0.0) continue
            val r = rowIndices[k]
            val c = colIndices[k]
            active[r] = true
            active[c] = true
            if (r != c) {
                adj[r].add(c)
                adj[c].add(r)
            }
        }
        for (k in errorEdgeRows.indices) {
            if (stop.stoppedAfter()) return null
            val r = errorEdgeRows[k]
            val c = errorEdgeCols[k]
            active[r] = true
            active[c] = true
            if (r != c) {
                adj[r].add(c)
                adj[c].add(r)
            }
        }
        val visited = BooleanArray(dimension)
        val queue = IntArrayDeque()
        val components = ArrayList<IntArray>()
        val comp = IntArrayList()
        for (v in 0 until dimension) {
            if (!active[v] || visited[v]) continue
            if (stop.stoppedAfter()) return null
            comp.clear()
            visited[v] = true
            queue.addLast(v)
            while (queue.isNotEmpty()) {
                val u = queue.removeFirst()
                comp.add(u)
                val nbrs = adj[u]
                for (idx in 0 until nbrs.size) {
                    val w = nbrs[idx]
                    if (!visited[w]) {
                        visited[w] = true
                        queue.addLast(w)
                    }
                }
            }
            val arr = comp.toIntArray()
            arr.sort()
            components.add(arr)
        }
        return components
    }

    /** Extract the dense symmetric submatrix on [nodes] (sorted indices in `0 until dimension`) in O(nnz(block)). */
    fun extractDenseBlock(nodes: IntArray, globalToLocal: IntArray): Array<DoubleArray> {
        val k = nodes.size
        val block = Array(k) { DoubleArray(k) }
        for (i in 0 until k) globalToLocal[nodes[i]] = i
        val ptr = rowPtr
        val cols = csrCols
        val vals = csrVals
        for (lr in 0 until k) {
            val gr = nodes[lr]
            for (p in ptr[gr] until ptr[gr + 1]) {
                val lc = globalToLocal[cols[p]]
                if (lc < 0) continue
                val v = vals[p]
                block[lr][lc] += v
                if (lr != lc) block[lc][lr] += v
            }
        }
        for (i in 0 until k) globalToLocal[nodes[i]] = -1
        return block
    }

    companion object {
        fun fromUpperEntries(
            dimension: Int,
            rows: IntArray,
            cols: IntArray,
            vals: DoubleArray,
        ): SparseSymmetricMatrix {
            val perRow = Array(dimension) { MutableIntDoubleMap() }
            var rowErrs: DoubleArray? = null
            var errEdgeR: IntArrayList? = null
            var errEdgeC: IntArrayList? = null
            for (k in vals.indices) {
                val v = vals[k]
                if (v == 0.0) continue
                val a = minOf(rows[k], cols[k])
                val b = maxOf(rows[k], cols[k])
                val map = perRow[a]
                if (map.containsKey(b)) {
                    val prev = map.getOrDefault(b, 0.0)
                    val next = prev + v
                    // Knuth TwoSum error: exact rounding loss of `prev + v` in binary64.
                    val dv = next - prev
                    val err = abs((prev - (next - dv)) + (v - dv))
                    if (err != 0.0 || !next.isFinite()) {
                        val errs = rowErrs ?: DoubleArray(dimension).also { rowErrs = it }
                        val bound = if (err.isFinite()) err.nextUp() else Double.POSITIVE_INFINITY
                        errs[a] = if (errs[a] == 0.0) bound else (errs[a] + bound).nextUp()
                        if (a != b) {
                            errs[b] = if (errs[b] == 0.0) bound else (errs[b] + bound).nextUp()
                        }
                        val er = errEdgeR ?: IntArrayList().also { errEdgeR = it }
                        val ec = errEdgeC ?: IntArrayList().also { errEdgeC = it }
                        er.add(a)
                        ec.add(b)
                    }
                    if (next == 0.0) map.remove(b) else map.put(b, next)
                } else {
                    map.put(b, v)
                }
            }
            var nnz = 0
            for (r in 0 until dimension) nnz += perRow[r].size
            val outR = IntArray(nnz)
            val outC = IntArray(nnz)
            val outV = DoubleArray(nnz)
            var idx = 0
            for (r in 0 until dimension) {
                val map = perRow[r]
                if (map.isEmpty()) continue
                val cs = IntArray(map.size)
                var pos = 0
                map.forEach { c, _ -> cs[pos++] = c }
                cs.sort()
                for (c in cs) {
                    outR[idx] = r
                    outC[idx] = c
                    outV[idx] = map.getOrDefault(c, 0.0)
                    idx++
                }
            }
            return SparseSymmetricMatrix(
                dimension,
                outR,
                outC,
                outV,
                rowErrs,
                errEdgeR?.toIntArray() ?: IntArray(0),
                errEdgeC?.toIntArray() ?: IntArray(0),
            )
        }
    }
}

/**
 * Result of complete-pivoting LDL^T PSD analysis on a symmetric k x k block A:
 * `A = sum_{p=0 until rank} d[p] * l[p] * l[p]^T + E` where `d[p] > 0`, `l[p]` is in the block's
 * original variable order, `rowResidualSums[i] = sum_j |E[i][j]|`, and `gershgorinCertifiedPsd` is true
 * when `E` is mathematically proven PSD (either identically zero or diagonally dominant after a shift).
 */
internal sealed interface PsdBlockResult {
    data object Indefinite : PsdBlockResult
    data object Stopped : PsdBlockResult

    class PositiveSemidefinite(
        val factors: Array<DoubleArray>,
        val pivots: DoubleArray,
        val pivotIndices: IntArray,
        val rowResidualSums: DoubleArray,
        val residualInfNorm: Double,
        val gershgorinCertifiedPsd: Boolean,
        val sourceErrorsAbsorbed: Boolean = true,
    ) : PsdBlockResult {
        val rank: Int get() = pivots.size
    }
}

/**
 * Complete-pivoting LDL^T PSD test and factorization on a symmetric k x k matrix [matrix].
 *
 * Complete pivoting avoids square roots in factor entries (preserving exact binary64 representations for
 * dyadic/integer singular PSD Hessians) and explicitly bounds the residual `E = A - sum d_p l_p l_p^T`.
 * When `E` is nonzero, attempts a Gershgorin diagonal shift `A - delta * I` so strictly PD blocks remain
 * soundly certified PSD even on unbounded variables.
 */
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun pivotedLdltPsd(
    matrix: Array<DoubleArray>,
    stop: ExecutionControl = ExecutionControl.Never,
    allowGershgorinShift: Boolean = true,
    extraRowErrors: DoubleArray? = null,
): PsdBlockResult {
    val k = matrix.size
    if (k == 0) {
        return PsdBlockResult.PositiveSemidefinite(
            emptyArray(), DoubleArray(0), IntArray(0), DoubleArray(0), 0.0, true,
        )
    }
    var infNorm = 0.0
    for (i in 0 until k) {
        var rowSum = 0.0
        for (j in 0 until k) {
            val v = matrix[i][j]
            if (!v.isFinite()) return PsdBlockResult.Indefinite
            rowSum += abs(v)
        }
        if (rowSum > infNorm) infNorm = rowSum
    }
    if (infNorm == 0.0) {
        val hasExtra = extraRowErrors != null && extraRowErrors.any { !it.isFinite() || it > 0.0 }
        return PsdBlockResult.PositiveSemidefinite(
            emptyArray(), DoubleArray(0), IntArray(0), DoubleArray(k), 0.0, true,
            sourceErrorsAbsorbed = !hasExtra,
        )
    }
    val raw = runRawPivotedLdlt(matrix, infNorm, stop)
    if (raw !is PsdBlockResult.PositiveSemidefinite) return raw
    var maxExtraErr = 0.0
    var extraValid = true
    if (extraRowErrors != null) {
        for (i in 0 until k) {
            val e = extraRowErrors[i]
            if (!e.isFinite() || e < 0.0) {
                extraValid = false
                break
            }
            if (e > maxExtraErr) maxExtraErr = e
        }
    }
    val hasExtra = !extraValid || maxExtraErr > 0.0
    if (raw.gershgorinCertifiedPsd && !hasExtra) return raw
    if (!allowGershgorinShift || !extraValid) {
        return if (!hasExtra) raw else PsdBlockResult.PositiveSemidefinite(
            raw.factors, raw.pivots, raw.pivotIndices, raw.rowResidualSums, raw.residualInfNorm,
            raw.gershgorinCertifiedPsd, sourceErrorsAbsorbed = false,
        )
    }

    // Try certifying A_true = L~ D~ L~^T + (D_shift + E_src + E~) where each diagonal shift >= extra_i + delta
    // and delta >= ||E~||_inf => D_shift + E_src + E~ is diagonally dominant with nonnegative diagonal, hence PSD
    // everywhere by Gershgorin. Shifting previously exact rows can slightly raise ||E~||_inf, so retry up to
    // QP_PSD_GERSHGORIN_MAX_ATTEMPTS using the observed shifted residual norm.
    var delta = if (raw.residualInfNorm > 0.0) {
        (QP_PSD_GERSHGORIN_SHIFT_FACTOR * raw.residualInfNorm).nextUp()
    } else {
        maxOf((QP_PSD_GERSHGORIN_SHIFT_FACTOR * maxExtraErr).nextUp(), (UNIT_ROUNDOFF * infNorm).nextUp())
    }
    var attempt = 0
    while (attempt < QP_PSD_GERSHGORIN_MAX_ATTEMPTS) {
        attempt++
        if (!(delta > 0.0) || !delta.isFinite() || delta >= QP_PSD_MAX_SHIFT_RATIO * infNorm) break
        val rowShifts = DoubleArray(k) { i ->
            val e = extraRowErrors?.get(i) ?: 0.0
            if (e > 0.0) (e + delta).nextUp() else delta
        }
        if (rowShifts.any { !it.isFinite() || it >= QP_PSD_MAX_SHIFT_RATIO * infNorm }) break
        val shifted = Array(k) { i ->
            // Round shifted diagonal downward so the true mathematical difference `matrix[i][i] - shifted[i][i]`
            // is guaranteed >= rowShifts[i] even with binary64 subtraction rounding.
            DoubleArray(k) { j -> if (i == j) (matrix[i][i] - rowShifts[i]).nextDown() else matrix[i][j] }
        }
        val shiftedRes = runRawPivotedLdlt(shifted, infNorm, stop)
        if (shiftedRes !is PsdBlockResult.PositiveSemidefinite) break
        var certified = true
        for (i in 0 until k) {
            if (shiftedRes.rowResidualSums[i] > delta) {
                certified = false
                break
            }
        }
        if (certified) {
            return PsdBlockResult.PositiveSemidefinite(
                factors = shiftedRes.factors,
                pivots = shiftedRes.pivots,
                pivotIndices = shiftedRes.pivotIndices,
                rowResidualSums = DoubleArray(k),
                residualInfNorm = 0.0,
                gershgorinCertifiedPsd = true,
                sourceErrorsAbsorbed = true,
            )
        }
        val nextDelta = (QP_PSD_GERSHGORIN_SHIFT_FACTOR * maxOf(delta, shiftedRes.residualInfNorm)).nextUp()
        if (nextDelta <= delta) break
        delta = nextDelta
    }
    return if (!hasExtra) raw else PsdBlockResult.PositiveSemidefinite(
        raw.factors, raw.pivots, raw.pivotIndices, raw.rowResidualSums, raw.residualInfNorm,
        raw.gershgorinCertifiedPsd, sourceErrorsAbsorbed = false,
    )
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun runRawPivotedLdlt(
    matrix: Array<DoubleArray>,
    infNorm: Double,
    stop: ExecutionControl,
): PsdBlockResult {
    val k = matrix.size
    val negTol = QP_PSD_NEGATIVE_PIVOT_TOL * infNorm
    val zeroTol = QP_PSD_ZERO_PIVOT_TOL * infNorm
    val work = Array(k) { i -> matrix[i].copyOf() }
    val perm = IntArray(k) { it }
    val factors = ArrayList<DoubleArray>(k)
    val pivots = DoubleArray(k)
    var rank = 0

    for (p in 0 until k) {
        if (stop.stoppedAfter((k - p).toLong())) return PsdBlockResult.Stopped
        var bestIdx = p
        var bestDiag = work[p][p]
        var minDiag = bestDiag
        for (j in p + 1 until k) {
            val d = work[j][j]
            if (d > bestDiag) {
                bestDiag = d
                bestIdx = j
            }
            if (d < minDiag) minDiag = d
        }
        if (!bestDiag.isFinite() || !minDiag.isFinite() || minDiag < -negTol) {
            return PsdBlockResult.Indefinite
        }
        if (bestDiag <= zeroTol) {
            for (i in p until k) {
                for (j in i until k) {
                    if (abs(work[i][j]) > zeroTol) return PsdBlockResult.Indefinite
                }
            }
            break
        }
        if (bestIdx != p) {
            val tmpP = perm[p]
            perm[p] = perm[bestIdx]
            perm[bestIdx] = tmpP
            val tmpRow = work[p]
            work[p] = work[bestIdx]
            work[bestIdx] = tmpRow
            for (i in 0 until k) {
                val tmp = work[i][p]
                work[i][p] = work[i][bestIdx]
                work[i][bestIdx] = tmp
            }
        }
        val d = work[p][p]
        if (!(d > 0.0) || !d.isFinite()) return PsdBlockResult.Indefinite
        val colOrig = DoubleArray(k)
        colOrig[perm[p]] = 1.0
        val colPerm = DoubleArray(k - p)
        colPerm[0] = 1.0
        for (i in p + 1 until k) {
            val v = work[i][p] / d
            if (!v.isFinite()) return PsdBlockResult.Indefinite
            colPerm[i - p] = v
            colOrig[perm[i]] = v
        }
        for (i in p + 1 until k) {
            val li = colPerm[i - p]
            val dli = d * li
            for (j in i until k) {
                val updated = work[i][j] - dli * colPerm[j - p]
                work[i][j] = updated
                work[j][i] = updated
            }
        }
        factors.add(colOrig)
        pivots[rank] = d
        rank++
    }

    val usedPivots = pivots.copyOf(rank)
    val usedFactors = factors.toTypedArray()
    val rowResidualSums = DoubleArray(k)
    var residualInfNorm = 0.0
    var allZero = true
    for (i in 0 until k) {
        if (stop.stoppedAfter(k.toLong())) return PsdBlockResult.Stopped
        var rowSum = 0.0
        for (j in 0 until k) {
            var recon = 0.0
            var reconMag = abs(matrix[i][j])
            var anyUnderflow = false
            for (p in 0 until rank) {
                val dp = usedPivots[p]
                val li = usedFactors[p][i]
                val lj = usedFactors[p][j]
                if (li == 0.0 || lj == 0.0) continue
                val term = dp * li * lj
                if (abs(term) < MIN_NORMAL) anyUnderflow = true
                recon += term
                reconMag += abs(term)
            }
            val diff = abs(matrix[i][j] - recon)
            val underflowSlack = if (anyUnderflow) MIN_NORMAL else 0.0
            // Include binary64 evaluation rounding and underflow bounds for `A[i][j] - sum d_p l_p[i] l_p[j]`.
            val errBound = if (!anyUnderflow && diff == 0.0 &&
                isExactBinary64Sum(matrix[i][j], usedPivots, usedFactors, i, j)
            ) {
                0.0
            } else {
                ((diff + (rank + 2) * UNIT_ROUNDOFF * reconMag).nextUp() + underflowSlack).nextUp()
            }
            if (errBound > 0.0) {
                allZero = false
                rowSum = (rowSum + errBound).nextUp()
            }
        }
        rowResidualSums[i] = rowSum
        if (rowSum > residualInfNorm) residualInfNorm = rowSum
    }
    return PsdBlockResult.PositiveSemidefinite(
        factors = usedFactors,
        pivots = usedPivots,
        pivotIndices = perm.copyOf(rank),
        rowResidualSums = rowResidualSums,
        residualInfNorm = residualInfNorm,
        gershgorinCertifiedPsd = allZero,
    )
}

private fun isExactBinary64Sum(
    target: Double,
    pivots: DoubleArray,
    factors: Array<DoubleArray>,
    i: Int,
    j: Int,
): Boolean {
    // TwoSum / exact-product check: every term d_p * l_p[i] * l_p[j] and running sum must have zero rounding error.
    var sum = 0.0
    for (p in pivots.indices) {
        val d = pivots[p]
        val li = factors[p][i]
        val lj = factors[p][j]
        if (li == 0.0 || lj == 0.0) continue
        val prod1 = d * li
        if (!exactProductCheck(d, li, prod1)) return false
        val term = prod1 * lj
        if (!exactProductCheck(prod1, lj, term)) return false
        val next = sum + term
        // Knuth TwoSum error term: zero iff sum + term is exact in binary64.
        val v = next - sum
        val err = (sum - (next - v)) + (term - v)
        if (err != 0.0) return false
        sum = next
    }
    return sum == target
}

internal fun exactProductCheck(a: Double, b: Double, p: Double): Boolean {
    if (!p.isFinite()) return false
    if (a == 0.0 || b == 0.0) return p == 0.0
    val aa = abs(a)
    val ab = abs(b)
    val ap = abs(p)
    if (aa < DEKKER_MIN_NORMAL || aa > DEKKER_MAX_NORMAL ||
        ab < DEKKER_MIN_NORMAL || ab > DEKKER_MAX_NORMAL ||
        ap < DEKKER_MIN_NORMAL || ap > DEKKER_MAX_NORMAL
    ) {
        return false
    }
    // Dekker split (27-bit halves) to verify a * b == p with zero rounding error in binary64.
    val ca = VELTKAMP_SPLIT * a
    val ah = ca - (ca - a)
    val al = a - ah
    val cb = VELTKAMP_SPLIT * b
    val bh = cb - (cb - b)
    val bl = b - bh
    if (!ca.isFinite() || !cb.isFinite()) return false
    val err = ((ah * bh - p) + ah * bl + al * bh) + al * bl
    return err == 0.0
}

internal class SymmetricEigenResult(
    val eigenvalues: DoubleArray,
    val eigenvectors: Array<DoubleArray>,
    val rowResidualSums: DoubleArray,
    val residualInfNorm: Double,
    val matrixInfNorm: Double,
)

/**
 * Cyclic Jacobi symmetric eigendecomposition `A = sum_p eigenvalues[p] * eigenvectors[p] * eigenvectors[p]^T + E`
 * in pure binary64, returning explicit outward row-sum residual bounds `rowResidualSums[i] >= sum_j |E[i][j]|`.
 */
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun symmetricEigen(
    matrix: Array<DoubleArray>,
    stop: ExecutionControl = ExecutionControl.Never,
    maxSweeps: Int = QP_EIGEN_MAX_SWEEPS,
): SymmetricEigenResult? {
    val n = matrix.size
    if (n == 0) {
        return SymmetricEigenResult(DoubleArray(0), emptyArray(), DoubleArray(0), 0.0, 0.0)
    }
    var infNorm = 0.0
    for (i in 0 until n) {
        var rowSum = 0.0
        for (j in 0 until n) {
            val v = matrix[i][j]
            if (!v.isFinite()) return null
            rowSum += abs(v)
        }
        if (rowSum > infNorm) infNorm = rowSum
    }
    if (infNorm == 0.0) {
        val eye = Array(n) { i -> DoubleArray(n) { j -> if (i == j) 1.0 else 0.0 } }
        return SymmetricEigenResult(DoubleArray(n), eye, DoubleArray(n), 0.0, 0.0)
    }
    val a = Array(n) { i -> matrix[i].copyOf() }
    val v = Array(n) { i -> DoubleArray(n) { j -> if (i == j) 1.0 else 0.0 } }
    val tol = QP_EIGEN_CONVERGENCE_TOL * infNorm

    var converged = false
    for (sweep in 0 until maxSweeps) {
        if (stop.stoppedAfter(n.toLong() * n)) return null
        var maxOff = 0.0
        for (p in 0 until n - 1) {
            for (q in p + 1 until n) {
                val apq = abs(a[p][q])
                if (apq > maxOff) maxOff = apq
            }
        }
        if (maxOff <= tol) {
            converged = true
            break
        }
        val thresh = if (sweep < 3) QP_EIGEN_INITIAL_SWEEP_THRESHOLD * maxOff else 0.0
        for (p in 0 until n - 1) {
            for (q in p + 1 until n) {
                val apq = a[p][q]
                if (abs(apq) <= thresh || abs(apq) <= tol * QP_EIGEN_SKIP_FACTOR) continue
                val app = a[p][p]
                val aqq = a[q][q]
                val tau = (aqq - app) / (2.0 * apq)
                val t = if (tau >= 0.0) {
                    1.0 / (tau + hypot(1.0, tau))
                } else {
                    -1.0 / (-tau + hypot(1.0, tau))
                }
                val c = 1.0 / hypot(1.0, t)
                val s = t * c
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for (r in 0 until n) {
                    if (r == p || r == q) continue
                    val arp = a[r][p]
                    val arq = a[r][q]
                    val nrp = c * arp - s * arq
                    val nrq = s * arp + c * arq
                    a[r][p] = nrp
                    a[p][r] = nrp
                    a[r][q] = nrq
                    a[q][r] = nrq
                }
                for (r in 0 until n) {
                    val vrp = v[r][p]
                    val vrq = v[r][q]
                    v[r][p] = c * vrp - s * vrq
                    v[r][q] = s * vrp + c * vrq
                }
            }
        }
    }
    if (!converged) return null

    val eigenvalues = DoubleArray(n) { a[it][it] }
    val eigenvectors = Array(n) { p -> DoubleArray(n) { i -> v[i][p] } }
    val rowResidualSums = DoubleArray(n)
    var residualInfNorm = 0.0
    for (i in 0 until n) {
        if (stop.stoppedAfter(n.toLong())) return null
        var rowSum = 0.0
        for (j in 0 until n) {
            var recon = 0.0
            var mag = abs(matrix[i][j])
            for (p in 0 until n) {
                val term = eigenvalues[p] * eigenvectors[p][i] * eigenvectors[p][j]
                recon += term
                mag += abs(term)
            }
            val err = (abs(matrix[i][j] - recon) + (n + 2) * UNIT_ROUNDOFF * mag).nextUp()
            rowSum = (rowSum + err).nextUp()
        }
        rowResidualSums[i] = rowSum
        if (rowSum > residualInfNorm) residualInfNorm = rowSum
    }
    return SymmetricEigenResult(eigenvalues, eigenvectors, rowResidualSums, residualInfNorm, infNorm)
}

/**
 * Concise sparse symmetric quasi-definite LDL^T solver (Davis 2005; Vanderbei 1995) with static symbolic
 * analysis, optional greedy minimum-degree ordering, dynamic sign-aware pivot regularization, and
 * iterative refinement. Reused across all IPM iterations with zero per-iteration allocations.
 */
internal class SparseSqdLdlt private constructor(
    val dimension: Int,
    private val perm: IntArray,
    private val invPerm: IntArray,
    private val pivotSignPerm: DoubleArray,
    private val ap: IntArray,
    private val ai: IntArray,
    private val parent: IntArray,
    private val lp: IntArray,
    private val li: IntArray,
    private val lx: DoubleArray,
    private val diag: DoubleArray,
    private val workY: DoubleArray,
    private val workPattern: IntArray,
    private val workFlag: IntArray,
    private val workLnz: IntArray,
    private val workB: DoubleArray,
    private val workR: DoubleArray,
    private val workStep: DoubleArray,
    private val workDx: DoubleArray,
) {
    val factorNnz: Int get() = li.size

    // Numeric values of the permuted upper-triangular KKT matrix (same sparsity pattern as ap/ai).
    private val ax: DoubleArray = DoubleArray(ai.size)

    // Primal-dual regularization shift on permuted diagonals (excluded when computing exact Newton residuals).
    private val diagRegShift: DoubleArray = DoubleArray(dimension)

    fun setPermutedEntries(
        origAp: IntArray,
        origAi: IntArray,
        origAx: DoubleArray,
        diagBarrier: DoubleArray,
        diagReg: DoubleArray,
    ) {
        ax.fill(0.0)
        // Map each original upper-triangular entry (r <= c) to permuted upper-triangular (pr <= pc).
        for (c in 0 until dimension) {
            val pc = invPerm[c]
            for (p in origAp[c] until origAp[c + 1]) {
                val r = origAi[p]
                val pr = invPerm[r]
                val v = origAx[p]
                val targetCol = if (pr <= pc) pc else pr
                val targetRow = if (pr <= pc) pr else pc
                val pos = binarySearch(ai, ap[targetCol], ap[targetCol + 1], targetRow)
                if (pos >= 0) ax[pos] += v
            }
        }
        for (c in 0 until dimension) {
            val pc = invPerm[c]
            val add = diagBarrier[c] + diagReg[c]
            diagRegShift[pc] = diagReg[c]
            if (add != 0.0) {
                val pos = binarySearch(ai, ap[pc], ap[pc + 1], pc)
                if (pos >= 0) ax[pos] += add
            }
        }
    }

    @Suppress("NestedBlockDepth")
    fun factorNumeric(stop: ExecutionControl): Boolean {
        val n = dimension
        val y = workY
        val pattern = workPattern
        val flag = workFlag
        val lnzCur = workLnz
        flag.fill(-1)
        for (k in 0 until n) {
            if ((k and 63) == 0 && stop.stoppedAfter(64L)) return false
            y[k] = 0.0
            var top = n
            flag[k] = k
            lnzCur[k] = 0
            for (p in ap[k] until ap[k + 1]) {
                var i = ai[p]
                if (i <= k) {
                    y[i] += ax[p]
                    var len = 0
                    while (flag[i] != k) {
                        pattern[len++] = i
                        flag[i] = k
                        i = parent[i]
                    }
                    while (len > 0) pattern[--top] = pattern[--len]
                }
            }
            var d = y[k]
            y[k] = 0.0
            while (top < n) {
                val i = pattern[top++]
                val yi = y[i]
                y[i] = 0.0
                val p2 = lp[i] + lnzCur[i]
                val di = diag[i]
                val lki = yi / di
                for (p in lp[i] until p2) {
                    y[li[p]] -= lx[p] * yi
                }
                d -= lki * yi
                li[p2] = k
                lx[p2] = lki
                lnzCur[i] = lnzCur[i] + 1
            }
            val sign = pivotSignPerm[k]
            if (!d.isFinite() || sign * d < QP_IPM_DYNAMIC_PIVOT_FLOOR) {
                d = sign * QP_IPM_DYNAMIC_PIVOT_REG
            }
            diag[k] = d
        }
        return true
    }

    private fun solvePermuted(rhsPerm: DoubleArray) {
        val n = dimension
        for (j in 0 until n) {
            val zj = rhsPerm[j]
            if (zj == 0.0) continue
            for (p in lp[j] until lp[j + 1]) {
                rhsPerm[li[p]] -= lx[p] * zj
            }
        }
        for (j in 0 until n) {
            rhsPerm[j] /= diag[j]
        }
        for (j in n - 1 downTo 0) {
            var zj = rhsPerm[j]
            for (p in lp[j] until lp[j + 1]) {
                zj -= lx[p] * rhsPerm[li[p]]
            }
            rhsPerm[j] = zj
        }
    }

    private fun residualPermuted(xPerm: DoubleArray, rhsPerm: DoubleArray, outRes: DoubleArray): Double {
        val n = dimension
        for (i in 0 until n) outRes[i] = rhsPerm[i]
        for (c in 0 until n) {
            val xc = xPerm[c]
            for (p in ap[c] until ap[c + 1]) {
                val r = ai[p]
                val v = if (r == c) ax[p] - diagRegShift[c] else ax[p]
                outRes[r] -= v * xc
                if (r != c) outRes[c] -= v * xPerm[r]
            }
        }
        var maxAbs = 0.0
        for (i in 0 until n) {
            val a = abs(outRes[i])
            if (a > maxAbs) maxAbs = a
        }
        return maxAbs
    }

    fun solve(rhs: DoubleArray, out: DoubleArray, refineSteps: Int = QP_IPM_MAX_REFINEMENT_STEPS): Boolean {
        val n = dimension
        for (k in 0 until n) workB[k] = rhs[perm[k]]
        for (k in 0 until n) workDx[k] = workB[k]
        solvePermuted(workDx)
        if (workDx.any { !it.isFinite() }) return false

        if (refineSteps > 0) {
            var prevRes = residualPermuted(workDx, workB, workR)
            var step = 0
            while (step < refineSteps && prevRes > QP_LDL_REFINEMENT_STOP_RESIDUAL) {
                for (k in 0 until n) workStep[k] = workR[k]
                solvePermuted(workStep)
                if (workStep.any { !it.isFinite() }) break
                for (k in 0 until n) workDx[k] += workStep[k]
                val nextRes = residualPermuted(workDx, workB, workR)
                if (!nextRes.isFinite() || nextRes >= QP_LDL_REFINEMENT_REQUIRED_DECREASE * prevRes) {
                    if (!nextRes.isFinite() || nextRes >= prevRes) {
                        for (k in 0 until n) workDx[k] -= workStep[k]
                    }
                    break
                }
                prevRes = nextRes
                step++
            }
        }

        for (k in 0 until n) out[perm[k]] = workDx[k]
        return out.all { it.isFinite() }
    }

    companion object {
        @Suppress("LongMethod", "NestedBlockDepth", "ReturnCount")
        fun analyze(
            dimension: Int,
            origAp: IntArray,
            origAi: IntArray,
            pivotSign: DoubleArray,
            stop: ExecutionControl,
            maxFactorNnz: Int = QP_IPM_MAX_FACTOR_NNZ,
        ): SparseSqdLdlt? {
            if (dimension <= 0) return null
            val perm = if (dimension <= QP_LDL_MIN_DEGREE_THRESHOLD) {
                IntArray(dimension) { it }
            } else {
                computeMinDegreeOrder(dimension, origAp, origAi, stop) ?: return null
            }
            val invPerm = IntArray(dimension)
            for (k in 0 until dimension) invPerm[perm[k]] = k
            val pivotSignPerm = DoubleArray(dimension) { pivotSign[perm[it]] }

            // Build permuted upper-triangular CSC pattern (always includes every diagonal entry).
            val colSets = Array(dimension) { IntArrayList() }
            for (k in 0 until dimension) colSets[k].add(k)
            for (c in 0 until dimension) {
                val pc = invPerm[c]
                for (p in origAp[c] until origAp[c + 1]) {
                    val r = origAi[p]
                    if (r == c) continue
                    val pr = invPerm[r]
                    if (pr < pc) colSets[pc].add(pr) else colSets[pr].add(pc)
                }
            }
            val ap = IntArray(dimension + 1)
            for (k in 0 until dimension) {
                val list = colSets[k]
                val sorted = list.toIntArray()
                sorted.sort()
                var unique = 0
                for (i in sorted.indices) {
                    if (i == 0 || sorted[i] != sorted[i - 1]) sorted[unique++] = sorted[i]
                }
                colSets[k].clear()
                for (i in 0 until unique) colSets[k].add(sorted[i])
                ap[k + 1] = ap[k] + unique
            }
            val ai = IntArray(ap[dimension])
            for (k in 0 until dimension) {
                val list = colSets[k]
                val base = ap[k]
                for (i in 0 until list.size) ai[base + i] = list[i]
            }

            // Davis symbolic elimination tree + column counts.
            val parent = IntArray(dimension) { -1 }
            val lnz = IntArray(dimension)
            val flag = IntArray(dimension) { -1 }
            for (k in 0 until dimension) {
                if ((k and 63) == 0 && stop.stoppedAfter(64L)) return null
                flag[k] = k
                for (p in ap[k] until ap[k + 1]) {
                    var i = ai[p]
                    if (i < k) {
                        while (flag[i] != k) {
                            if (parent[i] == -1) parent[i] = k
                            lnz[i]++
                            flag[i] = k
                            i = parent[i]
                        }
                    }
                }
            }
            var totalLnz = 0L
            val lp = IntArray(dimension + 1)
            for (k in 0 until dimension) {
                totalLnz += lnz[k]
                if (totalLnz > maxFactorNnz) return null
                lp[k + 1] = totalLnz.toInt()
            }
            val factorSize = totalLnz.toInt()
            return SparseSqdLdlt(
                dimension = dimension,
                perm = perm,
                invPerm = invPerm,
                pivotSignPerm = pivotSignPerm,
                ap = ap,
                ai = ai,
                parent = parent,
                lp = lp,
                li = IntArray(factorSize),
                lx = DoubleArray(factorSize),
                diag = DoubleArray(dimension),
                workY = DoubleArray(dimension),
                workPattern = IntArray(dimension),
                workFlag = IntArray(dimension),
                workLnz = IntArray(dimension),
                workB = DoubleArray(dimension),
                workR = DoubleArray(dimension),
                workStep = DoubleArray(dimension),
                workDx = DoubleArray(dimension),
            )
        }

        // Static minimum-degree ordering over the initial symmetric adjacency graph (O(n log n) proxy without
        // dynamic clique absorption, fast and deterministic with zero allocation spikes).
        private fun computeMinDegreeOrder(
            n: Int,
            origAp: IntArray,
            origAi: IntArray,
            stop: ExecutionControl,
        ): IntArray? {
            val deg = IntArray(n)
            for (c in 0 until n) {
                for (p in origAp[c] until origAp[c + 1]) {
                    val r = origAi[p]
                    if (r != c) {
                        deg[r]++
                        deg[c]++
                    }
                }
            }
            val adj = Array(n) { IntArrayList(deg[it]) }
            for (c in 0 until n) {
                for (p in origAp[c] until origAp[c + 1]) {
                    val r = origAi[p]
                    if (r != c) {
                        adj[r].add(c)
                        adj[c].add(r)
                    }
                }
            }
            val eliminated = BooleanArray(n)
            val perm = IntArray(n)
            val remDeg = deg.copyOf()
            for (step in 0 until n) {
                if ((step and 63) == 0 && stop.stoppedAfter(64L)) return null
                var best = -1
                var bestDeg = Int.MAX_VALUE
                for (v in 0 until n) {
                    if (!eliminated[v] && remDeg[v] < bestDeg) {
                        bestDeg = remDeg[v]
                        best = v
                        if (bestDeg <= 1) break
                    }
                }
                eliminated[best] = true
                perm[step] = best
                val nbrs = adj[best]
                for (i in 0 until nbrs.size) {
                    val u = nbrs[i]
                    if (!eliminated[u] && remDeg[u] > 0) remDeg[u]--
                }
            }
            return perm
        }

        private fun binarySearch(arr: IntArray, from: Int, to: Int, target: Int): Int {
            var lo = from
            var hi = to - 1
            while (lo <= hi) {
                val mid = (lo + hi) ushr 1
                val v = arr[mid]
                when {
                    v < target -> lo = mid + 1
                    v > target -> hi = mid - 1
                    else -> return mid
                }
            }
            return -1
        }
    }
}
