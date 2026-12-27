package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round

internal class NumericalQpLinearRow(
    val columns: IntArray,
    val coefficients: DoubleArray,
    val lower: Double,
    val upper: Double,
    val rowSlack: Double = 0.0,
    val coeffSourceErr: DoubleArray? = null,
)

/**
 * Numerical continuous quadratic program:
 * `min 0.5 * x^T H x + c^T x + constant` subject to `rows` (`lower <= a^T x <= upper`) and `varLower <= x <= varUpper`.
 */
internal class NumericalQpProblem(
    val numVars: Int,
    val hessian: SparseSymmetricMatrix,
    val linearCosts: DoubleArray,
    val constant: Double,
    val varLower: DoubleArray,
    val varUpper: DoubleArray,
    val rows: List<NumericalQpLinearRow>,
    val hessianSourceErr: DoubleArray? = null,
    val linearCostSourceErr: DoubleArray? = null,
    val constantSourceErr: Double = 0.0,
)

internal class NumericalQpPsdDecomposition(
    val components: List<IntArray>,
    val blocks: List<PsdBlockResult.PositiveSemidefinite>,
    val allGershgorinCertified: Boolean,
)

internal sealed interface NumericalQpPsdCheck {
    data object Indefinite : NumericalQpPsdCheck
    data object Declined : NumericalQpPsdCheck
    class Convex(val decomposition: NumericalQpPsdDecomposition) : NumericalQpPsdCheck
}

internal class NumericalQpSolution(
    val primal: DoubleArray,
    val rowDuals: DoubleArray,
    val primalObjective: Double,
    val certifiedDualBound: Double?,
    val iterations: Int,
    val converged: Boolean,
)

/**
 * Pure binary64 convexity detector and Mehrotra predictor-corrector primal-dual interior-point solver for
 * continuous convex QPs (`min 0.5 * x^T H x + c^T x + d` s.t. `l_r <= A x <= u_r`, `l_x <= x <= u_x`).
 *
 * Handles free variables, boxed variables, equalities, ranged inequalities, and singular PSD Hessians
 * without splitting free variables or invoking exact arithmetic. Dual lower bounds are certified in pure
 * binary64 via rank-1 supporting hyperplanes `0.5 * d_p (l_p^T x)^2 >= d_p alpha_p (l_p^T x) - 0.5 d_p alpha_p^2`
 * combined with outward-rounded Lagrangian duality.
 */
@Suppress("TooManyFunctions", "LargeClass")
internal object NumericalConvexQpSolver {

    @Suppress("NestedBlockDepth", "ReturnCount")
    fun checkConvexity(
        hessian: SparseSymmetricMatrix,
        stop: ExecutionControl = ExecutionControl.Never,
        maxComponentDim: Int = QP_MAX_DENSE_COMPONENT_DIM,
        hessianSourceErr: DoubleArray? = null,
    ): NumericalQpPsdCheck {
        val components = hessian.connectedComponents(stop) ?: return NumericalQpPsdCheck.Declined
        val blocks = ArrayList<PsdBlockResult.PositiveSemidefinite>(components.size)
        val globalToLocal = IntArray(hessian.dimension) { -1 }
        val coalesceErr = hessian.coalesceRowErrors
        var allCertified = true
        for (comp in components) {
            if (stop()) return NumericalQpPsdCheck.Declined
            if (comp.size > maxComponentDim) return NumericalQpPsdCheck.Declined
            val dense = hessian.extractDenseBlock(comp, globalToLocal)
            var extraErr: DoubleArray? = null
            if (hessianSourceErr != null || coalesceErr != null) {
                var anyErr = false
                val arr = DoubleArray(comp.size) { local ->
                    val col = comp[local]
                    val sErr = hessianSourceErr?.get(col) ?: 0.0
                    val cErr = coalesceErr?.get(col) ?: 0.0
                    val sum = when {
                        sErr == 0.0 -> cErr
                        cErr == 0.0 -> sErr
                        else -> (sErr + cErr).nextUp()
                    }
                    if (!sum.isFinite() || sum > 0.0) anyErr = true
                    sum
                }
                if (anyErr) extraErr = arr
            }
            when (val psd = pivotedLdltPsd(dense, stop, allowGershgorinShift = true, extraRowErrors = extraErr)) {
                PsdBlockResult.Indefinite -> return NumericalQpPsdCheck.Indefinite
                PsdBlockResult.Stopped -> return NumericalQpPsdCheck.Declined
                is PsdBlockResult.PositiveSemidefinite -> {
                    if (!psd.gershgorinCertifiedPsd || !psd.sourceErrorsAbsorbed) allCertified = false
                    blocks.add(psd)
                }
            }
        }
        return NumericalQpPsdCheck.Convex(NumericalQpPsdDecomposition(components, blocks, allCertified))
    }

    private class IpmRawSolution(
        val primal: DoubleArray,
        val rowDuals: DoubleArray,
        val iterations: Int,
        val converged: Boolean,
    )

    fun solve(
        problem: NumericalQpProblem,
        psd: NumericalQpPsdDecomposition,
        feasibilityTolerance: Double = 1e-6,
        stop: ExecutionControl = ExecutionControl.Never,
    ): NumericalQpSolution? {
        val (eqProblem, rowScales, _) = equilibrateRowsPowerOfTwo(problem, null)
        val raw = solveIpm(eqProblem, feasibilityTolerance, stop) ?: return null
        val obj = evaluateObjective(problem, raw.primal)
        val dualBound = certifyDualBoundInternal(eqProblem, psd, raw.primal, raw.rowDuals, stop)
        val unscaledDuals = DoubleArray(raw.rowDuals.size) { i -> raw.rowDuals[i] / rowScales[i] }
        return NumericalQpSolution(raw.primal, unscaledDuals, obj, dualBound, raw.iterations, raw.converged)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun solveIpm(
        problem: NumericalQpProblem,
        feasibilityTolerance: Double,
        stop: ExecutionControl,
    ): IpmRawSolution? {
        val nOrig = problem.numVars
        if (nOrig <= 0) return null
        for (j in 0 until nOrig) {
            if (problem.varLower[j] > problem.varUpper[j]) return null
        }

        // 1. Identify fixed original variables (varLower == varUpper, finite) and free/active variables.
        val isFixed = BooleanArray(nOrig) { j ->
            problem.varLower[j].isFinite() && problem.varLower[j] == problem.varUpper[j]
        }
        val origToFree = IntArray(nOrig) { -1 }
        var nFree = 0
        for (j in 0 until nOrig) {
            if (!isFixed[j]) origToFree[j] = nFree++
        }

        // Handle all-fixed edge case directly.
        if (nFree == 0) {
            val fixedX = DoubleArray(nOrig) { problem.varLower[it] }
            return IpmRawSolution(fixedX, DoubleArray(problem.rows.size), 0, true)
        }

        // 2. Standardize rows: equalities stay equalities; inequality/ranged rows gain a bounded slack variable.
        val activeRowIndices = IntArrayList()
        val rowSlackVar = IntArray(problem.rows.size) { -1 }
        val slackLower = ArrayList<Double>()
        val slackUpper = ArrayList<Double>()
        for (i in problem.rows.indices) {
            val row = problem.rows[i]
            if (!row.lower.isFinite() && !row.upper.isFinite()) continue
            if (row.lower > row.upper) return null
            if (row.lower.isFinite() && row.lower == row.upper) {
                activeRowIndices.add(i)
            } else {
                rowSlackVar[i] = nFree + slackLower.size
                slackLower.add(row.lower)
                slackUpper.add(row.upper)
                activeRowIndices.add(i)
            }
        }
        val nTotal = nFree + slackLower.size
        val mTotal = activeRowIndices.size
        val kktDim = nTotal + mTotal
        if (kktDim > QP_IPM_MAX_KKT_DIM) return null

        // 3. Assemble reduced linear cost c_red (absorbing fixed variables via H_{free,fixed} * x_fixed),
        //    reduced bounds, equality matrix A, and RHS b.
        val cRed = DoubleArray(nTotal)
        val lo = DoubleArray(nTotal)
        val hi = DoubleArray(nTotal)
        for (j in 0 until nOrig) {
            val f = origToFree[j]
            if (f >= 0) {
                cRed[f] = problem.linearCosts[j]
                lo[f] = problem.varLower[j]
                hi[f] = problem.varUpper[j]
            }
        }
        for (s in slackLower.indices) {
            lo[nFree + s] = slackLower[s]
            hi[nFree + s] = slackUpper[s]
        }

        // Extract reduced upper-triangular Hessian H_red on free variables and shift cRed by H * x_fixed.
        val hRows = IntArrayList()
        val hCols = IntArrayList()
        val hVals = ArrayList<Double>()
        val hess = problem.hessian
        for (k in 0 until hess.nnzUpper) {
            val r = hess.rowIndices[k]
            val c = hess.colIndices[k]
            val v = hess.values[k]
            if (v == 0.0) continue
            val fr = origToFree[r]
            val fc = origToFree[c]
            when {
                fr >= 0 && fc >= 0 -> {
                    val a = min(fr, fc)
                    val b = max(fr, fc)
                    hRows.add(a)
                    hCols.add(b)
                    hVals.add(v)
                }
                fr >= 0 && isFixed[c] -> cRed[fr] += v * problem.varLower[c]
                fc >= 0 && isFixed[r] -> cRed[fc] += v * problem.varLower[r]
            }
        }

        // Build row-wise A and rhs b for active equality rows.
        val rowCols = Array(mTotal) { IntArray(0) }
        val rowVals = Array(mTotal) { DoubleArray(0) }
        val bRhs = DoubleArray(mTotal)
        val colToRows = Array(nTotal) { IntArrayList() }
        val colToRowVals = Array(nTotal) { ArrayList<Double>() }
        for (rPos in 0 until mTotal) {
            val origRowIdx = activeRowIndices[rPos]
            val row = problem.rows[origRowIdx]
            val slack = rowSlackVar[origRowIdx]
            var rhs = if (slack < 0) row.lower else 0.0
            val cList = IntArrayList()
            val vList = ArrayList<Double>()
            for (k in row.columns.indices) {
                val origCol = row.columns[k]
                val coeff = row.coefficients[k]
                if (coeff == 0.0) continue
                val f = origToFree[origCol]
                if (f >= 0) {
                    cList.add(f)
                    vList.add(coeff)
                    colToRows[f].add(rPos)
                    colToRowVals[f].add(coeff)
                } else {
                    rhs -= coeff * problem.varLower[origCol]
                }
            }
            if (slack >= 0) {
                cList.add(slack)
                vList.add(-1.0)
                colToRows[slack].add(rPos)
                colToRowVals[slack].add(-1.0)
            }
            val rc = cList.toIntArray()
            val rv = DoubleArray(vList.size) { vList[it] }
            rowCols[rPos] = rc
            rowVals[rPos] = rv
            bRhs[rPos] = rhs
        }

        // 4. Assemble static upper-triangular KKT matrix pattern:
        //    [ -(H_red)  A^T ]
        //    [    A       0  ]
        //    (barrier -Theta and regularization -delta_p / +delta_d are supplied per iteration).
        val kktColRows = Array(kktDim) { IntArrayList() }
        val kktColVals = Array(kktDim) { ArrayList<Double>() }
        for (k in 0 until kktDim) {
            kktColRows[k].add(k)
            kktColVals[k].add(0.0)
        }
        for (k in 0 until hRows.size) {
            val r = hRows[k]
            val c = hCols[k]
            val v = -hVals[k]
            kktColRows[c].add(r)
            kktColVals[c].add(v)
        }
        for (rPos in 0 until mTotal) {
            val dualCol = nTotal + rPos
            val rc = rowCols[rPos]
            val rv = rowVals[rPos]
            for (k in rc.indices) {
                kktColRows[dualCol].add(rc[k])
                kktColVals[dualCol].add(rv[k])
            }
        }

        val origAp = IntArray(kktDim + 1)
        val coalescedRows = Array(kktDim) { IntArray(0) }
        val coalescedVals = Array(kktDim) { DoubleArray(0) }
        val colAccum = MutableIntDoubleMap()
        for (c in 0 until kktDim) {
            colAccum.clear()
            val rs = kktColRows[c]
            val vs = kktColVals[c]
            for (k in 0 until rs.size) {
                val r = rs[k]
                colAccum.put(r, colAccum.getOrDefault(r, 0.0) + vs[k])
            }
            val sortedR = IntArray(colAccum.size)
            var out = 0
            colAccum.forEach { r, _ -> sortedR[out++] = r }
            sortedR.sort()
            val sortedV = DoubleArray(sortedR.size) { colAccum.getOrDefault(sortedR[it], 0.0) }
            coalescedRows[c] = sortedR
            coalescedVals[c] = sortedV
            origAp[c + 1] = origAp[c] + sortedR.size
        }
        val origAi = IntArray(origAp[kktDim])
        val origAx = DoubleArray(origAp[kktDim])
        for (c in 0 until kktDim) {
            val base = origAp[c]
            val cr = coalescedRows[c]
            val cv = coalescedVals[c]
            for (k in cr.indices) {
                origAi[base + k] = cr[k]
                origAx[base + k] = cv[k]
            }
        }
        val pivotSign = DoubleArray(kktDim) { if (it < nTotal) -1.0 else 1.0 }
        val ldl = SparseSqdLdlt.analyze(kktDim, origAp, origAi, pivotSign, stop) ?: return null

        // Bounds classification.
        val hasLo = BooleanArray(nTotal) { lo[it].isFinite() }
        val hasHi = BooleanArray(nTotal) { hi[it].isFinite() }
        var numBounds = 0
        for (j in 0 until nTotal) {
            if (hasLo[j]) numBounds++
            if (hasHi[j]) numBounds++
        }

        val diagBarrier = DoubleArray(kktDim)
        val diagReg = DoubleArray(kktDim) { if (it < nTotal) -QP_IPM_PRIMAL_REG else QP_IPM_DUAL_REG }
        val rhsVec = DoubleArray(kktDim)
        val solVec = DoubleArray(kktDim)

        // 5. Fast 1-step direct KKT path when there are NO inequality/box bounds (e.g. HS52, HS51, GENHS28).
        if (numBounds == 0) {
            ldl.setPermutedEntries(origAp, origAi, origAx, diagBarrier, diagReg)
            if (!ldl.factorNumeric(stop)) return null
            for (j in 0 until nTotal) rhsVec[j] = cRed[j]
            for (rPos in 0 until mTotal) rhsVec[nTotal + rPos] = bRhs[rPos]
            if (!ldl.solve(rhsVec, solVec)) return null
            val fullX = reconstructFullPrimal(nOrig, origToFree, problem.varLower, solVec)
            val fullY = reconstructFullRowDuals(problem.rows.size, activeRowIndices, solVec, nTotal)
            val hx = DoubleArray(nTotal)
            multiplyReducedHessian(hRows, hCols, hVals, solVec, hx)
            val (pRes, dRes) = kktResiduals(
                nTotal, mTotal, hx, cRed, rowCols, rowVals, bRhs, colToRows, colToRowVals,
                solVec, DoubleArray(mTotal) { solVec[nTotal + it] },
                DoubleArray(nTotal), DoubleArray(nTotal),
            )
            val eqTol = max(QP_IPM_DEFAULT_TOL, feasibilityTolerance * QP_IPM_EQUALITY_STOP_RATIO)
            val converged = pRes <= eqTol && dRes <= eqTol
            return IpmRawSolution(fullX, fullY, iterations = 1, converged = converged)
        }

        // 6. General Mehrotra Predictor-Corrector Primal-Dual IPM.
        val x = DoubleArray(nTotal)
        val y = DoubleArray(mTotal)
        val sL = DoubleArray(nTotal)
        val sU = DoubleArray(nTotal)
        val zL = DoubleArray(nTotal)
        val zU = DoubleArray(nTotal)

        // Initial point from KKT solve with unit barrier diagonal Theta = I.
        for (j in 0 until nTotal) {
            diagBarrier[j] = if (hasLo[j] || hasHi[j]) -1.0 else 0.0
            rhsVec[j] = cRed[j]
        }
        for (rPos in 0 until mTotal) rhsVec[nTotal + rPos] = bRhs[rPos]
        ldl.setPermutedEntries(origAp, origAi, origAx, diagBarrier, diagReg)
        if (!ldl.factorNumeric(stop)) return null
        if (ldl.solve(rhsVec, solVec, refineSteps = 1)) {
            for (j in 0 until nTotal) x[j] = solVec[j]
            for (rPos in 0 until mTotal) y[rPos] = solVec[nTotal + rPos]
        }
        for (j in 0 until nTotal) {
            if (hasLo[j] && hasHi[j]) {
                val half = 0.5 * hi[j] - 0.5 * lo[j]
                val mid = 0.5 * lo[j] + 0.5 * hi[j]
                if (!half.isFinite() || !mid.isFinite() || half < 0.0) return null
                val inset = QP_IPM_INIT_BOX_FRACTION * half
                val loInner = lo[j] + inset
                val hiInner = hi[j] - inset
                x[j] = if (x[j].isFinite() && loInner.isFinite() && hiInner.isFinite() && loInner <= hiInner) {
                    x[j].coerceIn(loInner, hiInner)
                } else {
                    mid
                }
                val boxSlackFloor = QP_IPM_INIT_SHIFT_FLOOR * QP_IPM_INIT_BOX_SLACK_SCALE
                sL[j] = max(boxSlackFloor, x[j] - lo[j])
                sU[j] = max(boxSlackFloor, hi[j] - x[j])
                zL[j] = QP_IPM_INIT_SHIFT_FLOOR
                zU[j] = QP_IPM_INIT_SHIFT_FLOOR
            } else if (hasLo[j]) {
                if (!x[j].isFinite() || x[j] < lo[j] + QP_IPM_INIT_SHIFT_FLOOR) {
                    x[j] = lo[j] + QP_IPM_INIT_SHIFT_FLOOR
                }
                sL[j] = max(QP_IPM_INIT_SHIFT_FLOOR, x[j] - lo[j])
                zL[j] = QP_IPM_INIT_SHIFT_FLOOR
            } else if (hasHi[j]) {
                if (!x[j].isFinite() || x[j] > hi[j] - QP_IPM_INIT_SHIFT_FLOOR) {
                    x[j] = hi[j] - QP_IPM_INIT_SHIFT_FLOOR
                }
                sU[j] = max(QP_IPM_INIT_SHIFT_FLOOR, hi[j] - x[j])
                zU[j] = QP_IPM_INIT_SHIFT_FLOOR
            }
        }

        val hx = DoubleArray(nTotal)
        val rd = DoubleArray(nTotal)
        val rp = DoubleArray(mTotal)
        val rsL = DoubleArray(nTotal)
        val rsU = DoubleArray(nTotal)
        val dsLAff = DoubleArray(nTotal)
        val dsUAff = DoubleArray(nTotal)
        val dzLAff = DoubleArray(nTotal)
        val dzUAff = DoubleArray(nTotal)
        val dsL = DoubleArray(nTotal)
        val dsU = DoubleArray(nTotal)
        val dzL = DoubleArray(nTotal)
        val dzU = DoubleArray(nTotal)

        var cNorm = 1.0
        for (j in 0 until nTotal) cNorm = max(cNorm, abs(cRed[j]))
        var bNorm = 1.0
        for (r in 0 until mTotal) bNorm = max(bNorm, abs(bRhs[r]))
        for (j in 0 until nTotal) {
            if (hasLo[j]) bNorm = max(bNorm, abs(lo[j]))
            if (hasHi[j]) bNorm = max(bNorm, abs(hi[j]))
        }
        val stopTol = min(QP_IPM_DEFAULT_TOL, feasibilityTolerance * QP_IPM_STOP_TOL_RATIO)
            .coerceAtLeast(QP_IPM_STOP_TOL_FLOOR)
        val muTightTol = min(stopTol, QP_IPM_COMPLEMENTARITY_TOL)

        var converged = false
        var looselyConverged = false
        var iters = 0
        for (iter in 0 until QP_IPM_MAX_ITERATIONS) {
            if (stop.stoppedAfter((ldl.factorNnz + kktDim).toLong())) break
            iters = iter + 1

            multiplyReducedHessian(hRows, hCols, hVals, x, hx)
            var maxRd = 0.0
            for (j in 0 until nTotal) {
                var aTy = 0.0
                val rowsJ = colToRows[j]
                val valsJ = colToRowVals[j]
                for (k in 0 until rowsJ.size) aTy += valsJ[k] * y[rowsJ[k]]
                val v = hx[j] + cRed[j] - aTy - (if (hasLo[j]) zL[j] else 0.0) + (if (hasHi[j]) zU[j] else 0.0)
                rd[j] = v
                maxRd = max(maxRd, abs(v))
            }
            var maxRp = 0.0
            for (rPos in 0 until mTotal) {
                var ax = 0.0
                val rc = rowCols[rPos]
                val rv = rowVals[rPos]
                for (k in rc.indices) ax += rv[k] * x[rc[k]]
                val v = ax - bRhs[rPos]
                rp[rPos] = v
                maxRp = max(maxRp, abs(v))
            }
            var maxBoundRes = 0.0
            var muSum = 0.0
            for (j in 0 until nTotal) {
                if (hasLo[j]) {
                    val r = x[j] - lo[j] - sL[j]
                    rsL[j] = r
                    maxBoundRes = max(maxBoundRes, abs(r))
                    muSum += sL[j] * zL[j]
                }
                if (hasHi[j]) {
                    val r = hi[j] - x[j] - sU[j]
                    rsU[j] = r
                    maxBoundRes = max(maxBoundRes, abs(r))
                    muSum += sU[j] * zU[j]
                }
            }
            val mu = muSum / numBounds
            val relP = max(maxRp, maxBoundRes) / bNorm
            val relD = maxRd / cNorm
            if (relP <= stopTol && relD <= stopTol) {
                if (mu <= stopTol * max(1.0, cNorm)) looselyConverged = true
                if (mu <= muTightTol * max(1.0, cNorm)) {
                    converged = true
                    break
                }
            }

            // Assemble barrier diagonal Theta and factorize KKT once per Mehrotra iteration.
            for (j in 0 until nTotal) {
                var theta = 0.0
                if (hasLo[j]) theta += zL[j] / max(sL[j], QP_IPM_STEP_MIN_BARRIER)
                if (hasHi[j]) theta += zU[j] / max(sU[j], QP_IPM_STEP_MIN_BARRIER)
                diagBarrier[j] = -theta
            }
            for (rPos in 0 until mTotal) diagBarrier[nTotal + rPos] = 0.0
            ldl.setPermutedEntries(origAp, origAi, origAx, diagBarrier, diagReg)
            if (!ldl.factorNumeric(stop)) break

            // Affine-scaling predictor RHS: rcL = -sL*zL, rcU = -sU*zU.
            for (j in 0 until nTotal) {
                var rhs = rd[j]
                if (hasLo[j]) rhs -= (-sL[j] * zL[j] - zL[j] * rsL[j]) / max(sL[j], QP_IPM_STEP_MIN_BARRIER)
                if (hasHi[j]) rhs += (-sU[j] * zU[j] - zU[j] * rsU[j]) / max(sU[j], QP_IPM_STEP_MIN_BARRIER)
                rhsVec[j] = rhs
            }
            for (rPos in 0 until mTotal) rhsVec[nTotal + rPos] = -rp[rPos]
            if (!ldl.solve(rhsVec, solVec)) break

            for (j in 0 until nTotal) {
                val dx = solVec[j]
                if (hasLo[j]) {
                    dsLAff[j] = dx + rsL[j]
                    dzLAff[j] = (-sL[j] * zL[j] - zL[j] * dsLAff[j]) / max(sL[j], QP_IPM_STEP_MIN_BARRIER)
                }
                if (hasHi[j]) {
                    dsUAff[j] = -dx + rsU[j]
                    dzUAff[j] = (-sU[j] * zU[j] - zU[j] * dsUAff[j]) / max(sU[j], QP_IPM_STEP_MIN_BARRIER)
                }
            }
            val alphaPAff = maxStepLength(nTotal, hasLo, hasHi, sL, dsLAff, sU, dsUAff, 1.0)
            val alphaDAff = maxStepLength(nTotal, hasLo, hasHi, zL, dzLAff, zU, dzUAff, 1.0)
            var muAffSum = 0.0
            for (j in 0 until nTotal) {
                if (hasLo[j]) {
                    muAffSum += max(0.0, sL[j] + alphaPAff * dsLAff[j]) * max(0.0, zL[j] + alphaDAff * dzLAff[j])
                }
                if (hasHi[j]) {
                    muAffSum += max(0.0, sU[j] + alphaPAff * dsUAff[j]) * max(0.0, zU[j] + alphaDAff * dzUAff[j])
                }
            }
            val muAff = muAffSum / numBounds
            val ratio = if (mu > 0.0) (muAff / mu).coerceIn(0.0, 1.0) else 0.0
            val sigma = (ratio * ratio * ratio).coerceIn(QP_IPM_MIN_CENTERING, QP_IPM_MAX_CENTERING)
            val targetMu = sigma * mu

            // Corrector + centering RHS (reusing the same LDL^T factorization).
            for (j in 0 until nTotal) {
                var rhs = rd[j]
                if (hasLo[j]) {
                    val rcL = -sL[j] * zL[j] - dsLAff[j] * dzLAff[j] + targetMu
                    rhs -= (rcL - zL[j] * rsL[j]) / max(sL[j], QP_IPM_STEP_MIN_BARRIER)
                }
                if (hasHi[j]) {
                    val rcU = -sU[j] * zU[j] - dsUAff[j] * dzUAff[j] + targetMu
                    rhs += (rcU - zU[j] * rsU[j]) / max(sU[j], QP_IPM_STEP_MIN_BARRIER)
                }
                rhsVec[j] = rhs
            }
            for (rPos in 0 until mTotal) rhsVec[nTotal + rPos] = -rp[rPos]
            if (!ldl.solve(rhsVec, solVec)) break

            for (j in 0 until nTotal) {
                val dx = solVec[j]
                if (hasLo[j]) {
                    val rcL = -sL[j] * zL[j] - dsLAff[j] * dzLAff[j] + targetMu
                    dsL[j] = dx + rsL[j]
                    dzL[j] = (rcL - zL[j] * dsL[j]) / max(sL[j], QP_IPM_STEP_MIN_BARRIER)
                }
                if (hasHi[j]) {
                    val rcU = -sU[j] * zU[j] - dsUAff[j] * dzUAff[j] + targetMu
                    dsU[j] = -dx + rsU[j]
                    dzU[j] = (rcU - zU[j] * dsU[j]) / max(sU[j], QP_IPM_STEP_MIN_BARRIER)
                }
            }
            val alphaP = maxStepLength(nTotal, hasLo, hasHi, sL, dsL, sU, dsU, QP_IPM_FRACTION_TO_BOUNDARY)
            val alphaD = maxStepLength(nTotal, hasLo, hasHi, zL, dzL, zU, dzU, QP_IPM_FRACTION_TO_BOUNDARY)
            if (alphaP <= 0.0 && alphaD <= 0.0) break

            for (j in 0 until nTotal) {
                x[j] += alphaP * solVec[j]
                if (hasLo[j]) {
                    sL[j] = max(QP_IPM_STEP_MIN_BARRIER, sL[j] + alphaP * dsL[j])
                    zL[j] = max(QP_IPM_STEP_MIN_BARRIER, zL[j] + alphaD * dzL[j])
                }
                if (hasHi[j]) {
                    sU[j] = max(QP_IPM_STEP_MIN_BARRIER, sU[j] + alphaP * dsU[j])
                    zU[j] = max(QP_IPM_STEP_MIN_BARRIER, zU[j] + alphaD * dzU[j])
                }
            }
            for (rPos in 0 until mTotal) {
                y[rPos] += alphaD * solVec[nTotal + rPos]
            }
        }

        val fullX = reconstructFullPrimal(nOrig, origToFree, problem.varLower, x)
        val fullY = reconstructFullRowDuals(problem.rows.size, activeRowIndices, y, offset = 0)
        return IpmRawSolution(fullX, fullY, iters, converged || looselyConverged)
    }

    private class ColumnRowIndex(
        val colPtr: IntArray,
        val rowIndices: IntArray,
        val entryIndices: IntArray,
    )

    private fun buildColumnRowIndex(problem: NumericalQpProblem): ColumnRowIndex {
        val n = problem.numVars
        val counts = IntArray(n + 1)
        for (row in problem.rows) {
            for (k in row.columns.indices) {
                if (row.coefficients[k] != 0.0 || (row.coeffSourceErr?.get(k) ?: 0.0) > 0.0) {
                    counts[row.columns[k] + 1]++
                }
            }
        }
        for (j in 0 until n) counts[j + 1] += counts[j]
        val total = counts[n]
        val rowIndices = IntArray(total)
        val entryIndices = IntArray(total)
        val cursor = counts.copyOf()
        for (i in problem.rows.indices) {
            val row = problem.rows[i]
            for (k in row.columns.indices) {
                if (row.coefficients[k] != 0.0 || (row.coeffSourceErr?.get(k) ?: 0.0) > 0.0) {
                    val col = row.columns[k]
                    val pos = cursor[col]++
                    rowIndices[pos] = i
                    entryIndices[pos] = k
                }
            }
        }
        return ColumnRowIndex(counts, rowIndices, entryIndices)
    }

    private class EquilibratedProblem(
        val problem: NumericalQpProblem,
        val rowScales: DoubleArray,
        val scaledDuals: DoubleArray?,
    ) {
        operator fun component1(): NumericalQpProblem = problem
        operator fun component2(): DoubleArray = rowScales
        operator fun component3(): DoubleArray? = scaledDuals
    }

    // Exact power-of-two scale `2^e` matching the exponent of `maxCoeff`: dividing normal binary64 values
    // by `2^e` shifts only the exponent bits and introduces zero rounding error.
    private fun powerOfTwoScale(maxCoeff: Double): Double {
        if (!(maxCoeff > 0.0) || !maxCoeff.isFinite()) return 1.0
        val biasedExp = ((maxCoeff.toRawBits() ushr 52) and 0x7FFL).toInt()
        if (biasedExp <= 0 || biasedExp >= 0x7FF) return 1.0
        return Double.fromBits(biasedExp.toLong() shl 52)
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun equilibrateRowsPowerOfTwo(
        problem: NumericalQpProblem,
        rowDuals: DoubleArray?,
    ): EquilibratedProblem {
        val m = problem.rows.size
        val rowScales = DoubleArray(m) { 1.0 }
        val scaledDuals = rowDuals?.copyOf()
        var anyScaled = false
        val newRows = ArrayList<NumericalQpLinearRow>(m)
        for (i in 0 until m) {
            val row = problem.rows[i]
            var maxCoeff = 0.0
            for (c in row.coefficients) {
                val a = abs(c)
                if (a.isFinite() && a > maxCoeff) maxCoeff = a
            }
            val scale = powerOfTwoScale(maxCoeff)
            val invScale = if (scale != 1.0) 1.0 / scale else 1.0
            var canScale = scale != 1.0 && invScale.isFinite() && invScale > 0.0 && invScale * scale == 1.0
            if (canScale && scaledDuals != null) {
                val yi = scaledDuals[i]
                if (yi != 0.0) {
                    val sy = yi * scale
                    if (!sy.isFinite() || abs(sy) < MIN_NORMAL) canScale = false
                }
            }
            if (canScale) {
                if (row.lower.isFinite() && row.lower != 0.0) {
                    val sl = row.lower * invScale
                    if (!sl.isFinite() || abs(sl) < MIN_NORMAL) canScale = false
                }
                if (canScale && row.upper.isFinite() && row.upper != 0.0) {
                    val su = row.upper * invScale
                    if (!su.isFinite() || abs(su) < MIN_NORMAL) canScale = false
                }
            }
            if (canScale) {
                for (c in row.coefficients) {
                    if (c == 0.0) continue
                    val sc = c * invScale
                    if (!sc.isFinite() || abs(sc) < MIN_NORMAL) {
                        canScale = false
                        break
                    }
                }
            }
            if (!canScale) {
                newRows.add(row)
                continue
            }
            anyScaled = true
            rowScales[i] = scale
            if (scaledDuals != null) scaledDuals[i] = scaledDuals[i] * scale
            val newCoeffs = DoubleArray(row.coefficients.size) { k -> row.coefficients[k] * invScale }
            val newLo = if (row.lower.isFinite()) row.lower * invScale else row.lower
            val newHi = if (row.upper.isFinite()) row.upper * invScale else row.upper
            val newSlack = when {
                row.rowSlack <= 0.0 || !row.rowSlack.isFinite() -> row.rowSlack
                else -> {
                    val v = row.rowSlack * invScale
                    if (v < MIN_NORMAL) MIN_NORMAL else v
                }
            }
            val newErrs = row.coeffSourceErr?.let { errs ->
                DoubleArray(errs.size) { k ->
                    val e = errs[k]
                    when {
                        e <= 0.0 || !e.isFinite() -> e
                        else -> {
                            val v = e * invScale
                            if (v < MIN_NORMAL) MIN_NORMAL else v
                        }
                    }
                }
            }
            newRows.add(NumericalQpLinearRow(row.columns, newCoeffs, newLo, newHi, newSlack, newErrs))
        }
        val outProblem = if (!anyScaled) {
            problem
        } else {
            NumericalQpProblem(
                numVars = problem.numVars,
                hessian = problem.hessian,
                linearCosts = problem.linearCosts,
                constant = problem.constant,
                varLower = problem.varLower,
                varUpper = problem.varUpper,
                rows = newRows,
                hessianSourceErr = problem.hessianSourceErr,
                linearCostSourceErr = problem.linearCostSourceErr,
                constantSourceErr = problem.constantSourceErr,
            )
        }
        return EquilibratedProblem(outProblem, rowScales, scaledDuals)
    }

    /**
     * Pure binary64 sound dual lower bound certification using the pivoted LDL^T decomposition
     * `H = sum_p d_p l_p l_p^T + E` and dual row multipliers `rowDuals`.
     *
     * For any anchor `xHat` and any scalar `alpha_p`, convexity of `0.5 * d_p (l_p^T x)^2` gives
     * `0.5 * d_p (l_p^T x)^2 >= d_p alpha_p (l_p^T x) - 0.5 * d_p alpha_p^2` everywhere on `R^n`, so
     * rounding in `alpha_p` never weakens soundness; only the linear summation and residual `E` need
     * outward binary64 error bounds. Open-sided linear and singular-block columns repair dual feasibility
     * via a small scaled auxiliary QP over valid row multipliers before final outward-rounded pricing.
     */
    fun certifyDualBound(
        problem: NumericalQpProblem,
        psd: NumericalQpPsdDecomposition,
        xHat: DoubleArray,
        rowDuals: DoubleArray,
        @Suppress("UNUSED_PARAMETER") feasibilityTolerance: Double = 1e-6,
        stop: ExecutionControl = ExecutionControl.Never,
    ): Double? {
        if (rowDuals.size != problem.rows.size) return null
        val (eqProblem, _, eqDuals) = equilibrateRowsPowerOfTwo(problem, rowDuals)
        return certifyDualBoundInternal(eqProblem, psd, xHat, requireNotNull(eqDuals), stop)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun certifyDualBoundInternal(
        problem: NumericalQpProblem,
        psd: NumericalQpPsdDecomposition,
        xHat: DoubleArray,
        rowDuals: DoubleArray,
        stop: ExecutionControl,
    ): Double? {
        val n = problem.numVars
        val m = problem.rows.size
        if (xHat.size != n || rowDuals.size != m) return null
        if (xHat.any { !it.isFinite() } || rowDuals.any { !it.isFinite() }) return null

        // 1. Project row duals to valid signs for each row's finite sides and zero rows with non-finite slack.
        var maxDual = 0.0
        for (y in rowDuals) maxDual = max(maxDual, abs(y))
        var gradScale = 0.0
        for (j in 0 until n) gradScale = max(gradScale, abs(problem.linearCosts[j]))
        var maxXHat = 0.0
        for (j in 0 until n) maxXHat = max(maxXHat, abs(xHat[j]))
        if (maxXHat > 0.0) {
            val hVals = problem.hessian.values
            for (k in hVals.indices) {
                val prod = abs(hVals[k]) * maxXHat
                if (prod.isFinite() && prod > gradScale) gradScale = prod
            }
        }
        val dualScale = max(maxDual, gradScale)
        val duals = DoubleArray(m)
        for (i in 0 until m) {
            val row = problem.rows[i]
            if (!row.rowSlack.isFinite() || row.rowSlack < 0.0) continue
            var yi = rowDuals[i]
            var rowMaxCoeff = 1.0
            for (c in row.coefficients) {
                val a = abs(c)
                if (a > rowMaxCoeff) rowMaxCoeff = a
            }
            if (abs(yi) * rowMaxCoeff <= QP_DUAL_NEGLIGIBLE_MULTIPLIER * dualScale) yi = 0.0
            if (yi > 0.0 && !row.lower.isFinite()) yi = 0.0
            if (yi < 0.0 && !row.upper.isFinite()) yi = 0.0
            duals[i] = yi
        }

        val cSrcErr = problem.linearCostSourceErr
        if (cSrcErr != null) {
            for (j in 0 until n) {
                val e = cSrcErr[j]
                if (!e.isFinite() || e < 0.0) return null
            }
        }

        // 2. Initialize PSD block supporting-hyperplane scalars `alphas` from `xHat` and map variable ownership.
        val blockOfVar = IntArray(n) { -1 }
        val localOfVar = IntArray(n) { -1 }
        val inFullRankPsdBlock = BooleanArray(n)
        val absorbedSrcErr = BooleanArray(n)
        val blockAlphas = Array(psd.components.size) { compIdx ->
            val nodes = psd.components[compIdx]
            val block = psd.blocks[compIdx]
            val fullRank = block.rank == nodes.size && block.rank > 0
            for (local in nodes.indices) {
                val col = nodes[local]
                blockOfVar[col] = compIdx
                localOfVar[col] = local
                if (fullRank) inFullRankPsdBlock[col] = true
                if (block.sourceErrorsAbsorbed) absorbedSrcErr[col] = true
            }
            DoubleArray(block.rank) { p ->
                val lp = block.factors[p]
                var a = 0.0
                for (local in nodes.indices) {
                    val lv = lp[local]
                    if (lv != 0.0) a += lv * xHat[nodes[local]]
                }
                a
            }
        }
        for (alphas in blockAlphas) {
            if (alphas.any { !it.isFinite() }) return null
        }

        // Compute initial supporting gradient g0 for open-sided linear and singular-block dual repair.
        val g0 = problem.linearCosts.copyOf()
        val g0Mag = DoubleArray(n) { abs(g0[it]) }
        val g0Terms = IntArray(n) { 1 }
        for (compIdx in psd.components.indices) {
            val nodes = psd.components[compIdx]
            val block = psd.blocks[compIdx]
            val alphas = blockAlphas[compIdx]
            for (p in 0 until block.rank) {
                val scale = block.pivots[p] * alphas[p]
                if (!scale.isFinite()) return null
                val lp = block.factors[p]
                for (local in nodes.indices) {
                    val lv = lp[local]
                    if (lv == 0.0) continue
                    val col = nodes[local]
                    val contrib = scale * lv
                    if (!contrib.isFinite()) return null
                    g0[col] += contrib
                    g0Mag[col] += abs(contrib)
                    g0Terms[col]++
                }
            }
        }

        val aTy = DoubleArray(n)
        val aTyMag = DoubleArray(n)
        val aTyTerms = IntArray(n)
        val aTySrcErr = DoubleArray(n)
        val aTyUnderflow = BooleanArray(n)
        if (!accumulateATy(problem, duals, aTy, aTyMag, aTyTerms, aTySrcErr, aTyUnderflow)) return null

        var colRowIndex: ColumnRowIndex? = null
        fun ensureColRowIndex(): ColumnRowIndex = colRowIndex ?: buildColumnRowIndex(problem).also { colRowIndex = it }

        // 2b. Repair dual feasibility on open-sided linear and singular-block columns before PSD alpha shifts.
        val repaired = repairLinearOpenDuals(
            problem = problem,
            psd = psd,
            duals = duals,
            g0 = g0,
            g0Mag = g0Mag,
            g0Terms = g0Terms,
            aTy = aTy,
            aTyMag = aTyMag,
            aTyTerms = aTyTerms,
            aTySrcErr = aTySrcErr,
            aTyUnderflow = aTyUnderflow,
            inFullRankPsdBlock = inFullRankPsdBlock,
            blockOfVar = blockOfVar,
            localOfVar = localOfVar,
            blockAlphas = blockAlphas,
            xHat = xHat,
            cSrcErr = cSrcErr,
            dualScale = dualScale,
            ensureColRowIndex = ::ensureColRowIndex,
            stop = stop,
        )
        if (repaired && !accumulateATy(problem, duals, aTy, aTyMag, aTyTerms, aTySrcErr, aTyUnderflow)) return null

        // 2c. Assemble supporting linear objective g^T x + c0 - deltaE <= 0.5 x^T H x + c^T x + d.
        val g = problem.linearCosts.copyOf()
        val gMag = DoubleArray(n) { abs(g[it]) }
        val gTerms = IntArray(n) { 1 }
        var c0 = problem.constant
        var c0Mag = abs(c0)
        var c0Terms = 1
        var deltaE = problem.constantSourceErr
        if (!deltaE.isFinite() || deltaE < 0.0) return null

        // Account for non-dyadic source-coefficient and Hessian coalescing rounding errors not absorbed by Gershgorin.
        val hSrcErr = problem.hessianSourceErr
        val hCoalErr = problem.hessian.coalesceRowErrors
        if (hSrcErr != null || hCoalErr != null) {
            for (j in 0 until n) {
                if (absorbedSrcErr[j]) continue
                val sErr = hSrcErr?.get(j) ?: 0.0
                val cErr = hCoalErr?.get(j) ?: 0.0
                val rSum = when {
                    sErr == 0.0 -> cErr
                    cErr == 0.0 -> sErr
                    else -> (sErr + cErr).nextUp()
                }
                if (rSum <= 0.0) continue
                if (!rSum.isFinite()) return null
                val lo = problem.varLower[j]
                val hi = problem.varUpper[j]
                if (!lo.isFinite() || !hi.isFinite()) return null
                val maxX = max(abs(lo), abs(hi))
                val term = (0.5 * rSum * maxX * maxX).nextUp()
                if (!term.isFinite()) return null
                deltaE = (deltaE + term).nextUp()
            }
        }

        for (compIdx in psd.components.indices) {
            val nodes = psd.components[compIdx]
            val block = psd.blocks[compIdx]
            // Account for PSD residual E if not Gershgorin-certified PSD.
            if (!block.gershgorinCertifiedPsd) {
                for (local in nodes.indices) {
                    val rSum = block.rowResidualSums[local]
                    if (rSum <= 0.0) continue
                    val col = nodes[local]
                    val lo = problem.varLower[col]
                    val hi = problem.varUpper[col]
                    if (!lo.isFinite() || !hi.isFinite()) return null
                    val maxX = max(abs(lo), abs(hi))
                    val term = (0.5 * rSum * maxX * maxX).nextUp()
                    if (!term.isFinite()) return null
                    deltaE = (deltaE + term).nextUp()
                }
            }
            val alphas = blockAlphas[compIdx]

            // Check if any variable in this block has an open-side reduced-cost violation that can be removed
            // by shifting `alphas` via unit lower-triangular forward substitution on `L`.
            var hasOpenSide = false
            for (local in nodes.indices) {
                val col = nodes[local]
                if (!problem.varLower[col].isFinite() || !problem.varUpper[col].isFinite()) {
                    hasOpenSide = true
                    break
                }
            }
            if (hasOpenSide && block.rank > 0) {
                val deltaR = DoubleArray(nodes.size)
                var needsShift = false
                var beforeWorstViolation = 0.0
                for (local in nodes.indices) {
                    val col = nodes[local]
                    val lo = problem.varLower[col]
                    val hi = problem.varUpper[col]
                    if (lo.isFinite() && hi.isFinite()) continue
                    var gLocal = problem.linearCosts[col]
                    var gLocalMag = abs(gLocal)
                    for (p in 0 until block.rank) {
                        val lv = block.factors[p][local]
                        if (lv == 0.0) continue
                        val contrib = block.pivots[p] * alphas[p] * lv
                        gLocal += contrib
                        gLocalMag += abs(contrib)
                    }
                    val d = gLocal - aTy[col]
                    val colMag = gLocalMag + aTyMag[col] + abs(gLocal) + abs(aTy[col])
                    val estErr = ((block.rank + aTyTerms[col] + 4) * UNIT_ROUNDOFF * colMag).nextUp() +
                        (cSrcErr?.get(col) ?: 0.0) + aTySrcErr[col]
                    when {
                        !lo.isFinite() && !hi.isFinite() -> if (abs(d) > estErr) {
                            deltaR[local] = -d
                            needsShift = true
                            beforeWorstViolation = max(beforeWorstViolation, abs(d))
                        }
                        !hi.isFinite() && d < 2.0 * estErr -> {
                            deltaR[local] = 2.0 * estErr - d
                            needsShift = true
                            beforeWorstViolation = max(beforeWorstViolation, 2.0 * estErr - d)
                        }
                        !lo.isFinite() && d > -2.0 * estErr -> {
                            deltaR[local] = -2.0 * estErr - d
                            needsShift = true
                            beforeWorstViolation = max(beforeWorstViolation, d + 2.0 * estErr)
                        }
                    }
                }
                if (needsShift) {
                    val shifted = alphas.copyOf()
                    val v = DoubleArray(block.rank)
                    var ok = true
                    for (p in 0 until block.rank) {
                        val pivRow = block.pivotIndices[p]
                        var rhs = deltaR[pivRow]
                        for (q in 0 until p) rhs -= block.factors[q][pivRow] * v[q]
                        val dAlpha = rhs / block.pivots[p]
                        if (!dAlpha.isFinite()) {
                            ok = false
                            break
                        }
                        v[p] = rhs
                        shifted[p] += dAlpha
                    }
                    if (ok && shifted.all { it.isFinite() }) {
                        val accept = if (block.rank == nodes.size) {
                            true
                        } else {
                            // On a singular PSD block, only accept `shifted` if it improves the worst open-side
                            // violation across all rows (including non-pivot rows not solved by forward substitution).
                            var afterWorst = 0.0
                            for (local in nodes.indices) {
                                val col = nodes[local]
                                val lo = problem.varLower[col]
                                val hi = problem.varUpper[col]
                                if (lo.isFinite() && hi.isFinite()) continue
                                var gLocal = problem.linearCosts[col]
                                var gLocalMag = abs(gLocal)
                                for (p in 0 until block.rank) {
                                    val lv = block.factors[p][local]
                                    if (lv == 0.0) continue
                                    val contrib = block.pivots[p] * shifted[p] * lv
                                    gLocal += contrib
                                    gLocalMag += abs(contrib)
                                }
                                val d = gLocal - aTy[col]
                                val colMag = gLocalMag + aTyMag[col] + abs(gLocal) + abs(aTy[col])
                                val estErr = ((block.rank + aTyTerms[col] + 4) * UNIT_ROUNDOFF * colMag).nextUp() +
                                    (cSrcErr?.get(col) ?: 0.0) + aTySrcErr[col]
                                val viol = when {
                                    !lo.isFinite() && !hi.isFinite() -> if (abs(d) > estErr) abs(d) else 0.0
                                    !hi.isFinite() -> max(0.0, 2.0 * estErr - d)
                                    else -> max(0.0, d + 2.0 * estErr)
                                }
                                afterWorst = max(afterWorst, viol)
                            }
                            afterWorst < beforeWorstViolation
                        }
                        if (accept) {
                            for (p in 0 until block.rank) alphas[p] = shifted[p]
                        }
                    }
                }
            }

            for (p in 0 until block.rank) {
                val dp = block.pivots[p]
                val lp = block.factors[p]
                val alpha = alphas[p]
                val scale = dp * alpha
                if (!scale.isFinite()) return null
                // Exact supporting hyperplane for this exact binary64 scalar `alpha`:
                // 0.5 * dp * (l^T x)^2 >= (dp * alpha) * (l^T x) - 0.5 * dp * alpha^2.
                val quadShift = 0.5 * dp * alpha * alpha
                if (!quadShift.isFinite()) return null
                c0 -= quadShift
                c0Mag += abs(quadShift)
                c0Terms++
                for (local in nodes.indices) {
                    val lv = lp[local]
                    if (lv == 0.0) continue
                    val col = nodes[local]
                    val contrib = scale * lv
                    if (!contrib.isFinite()) return null
                    g[col] += contrib
                    gMag[col] += abs(contrib)
                    gTerms[col]++
                }
            }
        }
        val c0Error = ((c0Terms + 2) * UNIT_ROUNDOFF * c0Mag).nextUp()
        var value = c0 - c0Error - deltaE
        var magnitude = abs(c0) + abs(c0Error) + abs(deltaE)
        if (!value.isFinite()) return null

        // 3. Accumulate row dual contributions (including source row tolerance slack).
        for (i in 0 until m) {
            val yi = duals[i]
            if (yi == 0.0) continue
            val row = problem.rows[i]
            if (yi > 0.0) {
                val term = yi * row.lower
                value += term
                magnitude += abs(term)
            } else {
                val term = yi * row.upper
                value += term
                magnitude += abs(term)
            }
            if (row.rowSlack > 0.0) {
                if (!row.rowSlack.isFinite()) return null
                val penalty = (abs(yi) * row.rowSlack).nextUp()
                if (!penalty.isFinite()) return null
                value -= penalty
                magnitude += penalty
            }
        }

        // 4. Price reduced costs g - A^T * duals against variable bounds with strict open-side soundness.
        var margin = 0.0
        val colReduced = DoubleArray(n)
        val colRoundErr = DoubleArray(n)
        val absorbedCols = IntArrayList()
        val absorbedBoundMag = ArrayList<Double>()
        var allAbsorbedInFullRankPd = true
        fun recordAbsorption(j: Int, boundMag: Double): Boolean {
            if (!boundMag.isFinite()) return false
            if (!inFullRankPsdBlock[j]) allAbsorbedInFullRankPd = false
            absorbedCols.add(j)
            absorbedBoundMag.add(boundMag)
            return true
        }
        for (j in 0 until n) {
            val d = g[j] - aTy[j]
            if (!d.isFinite()) return null
            val srcErr = cSrcErr?.get(j) ?: 0.0
            val roundErr = computeColRoundErr(
                gVal = g[j],
                gMagVal = gMag[j],
                gTermCount = gTerms[j],
                aTyVal = aTy[j],
                aTyMagVal = aTyMag[j],
                aTyTermCount = aTyTerms[j],
                aTyHadUnderflow = aTyUnderflow[j],
                cSrcErrVal = srcErr,
                aTySrcErrVal = aTySrcErr[j],
            )
            if (!roundErr.isFinite()) return null
            colReduced[j] = d
            colRoundErr[j] = roundErr
            val lo = problem.varLower[j]
            val hi = problem.varUpper[j]
            when {
                lo.isFinite() && hi.isFinite() -> {
                    if (abs(d) > roundErr) {
                        val side = if (d > 0.0) lo else hi
                        val prod = d * side
                        value += prod
                        magnitude += abs(prod)
                        margin += roundErr * abs(side)
                    } else {
                        margin += (abs(d) + roundErr) * max(abs(lo), abs(hi))
                    }
                }
                lo.isFinite() -> {
                    when {
                        d >= roundErr -> {
                            val prod = d * lo
                            value += prod
                            magnitude += abs(prod)
                            margin += roundErr * abs(lo)
                        }
                        srcErr == 0.0 && aTySrcErr[j] == 0.0 &&
                            residualIsZeroWithoutRounding(
                                problem, psd, duals, blockOfVar, localOfVar, blockAlphas, ensureColRowIndex(), j,
                            ) -> Unit
                        else -> if (!recordAbsorption(j, (abs(d) + roundErr).nextUp())) return null
                    }
                }
                hi.isFinite() -> {
                    when {
                        d <= -roundErr -> {
                            val prod = d * hi
                            value += prod
                            magnitude += abs(prod)
                            margin += roundErr * abs(hi)
                        }
                        srcErr == 0.0 && aTySrcErr[j] == 0.0 &&
                            residualIsZeroWithoutRounding(
                                problem, psd, duals, blockOfVar, localOfVar, blockAlphas, ensureColRowIndex(), j,
                            ) -> Unit
                        else -> if (!recordAbsorption(j, (abs(d) + roundErr).nextUp())) return null
                    }
                }
                else -> {
                    when {
                        d == 0.0 && roundErr == 0.0 -> Unit
                        srcErr == 0.0 && aTySrcErr[j] == 0.0 &&
                            residualIsZeroWithoutRounding(
                                problem, psd, duals, blockOfVar, localOfVar, blockAlphas, ensureColRowIndex(), j,
                            ) -> Unit
                        else -> if (!recordAbsorption(j, (abs(d) + roundErr).nextUp())) return null
                    }
                }
            }
        }

        // Charge exact-real perturbation cost for any open residual that must be absorbed into PSD factors
        // and/or equality multipliers.
        if (absorbedCols.size > 0) {
            val absorbPenalty = if (allAbsorbedInFullRankPd) {
                certifyFullRankBlockAbsorption(psd, blockOfVar, localOfVar, blockAlphas, absorbedCols, absorbedBoundMag)
            } else {
                certifyGeneralOpenAbsorption(
                    problem, psd, blockAlphas, absorbedCols, absorbedBoundMag, colReduced, colRoundErr,
                )
            } ?: return null
            margin = (margin + absorbPenalty).nextUp()
            if (!margin.isFinite()) return null
        }

        margin += (n + m + 4) * UNIT_ROUNDOFF * magnitude
        val bound = (value - margin).nextDown()
        val continuousBound = bound - 2.0 * UNIT_ROUNDOFF * abs(bound)
        return continuousBound.takeIf { it.isFinite() }
    }

    // Exact-real absorption fast path when every absorbed variable belongs to a full-rank PD block:
    // solving L v = -delta in R^k sets beta_p = alpha_p + v_p / d_p without affecting other blocks.
    @Suppress("LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun certifyFullRankBlockAbsorption(
        psd: NumericalQpPsdDecomposition,
        blockOfVar: IntArray,
        localOfVar: IntArray,
        blockAlphas: Array<DoubleArray>,
        absorbedCols: IntArrayList,
        absorbedBoundMag: ArrayList<Double>,
    ): Double? {
        val byBlock = arrayOfNulls<DoubleArray>(psd.components.size)
        for (idx in 0 until absorbedCols.size) {
            val j = absorbedCols[idx]
            val compIdx = blockOfVar[j]
            val local = localOfVar[j]
            val arr = byBlock[compIdx] ?: DoubleArray(psd.components[compIdx].size).also { byBlock[compIdx] = it }
            arr[local] = max(arr[local], absorbedBoundMag[idx])
        }
        var totalPenalty = 0.0
        for (compIdx in byBlock.indices) {
            val deltaBound = byBlock[compIdx] ?: continue
            val block = psd.blocks[compIdx]
            val alphas = blockAlphas[compIdx]
            val vBar = DoubleArray(block.rank)
            for (p in 0 until block.rank) {
                val pivRow = block.pivotIndices[p]
                var bound = deltaBound[pivRow]
                for (q in 0 until p) {
                    val lv = abs(block.factors[q][pivRow])
                    if (lv == 0.0 || vBar[q] == 0.0) continue
                    val prod = (lv * vBar[q]).nextUp()
                    bound = if (bound == 0.0) prod else (bound + prod).nextUp()
                }
                if (!bound.isFinite()) return null
                vBar[p] = bound
                if (bound > 0.0) {
                    val denom = (2.0 * block.pivots[p]).nextDown()
                    if (!(denom > 0.0) || !denom.isFinite()) return null
                    val linTerm = (abs(alphas[p]) * bound).nextUp()
                    val quadTerm = ((bound * bound).nextUp() / denom).nextUp()
                    val term = (linTerm + quadTerm).nextUp()
                    if (!term.isFinite()) return null
                    totalPenalty = (totalPenalty + term).nextUp()
                }
            }
        }
        return totalPenalty.takeIf { it.isFinite() }
    }

    // General pure-binary64 Neumann-series absorption across PSD rank factors and equality rows (handles
    // singular PSD blocks with free variables such as HS51/HS52). Selects s independent columns forming C
    // (s x s), computes R ~= C^{-1}, verifies ||I - C R||_inf <= QP_DUAL_ABSORB_MAX_DEFECT < 1 to prove
    // invertibility in R^s, and bounds the dual objective penalty of w = C^{-1}(-delta) outward.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun certifyGeneralOpenAbsorption(
        problem: NumericalQpProblem,
        psd: NumericalQpPsdDecomposition,
        blockAlphas: Array<DoubleArray>,
        absorbedCols: IntArrayList,
        absorbedBoundMag: ArrayList<Double>,
        colReduced: DoubleArray,
        colRoundErr: DoubleArray,
    ): Double? {
        val s = absorbedCols.size
        if (s <= 0 || s > QP_DUAL_ABSORB_MAX_DIM) return null
        val n = problem.numVars
        val absorbedPos = IntArray(n) { -1 }
        for (a in 0 until s) absorbedPos[absorbedCols[a]] = a

        // Candidate columns: type >= 0 encodes PSD factor (compIdx = candA, p = candB);
        // type == -1 encodes equality row (rowIdx = candA).
        val candCol = ArrayList<DoubleArray>()
        val candErr = ArrayList<DoubleArray?>()
        val candIsPsd = ArrayList<Boolean>()
        val candA = IntArrayList()
        val candB = IntArrayList()

        for (compIdx in psd.components.indices) {
            val nodes = psd.components[compIdx]
            val block = psd.blocks[compIdx]
            for (p in 0 until block.rank) {
                val lp = block.factors[p]
                var touchesAbsorbed = false
                var touchesUnabsorbedFree = false
                for (local in nodes.indices) {
                    if (lp[local] == 0.0) continue
                    val col = nodes[local]
                    if (absorbedPos[col] >= 0) {
                        touchesAbsorbed = true
                    } else if (!problem.varLower[col].isFinite() && !problem.varUpper[col].isFinite()) {
                        touchesUnabsorbedFree = true
                    }
                }
                if (!touchesAbsorbed || touchesUnabsorbedFree) continue
                val vec = DoubleArray(s)
                for (local in nodes.indices) {
                    val pos = absorbedPos[nodes[local]]
                    if (pos >= 0) vec[pos] = lp[local]
                }
                candCol.add(vec)
                candErr.add(null)
                candIsPsd.add(true)
                candA.add(compIdx)
                candB.add(p)
            }
        }
        for (i in problem.rows.indices) {
            val row = problem.rows[i]
            if (!row.lower.isFinite() || row.lower != row.upper) continue
            if (!row.rowSlack.isFinite() || row.rowSlack < 0.0) continue
            var touchesAbsorbed = false
            var touchesUnabsorbedFree = false
            for (k in row.columns.indices) {
                if (row.coefficients[k] == 0.0) continue
                val col = row.columns[k]
                if (absorbedPos[col] >= 0) {
                    touchesAbsorbed = true
                } else if (!problem.varLower[col].isFinite() && !problem.varUpper[col].isFinite()) {
                    touchesUnabsorbedFree = true
                }
            }
            if (!touchesAbsorbed || touchesUnabsorbedFree) continue
            val vec = DoubleArray(s)
            var errVec: DoubleArray? = null
            val cErrs = row.coeffSourceErr
            for (k in row.columns.indices) {
                val pos = absorbedPos[row.columns[k]]
                if (pos >= 0) {
                    vec[pos] -= row.coefficients[k]
                    val ce = cErrs?.get(k) ?: 0.0
                    if (ce > 0.0) {
                        val ev = errVec ?: DoubleArray(s).also { errVec = it }
                        ev[pos] = if (ev[pos] == 0.0) ce else (ev[pos] + ce).nextUp()
                    }
                }
            }
            candCol.add(vec)
            candErr.add(errVec)
            candIsPsd.add(false)
            candA.add(i)
            candB.add(-1)
        }
        val numCand = candCol.size
        if (numCand < s) return null

        // Select s linearly independent columns from the candidate pool via complete pivoting.
        val work = Array(s) { a -> DoubleArray(numCand) { c -> candCol[c][a] } }
        val colPerm = IntArray(numCand) { it }
        for (k in 0 until s) {
            var bestR = k
            var bestC = k
            var bestMag = 0.0
            for (r in k until s) {
                for (c in k until numCand) {
                    val m = abs(work[r][c])
                    if (m > bestMag) {
                        bestMag = m
                        bestR = r
                        bestC = c
                    }
                }
            }
            if (!(bestMag > 0.0) || !bestMag.isFinite()) return null
            if (bestR != k) {
                val tmp = work[k]
                work[k] = work[bestR]
                work[bestR] = tmp
            }
            if (bestC != k) {
                val tmpC = colPerm[k]
                colPerm[k] = colPerm[bestC]
                colPerm[bestC] = tmpC
                for (r in 0 until s) {
                    val v = work[r][k]
                    work[r][k] = work[r][bestC]
                    work[r][bestC] = v
                }
            }
            val piv = work[k][k]
            for (r in k + 1 until s) {
                val factor = work[r][k] / piv
                if (!factor.isFinite()) return null
                for (c in k + 1 until numCand) {
                    work[r][c] -= factor * work[k][c]
                }
            }
        }

        // Assemble chosen s x s matrix C and compute R ~= C^{-1} by Gauss-Jordan with partial pivoting.
        val cMat = Array(s) { a -> DoubleArray(s) { k -> candCol[colPerm[k]][a] } }
        val cErrMat = Array(s) { a -> DoubleArray(s) { k -> candErr[colPerm[k]]?.get(a) ?: 0.0 } }
        val aug = Array(s) { a ->
            DoubleArray(2 * s) { j ->
                when {
                    j < s -> cMat[a][j]
                    j - s == a -> 1.0
                    else -> 0.0
                }
            }
        }
        for (k in 0 until s) {
            var pivRow = k
            var bestMag = abs(aug[k][k])
            for (r in k + 1 until s) {
                val m = abs(aug[r][k])
                if (m > bestMag) {
                    bestMag = m
                    pivRow = r
                }
            }
            if (!(bestMag > 0.0) || !bestMag.isFinite()) return null
            if (pivRow != k) {
                val tmp = aug[k]
                aug[k] = aug[pivRow]
                aug[pivRow] = tmp
            }
            val invPiv = 1.0 / aug[k][k]
            if (!invPiv.isFinite()) return null
            for (j in k until 2 * s) aug[k][j] *= invPiv
            for (r in 0 until s) {
                if (r == k) continue
                val f = aug[r][k]
                if (f == 0.0) continue
                for (j in k until 2 * s) aug[r][j] -= f * aug[k][j]
            }
        }
        val rMat = Array(s) { k -> DoubleArray(s) { b -> aug[k][s + b] } }
        for (k in 0 until s) {
            if (rMat[k].any { !it.isFinite() }) return null
        }

        // Rigorously bound rho = ||I - C * R||_inf outward (including row coefficient source errors).
        var rho = 0.0
        for (a in 0 until s) {
            var rowSum = 0.0
            for (b in 0 until s) {
                var dot = 0.0
                var mag = if (a == b) 1.0 else 0.0
                var srcBound = 0.0
                var anyUnderflow = false
                for (k in 0 until s) {
                    val ck = cMat[a][k]
                    val rk = rMat[k][b]
                    val prod = ck * rk
                    if (!prod.isFinite()) return null
                    if (ck != 0.0 && rk != 0.0 && abs(prod) < MIN_NORMAL) anyUnderflow = true
                    dot += prod
                    mag += abs(prod)
                    val ce = cErrMat[a][k]
                    if (ce > 0.0 && rk != 0.0) {
                        val se = (ce * abs(rk)).nextUp()
                        srcBound = if (srcBound == 0.0) se else (srcBound + se).nextUp()
                    }
                }
                val target = if (a == b) 1.0 else 0.0
                var entryErr = (abs(target - dot) + ((s + 2) * UNIT_ROUNDOFF * mag).nextUp()).nextUp()
                if (anyUnderflow) entryErr = (entryErr + MIN_NORMAL).nextUp()
                if (srcBound > 0.0) entryErr = (entryErr + srcBound).nextUp()
                if (!entryErr.isFinite()) return null
                rowSum = if (rowSum == 0.0) entryErr else (rowSum + entryErr).nextUp()
            }
            if (rowSum > rho) rho = rowSum
        }
        if (!rho.isFinite() || rho > QP_DUAL_ABSORB_MAX_DEFECT) return null

        // Neumann-series componentwise bound on |w| = |R (I - D)^{-1} (-delta)|.
        var maxDelta = 0.0
        for (a in 0 until s) {
            if (absorbedBoundMag[a] > maxDelta) maxDelta = absorbedBoundMag[a]
        }
        val oneMinusRho = (1.0 - rho).nextDown()
        if (!(oneMinusRho > 0.0)) return null
        val defectExtra = if (rho == 0.0 || maxDelta == 0.0) 0.0 else ((rho * maxDelta).nextUp() / oneMinusRho).nextUp()
        val zBound = DoubleArray(s) { b -> (absorbedBoundMag[b] + defectExtra).nextUp() }
        val wBar = DoubleArray(s)
        for (k in 0 until s) {
            var sum = 0.0
            for (b in 0 until s) {
                val rk = abs(rMat[k][b])
                val zb = zBound[b]
                if (rk == 0.0 || zb == 0.0) continue
                val prod = (rk * zb).nextUp()
                sum = if (sum == 0.0) prod else (sum + prod).nextUp()
            }
            if (!sum.isFinite()) return null
            wBar[k] = sum
        }

        // Charge exact-real perturbation cost on chosen PSD factors, chosen equality rows, and non-absorbed cols.
        var totalPenalty = 0.0
        val nonAbsorbedEta = DoubleArray(n)
        for (k in 0 until s) {
            val wk = wBar[k]
            if (wk == 0.0) continue
            val cid = colPerm[k]
            if (candIsPsd[cid]) {
                val compIdx = candA[cid]
                val p = candB[cid]
                val block = psd.blocks[compIdx]
                val nodes = psd.components[compIdx]
                val alpha = blockAlphas[compIdx][p]
                val denom = (2.0 * block.pivots[p]).nextDown()
                if (!(denom > 0.0) || !denom.isFinite()) return null
                val linTerm = (abs(alpha) * wk).nextUp()
                val quadTerm = ((wk * wk).nextUp() / denom).nextUp()
                val term = (linTerm + quadTerm).nextUp()
                if (!term.isFinite()) return null
                totalPenalty = (totalPenalty + term).nextUp()
                val lp = block.factors[p]
                for (local in nodes.indices) {
                    val col = nodes[local]
                    if (absorbedPos[col] >= 0) continue
                    val lv = abs(lp[local])
                    if (lv == 0.0) continue
                    val add = (lv * wk).nextUp()
                    nonAbsorbedEta[col] = if (nonAbsorbedEta[col] == 0.0) add else (nonAbsorbedEta[col] + add).nextUp()
                }
            } else {
                val rowIdx = candA[cid]
                val row = problem.rows[rowIdx]
                val rhsMag = (abs(row.lower) + row.rowSlack).nextUp()
                val rowCost = (wk * rhsMag).nextUp()
                if (!rowCost.isFinite()) return null
                totalPenalty = (totalPenalty + rowCost).nextUp()
                val cErrs = row.coeffSourceErr
                for (pos in row.columns.indices) {
                    val col = row.columns[pos]
                    if (absorbedPos[col] >= 0) continue
                    val aMag = abs(row.coefficients[pos])
                    val ce = cErrs?.get(pos) ?: 0.0
                    val coeffBound = if (ce > 0.0) (aMag + ce).nextUp() else aMag
                    if (coeffBound == 0.0) continue
                    val add = (coeffBound * wk).nextUp()
                    nonAbsorbedEta[col] = if (nonAbsorbedEta[col] == 0.0) add else (nonAbsorbedEta[col] + add).nextUp()
                }
            }
        }
        for (j in 0 until n) {
            val eta = nonAbsorbedEta[j]
            if (eta <= 0.0) continue
            if (!eta.isFinite()) return null
            val lo = problem.varLower[j]
            val hi = problem.varUpper[j]
            when {
                lo.isFinite() && hi.isFinite() -> {
                    val cost = (eta * max(abs(lo), abs(hi))).nextUp()
                    if (!cost.isFinite()) return null
                    totalPenalty = (totalPenalty + cost).nextUp()
                }
                lo.isFinite() -> {
                    if ((colReduced[j] - colRoundErr[j]).nextDown() < eta) return null
                    val cost = (eta * abs(lo)).nextUp()
                    if (!cost.isFinite()) return null
                    totalPenalty = (totalPenalty + cost).nextUp()
                }
                hi.isFinite() -> {
                    if ((-colReduced[j] - colRoundErr[j]).nextDown() < eta) return null
                    val cost = (eta * abs(hi)).nextUp()
                    if (!cost.isFinite()) return null
                    totalPenalty = (totalPenalty + cost).nextUp()
                }
                else -> return null
            }
        }
        return totalPenalty.takeIf { it.isFinite() }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount", "LongParameterList")
    private fun repairLinearOpenDuals(
        problem: NumericalQpProblem,
        psd: NumericalQpPsdDecomposition,
        duals: DoubleArray,
        g0: DoubleArray,
        g0Mag: DoubleArray,
        g0Terms: IntArray,
        aTy: DoubleArray,
        aTyMag: DoubleArray,
        aTyTerms: IntArray,
        aTySrcErr: DoubleArray,
        aTyUnderflow: BooleanArray,
        inFullRankPsdBlock: BooleanArray,
        blockOfVar: IntArray,
        localOfVar: IntArray,
        blockAlphas: Array<DoubleArray>,
        xHat: DoubleArray,
        cSrcErr: DoubleArray?,
        dualScale: Double,
        ensureColRowIndex: () -> ColumnRowIndex,
        stop: ExecutionControl,
    ): Boolean {
        val n = problem.numVars
        val m = problem.rows.size
        val targetCols = IntArrayList()
        val isTargetCol = BooleanArray(n)
        for (j in 0 until n) {
            if (inFullRankPsdBlock[j]) continue
            if (!problem.varLower[j].isFinite() || !problem.varUpper[j].isFinite()) {
                targetCols.add(j)
                isTargetCol[j] = true
            }
        }
        if (targetCols.size == 0) return false

        fun measureViolations(
            candDuals: DoubleArray,
            cATy: DoubleArray,
            cATyMag: DoubleArray,
            cATyTerms: IntArray,
            cATySrcErr: DoubleArray,
            cATyUnderflow: BooleanArray,
            outDeficit: DoubleArray?,
        ): Pair<Int, Double> {
            var violated = 0
            var maxDeficit = 0.0
            for (t in 0 until targetCols.size) {
                val j = targetCols[t]
                val d = g0[j] - cATy[j]
                val srcErr = cSrcErr?.get(j) ?: 0.0
                val roundErr = computeColRoundErr(
                    g0[j], g0Mag[j], g0Terms[j],
                    cATy[j], cATyMag[j], cATyTerms[j], cATyUnderflow[j], srcErr, cATySrcErr[j],
                )
                val lo = problem.varLower[j]
                val hi = problem.varUpper[j]
                val deficit = when {
                    lo.isFinite() -> when {
                        d >= roundErr -> 0.0
                        srcErr == 0.0 && cATySrcErr[j] == 0.0 &&
                            residualIsZeroWithoutRounding(
                                problem, psd, candDuals, blockOfVar, localOfVar, blockAlphas, ensureColRowIndex(), j,
                            ) -> 0.0
                        else -> max(MIN_NORMAL, roundErr - d)
                    }
                    hi.isFinite() -> when {
                        d <= -roundErr -> 0.0
                        srcErr == 0.0 && cATySrcErr[j] == 0.0 &&
                            residualIsZeroWithoutRounding(
                                problem, psd, candDuals, blockOfVar, localOfVar, blockAlphas, ensureColRowIndex(), j,
                            ) -> 0.0
                        else -> max(MIN_NORMAL, d + roundErr)
                    }
                    else -> when {
                        d == 0.0 && roundErr == 0.0 -> 0.0
                        srcErr == 0.0 && cATySrcErr[j] == 0.0 &&
                            residualIsZeroWithoutRounding(
                                problem, psd, candDuals, blockOfVar, localOfVar, blockAlphas, ensureColRowIndex(), j,
                            ) -> 0.0
                        else -> max(MIN_NORMAL, abs(d) + roundErr)
                    }
                }
                if (outDeficit != null) outDeficit[t] = deficit
                if (deficit > 0.0) {
                    violated++
                    if (deficit > maxDeficit) maxDeficit = deficit
                }
            }
            return violated to maxDeficit
        }

        val deficits = DoubleArray(targetCols.size)
        val (initViolated, initMaxDeficit) = measureViolations(
            duals, aTy, aTyMag, aTyTerms, aTySrcErr, aTyUnderflow, deficits,
        )
        if (initViolated == 0) return false

        // Identify repairable rows (finite rowSlack, at least one finite bound, touching at least one target column).
        val repairRows = IntArrayList()
        val colTouchCount = IntArray(n)
        val colMaxRowCoeff = DoubleArray(n)
        for (i in 0 until m) {
            val row = problem.rows[i]
            if (!row.rowSlack.isFinite() || row.rowSlack < 0.0) continue
            if (!row.lower.isFinite() && !row.upper.isFinite()) continue
            var touchesTarget = false
            for (k in row.columns.indices) {
                val col = row.columns[k]
                val coeff = row.coefficients[k]
                if (coeff != 0.0 && isTargetCol[col]) {
                    touchesTarget = true
                    colTouchCount[col]++
                    val a = abs(coeff)
                    if (a > colMaxRowCoeff[col]) colMaxRowCoeff[col] = a
                }
            }
            if (touchesTarget) repairRows.add(i)
        }
        if (repairRows.size == 0) return false

        // Abort immediately if any violated open column has no repairable row.
        for (t in 0 until targetCols.size) {
            if (deficits[t] > 0.0 && colTouchCount[targetCols[t]] == 0) return false
        }

        val constrainedCols = IntArrayList()
        val origToConstrained = IntArray(n) { -1 }
        var numIneqCols = 0
        for (t in 0 until targetCols.size) {
            val j = targetCols[t]
            if (colTouchCount[j] > 0) {
                origToConstrained[j] = constrainedCols.size
                constrainedCols.add(j)
                if (problem.varLower[j].isFinite() || problem.varUpper[j].isFinite()) numIneqCols++
            }
        }
        val rVars = repairRows.size
        val rRows = constrainedCols.size
        if (rVars + rRows + numIneqCols > QP_IPM_MAX_KKT_DIM) return false

        // Build transpose adjacency: for each constrained target column c, coalesced (repRowIdx, coeff) pairs.
        val colRepRows = Array(rRows) { IntArrayList() }
        val colRepVals = Array(rRows) { ArrayList<Double>() }
        val rowWeights = DoubleArray(rVars)
        for (p in 0 until rVars) {
            val origRow = repairRows[p]
            val row = problem.rows[origRow]
            var ax = 0.0
            for (k in row.columns.indices) {
                val col = row.columns[k]
                val coeff = row.coefficients[k]
                ax += coeff * xHat[col]
                if (coeff == 0.0) continue
                val cIdx = origToConstrained[col]
                if (cIdx >= 0) {
                    val rList = colRepRows[cIdx]
                    val vList = colRepVals[cIdx]
                    if (rList.size > 0 && rList[rList.size - 1] == p) {
                        vList[vList.size - 1] = vList[vList.size - 1] + coeff
                    } else {
                        rList.add(p)
                        vList.add(coeff)
                    }
                }
            }
            val yi = duals[origRow]
            val slack = when {
                row.lower.isFinite() && row.lower == row.upper -> 0.0
                row.lower.isFinite() && !row.upper.isFinite() -> max(0.0, ax - row.lower)
                !row.lower.isFinite() && row.upper.isFinite() -> max(0.0, row.upper - ax)
                yi > 0.0 -> max(0.0, ax - row.lower)
                yi < 0.0 -> max(0.0, row.upper - ax)
                else -> min(max(0.0, ax - row.lower), max(0.0, row.upper - ax))
            }
            val capped = min(slack, QP_DUAL_REPAIR_SLACK_WEIGHT_CAP)
            rowWeights[p] = 1.0 + capped * capped
        }

        val workDuals = duals.copyOf()
        val workATy = aTy.copyOf()
        val workATyMag = aTyMag.copyOf()
        val workATyTerms = aTyTerms.copyOf()
        val workATySrcErr = aTySrcErr.copyOf()
        val workATyUnderflow = aTyUnderflow.copyOf()
        val candDuals = DoubleArray(m)
        val candATy = DoubleArray(n)
        val candATyMag = DoubleArray(n)
        val candATyTerms = IntArray(n)
        val candATySrcErr = DoubleArray(n)
        val candATyUnderflow = BooleanArray(n)
        val candDeficits = DoubleArray(targetCols.size)

        fun applyCandidate(baseDuals: DoubleArray, u: DoubleArray, scale: Double): Boolean {
            baseDuals.copyInto(candDuals)
            for (p in 0 until rVars) {
                val origRow = repairRows[p]
                val row = problem.rows[origRow]
                var yi = baseDuals[origRow] + scale * u[p]
                if (!yi.isFinite()) return false
                if (!row.lower.isFinite() && yi > 0.0) yi = 0.0
                if (!row.upper.isFinite() && yi < 0.0) yi = 0.0
                candDuals[origRow] = yi
            }
            return accumulateATy(
                problem, candDuals, candATy, candATyMag, candATyTerms, candATySrcErr, candATyUnderflow,
            )
        }

        fun buildAndSolveAux(
            baseDuals: DoubleArray,
            baseATy: DoubleArray,
            baseATyMag: DoubleArray,
            baseATyTerms: IntArray,
            baseATySrcErr: DoubleArray,
            baseATyUnderflow: BooleanArray,
            elastic: Boolean,
        ): Pair<DoubleArray, Double>? {
            val taus = DoubleArray(rRows)
            var maxNeed = 0.0
            for (cIdx in 0 until rRows) {
                val j = constrainedCols[cIdx]
                val lo = problem.varLower[j]
                val hi = problem.varUpper[j]
                val d = g0[j] - baseATy[j]
                val srcErr = cSrcErr?.get(j) ?: 0.0
                val roundErr = computeColRoundErr(
                    g0[j], g0Mag[j], g0Terms[j],
                    baseATy[j], baseATyMag[j], baseATyTerms[j], baseATyUnderflow[j], srcErr, baseATySrcErr[j],
                )
                val colScale = max(1.0, g0Mag[j] + baseATyMag[j] + colMaxRowCoeff[j] * dualScale)
                val tau = if (lo.isFinite() || hi.isFinite()) {
                    max(QP_DUAL_REPAIR_ROUND_MULTIPLIER * roundErr, QP_DUAL_REPAIR_MARGIN * colScale)
                } else {
                    0.0
                }
                taus[cIdx] = tau
                val need = when {
                    lo.isFinite() -> max(0.0, tau - d)
                    hi.isFinite() -> max(0.0, d + tau)
                    else -> abs(d)
                }
                if (need > maxNeed) maxNeed = need
            }
            val scale = max(maxNeed, QP_DUAL_REPAIR_MARGIN)
            if (!scale.isFinite() || !(scale > 0.0)) return null

            val totalVars = if (elastic) rVars + numIneqCols else rVars
            if (totalVars + rRows + numIneqCols > QP_IPM_MAX_KKT_DIM) return null

            val varLo = DoubleArray(totalVars)
            val varHi = DoubleArray(totalVars)
            val linCost = DoubleArray(totalVars)
            val diagH = DoubleArray(totalVars)
            for (p in 0 until rVars) {
                val origRow = repairRows[p]
                val row = problem.rows[origRow]
                val yi = baseDuals[origRow]
                val shiftBound = -yi / scale
                when {
                    row.lower.isFinite() && row.lower == row.upper -> {
                        varLo[p] = Double.NEGATIVE_INFINITY
                        varHi[p] = Double.POSITIVE_INFINITY
                    }
                    row.lower.isFinite() && !row.upper.isFinite() -> {
                        varLo[p] = max(shiftBound, -QP_DUAL_REPAIR_BOUND_CLAMP)
                        varHi[p] = Double.POSITIVE_INFINITY
                    }
                    !row.lower.isFinite() && row.upper.isFinite() -> {
                        varLo[p] = Double.NEGATIVE_INFINITY
                        varHi[p] = min(shiftBound, QP_DUAL_REPAIR_BOUND_CLAMP)
                    }
                    yi > 0.0 -> {
                        varLo[p] = max(shiftBound, -QP_DUAL_REPAIR_BOUND_CLAMP)
                        varHi[p] = Double.POSITIVE_INFINITY
                    }
                    yi < 0.0 -> {
                        varLo[p] = Double.NEGATIVE_INFINITY
                        varHi[p] = min(shiftBound, QP_DUAL_REPAIR_BOUND_CLAMP)
                    }
                    else -> {
                        varLo[p] = Double.NEGATIVE_INFINITY
                        varHi[p] = Double.POSITIVE_INFINITY
                    }
                }
                diagH[p] = rowWeights[p]
            }

            val auxRows = ArrayList<NumericalQpLinearRow>(rRows)
            var elasticIdx = rVars
            for (cIdx in 0 until rRows) {
                val j = constrainedCols[cIdx]
                val lo = problem.varLower[j]
                val hi = problem.varUpper[j]
                val r0 = g0[j] - baseATy[j]
                val tau = taus[cIdx]
                val rList = colRepRows[cIdx]
                val vList = colRepVals[cIdx]
                val baseLen = rList.size
                val isOneSided = lo.isFinite() || hi.isFinite()
                val cols = IntArray(if (elastic && isOneSided) baseLen + 1 else baseLen)
                val vals = DoubleArray(cols.size)
                for (k in 0 until baseLen) {
                    cols[k] = rList[k]
                    vals[k] = vList[k]
                }
                if (elastic && isOneSided) {
                    val eCol = elasticIdx++
                    varLo[eCol] = 0.0
                    varHi[eCol] = min(max(tau / scale, QP_DUAL_REPAIR_MARGIN), QP_DUAL_REPAIR_BOUND_CLAMP)
                    linCost[eCol] = QP_DUAL_REPAIR_ELASTIC_PENALTY
                    diagH[eCol] = QP_DUAL_REPAIR_ELASTIC_PENALTY
                    cols[baseLen] = eCol
                    vals[baseLen] = if (lo.isFinite()) -1.0 else 1.0
                }
                val (rLo, rHi) = when {
                    lo.isFinite() -> {
                        val rhs = min((r0 - tau) / scale, QP_DUAL_REPAIR_BOUND_CLAMP)
                        Double.NEGATIVE_INFINITY to rhs
                    }
                    hi.isFinite() -> {
                        val rhs = max((r0 + tau) / scale, -QP_DUAL_REPAIR_BOUND_CLAMP)
                        rhs to Double.POSITIVE_INFINITY
                    }
                    else -> {
                        val rhs = r0 / scale
                        rhs to rhs
                    }
                }
                if (rLo.isNaN() || rHi.isNaN() || (!rLo.isFinite() && !rHi.isFinite()) ||
                    (rLo == rHi && !rLo.isFinite())
                ) {
                    return null
                }
                auxRows.add(NumericalQpLinearRow(cols, vals, rLo, rHi))
            }

            val diagIdx = IntArray(totalVars) { it }
            val auxProblem = NumericalQpProblem(
                numVars = totalVars,
                hessian = SparseSymmetricMatrix(totalVars, diagIdx, diagIdx, diagH),
                linearCosts = linCost,
                constant = 0.0,
                varLower = varLo,
                varUpper = varHi,
                rows = auxRows,
            )
            val sol = solveIpm(auxProblem, QP_DUAL_REPAIR_IPM_TOL, stop) ?: return null
            return sol.primal to scale
        }

        // Strict-margin passes: handles all bounded-ray open columns (e.g. QAFIRO) in 1-2 fast diagonal-QP solves.
        var bestMaxDeficit = initMaxDeficit
        var pass = 0
        while (pass < QP_DUAL_REPAIR_MAX_PASSES) {
            pass++
            if (stop()) return false
            val (u, scale) = buildAndSolveAux(
                workDuals, workATy, workATyMag, workATyTerms, workATySrcErr, workATyUnderflow, elastic = false,
            ) ?: break
            if (!applyCandidate(workDuals, u, scale)) break
            val (candViol, candMaxDef) = measureViolations(
                candDuals, candATy, candATyMag, candATyTerms, candATySrcErr, candATyUnderflow, candDeficits,
            )
            if (candViol == 0) {
                candDuals.copyInto(duals)
                return true
            }
            if (candMaxDef < bestMaxDeficit * QP_DUAL_REPAIR_PROGRESS_RATIO) {
                bestMaxDeficit = candMaxDef
                candDuals.copyInto(workDuals)
                candATy.copyInto(workATy)
                candATyMag.copyInto(workATyMag)
                candATyTerms.copyInto(workATyTerms)
                candATySrcErr.copyInto(workATySrcErr)
                candATyUnderflow.copyInto(workATyUnderflow)
            } else {
                break
            }
        }

        // Elastic fallback: allows flat recession rays to settle at exact zero while bounded columns stay interior.
        if (stop()) return false
        val (uElastic, scaleElastic) = buildAndSolveAux(
            workDuals, workATy, workATyMag, workATyTerms, workATySrcErr, workATyUnderflow, elastic = true,
        ) ?: return false
        if (!applyCandidate(workDuals, uElastic, scaleElastic)) return false
        val (eViol, _) = measureViolations(
            candDuals, candATy, candATyMag, candATyTerms, candATySrcErr, candATyUnderflow, null,
        )
        if (eViol == 0) {
            candDuals.copyInto(duals)
            return true
        }
        // Try snapping near-integer repaired multipliers for exact binary64 zero cancellation on flat rays.
        var anySnapped = false
        for (p in 0 until rVars) {
            val origRow = repairRows[p]
            val yi = candDuals[origRow]
            val whole = round(yi)
            if (whole.isFinite() && abs(yi - whole) <= QP_DUAL_REPAIR_WHOLE_SNAP_TOL * max(1.0, abs(yi))) {
                val row = problem.rows[origRow]
                val validSign = (!row.lower.isFinite() && whole <= 0.0) ||
                    (!row.upper.isFinite() && whole >= 0.0) ||
                    (row.lower.isFinite() && row.upper.isFinite())
                if (validSign && whole != yi) {
                    candDuals[origRow] = if (whole == 0.0) 0.0 else whole
                    anySnapped = true
                }
            }
        }
        if (anySnapped &&
            accumulateATy(problem, candDuals, candATy, candATyMag, candATyTerms, candATySrcErr, candATyUnderflow)
        ) {
            val (sViol, _) = measureViolations(
                candDuals, candATy, candATyMag, candATyTerms, candATySrcErr, candATyUnderflow, null,
            )
            if (sViol == 0) {
                candDuals.copyInto(duals)
                return true
            }
        }
        return false
    }

    @Suppress("NestedBlockDepth", "ReturnCount")
    private fun accumulateATy(
        problem: NumericalQpProblem,
        duals: DoubleArray,
        aTy: DoubleArray,
        aTyMag: DoubleArray,
        aTyTerms: IntArray,
        aTySrcErr: DoubleArray,
        aTyUnderflow: BooleanArray,
    ): Boolean {
        aTy.fill(0.0)
        aTyMag.fill(0.0)
        aTyTerms.fill(0)
        aTySrcErr.fill(0.0)
        aTyUnderflow.fill(false)
        for (i in problem.rows.indices) {
            val yi = duals[i]
            if (yi == 0.0) continue
            val absYi = abs(yi)
            val row = problem.rows[i]
            val cErrs = row.coeffSourceErr
            for (k in row.columns.indices) {
                val col = row.columns[k]
                val coeff = row.coefficients[k]
                val prod = coeff * yi
                if (!prod.isFinite()) return false
                if (coeff != 0.0 && abs(prod) < MIN_NORMAL) aTyUnderflow[col] = true
                aTy[col] += prod
                aTyMag[col] += abs(prod)
                aTyTerms[col]++
                if (cErrs != null) {
                    val ce = cErrs[k]
                    if (ce > 0.0) {
                        if (!ce.isFinite()) return false
                        val termErr = (ce * absYi).nextUp()
                        if (!termErr.isFinite()) return false
                        val prev = aTySrcErr[col]
                        aTySrcErr[col] = if (prev == 0.0) termErr else (prev + termErr).nextUp()
                        if (!aTySrcErr[col].isFinite()) return false
                    }
                }
            }
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun computeColRoundErr(
        gVal: Double,
        gMagVal: Double,
        gTermCount: Int,
        aTyVal: Double,
        aTyMagVal: Double,
        aTyTermCount: Int,
        aTyHadUnderflow: Boolean,
        cSrcErrVal: Double,
        aTySrcErrVal: Double,
    ): Double {
        val termCount = gTermCount + aTyTermCount + 2
        val colMag = gMagVal + aTyMagVal + abs(gVal) + abs(aTyVal)
        val base = if (gTermCount == 1 && aTyTermCount == 0 && !aTyHadUnderflow) {
            0.0
        } else {
            val scaled = (termCount * UNIT_ROUNDOFF * colMag).nextUp()
            if (aTyHadUnderflow) (scaled + MIN_NORMAL).nextUp() else scaled
        }
        var err = base
        if (cSrcErrVal > 0.0) err = if (err == 0.0) cSrcErrVal else (err + cSrcErrVal).nextUp()
        if (aTySrcErrVal > 0.0) err = if (err == 0.0) aTySrcErrVal else (err + aTySrcErrVal).nextUp()
        return err
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun residualIsZeroWithoutRounding(
        problem: NumericalQpProblem,
        psd: NumericalQpPsdDecomposition,
        duals: DoubleArray,
        blockOfVar: IntArray,
        localOfVar: IntArray,
        blockAlphas: Array<DoubleArray>,
        colRowIndex: ColumnRowIndex,
        col: Int,
    ): Boolean {
        if ((problem.linearCostSourceErr?.get(col) ?: 0.0) > 0.0) return false
        var acc = problem.linearCosts[col]
        if (!acc.isFinite()) return false
        val compIdx = blockOfVar[col]
        if (compIdx >= 0) {
            val block = psd.blocks[compIdx]
            val local = localOfVar[col]
            val alphas = blockAlphas[compIdx]
            for (p in 0 until block.rank) {
                val lv = block.factors[p][local]
                if (lv == 0.0) continue
                val dp = block.pivots[p]
                val alpha = alphas[p]
                val scale = dp * alpha
                if (!exactProductCheck(dp, alpha, scale)) return false
                val contrib = scale * lv
                if (!exactProductCheck(scale, lv, contrib)) return false
                val next = acc + contrib
                if (!twoSumExact(acc, contrib, next)) return false
                acc = next
            }
        }
        for (pos in colRowIndex.colPtr[col] until colRowIndex.colPtr[col + 1]) {
            val rowIdx = colRowIndex.rowIndices[pos]
            val yi = duals[rowIdx]
            if (yi == 0.0) continue
            val entryIdx = colRowIndex.entryIndices[pos]
            val row = problem.rows[rowIdx]
            if ((row.coeffSourceErr?.get(entryIdx) ?: 0.0) > 0.0) return false
            val coeff = row.coefficients[entryIdx]
            if (coeff == 0.0) continue
            val prod = coeff * yi
            if (!exactProductCheck(coeff, yi, prod)) return false
            val negProd = -prod
            val next = acc + negProd
            if (!twoSumExact(acc, negProd, next)) return false
            acc = next
        }
        return acc == 0.0
    }

    private fun twoSumExact(a: Double, b: Double, sum: Double): Boolean {
        if (!sum.isFinite()) return false
        val v = sum - a
        return (a - (sum - v)) + (b - v) == 0.0
    }

    private fun maxStepLength(
        n: Int,
        hasLo: BooleanArray,
        hasHi: BooleanArray,
        vL: DoubleArray,
        dvL: DoubleArray,
        vU: DoubleArray,
        dvU: DoubleArray,
        tau: Double,
    ): Double {
        var alpha = 1.0
        for (j in 0 until n) {
            if (hasLo[j] && dvL[j] < 0.0) {
                val step = -tau * vL[j] / dvL[j]
                if (step < alpha) alpha = step
            }
            if (hasHi[j] && dvU[j] < 0.0) {
                val step = -tau * vU[j] / dvU[j]
                if (step < alpha) alpha = step
            }
        }
        return alpha.coerceIn(0.0, 1.0)
    }

    private fun multiplyReducedHessian(
        hRows: IntArrayList,
        hCols: IntArrayList,
        hVals: ArrayList<Double>,
        x: DoubleArray,
        out: DoubleArray,
    ) {
        out.fill(0.0)
        for (k in 0 until hRows.size) {
            val r = hRows[k]
            val c = hCols[k]
            val v = hVals[k]
            out[r] += v * x[c]
            if (r != c) out[c] += v * x[r]
        }
    }

    private fun kktResiduals(
        nTotal: Int,
        mTotal: Int,
        hx: DoubleArray,
        cRed: DoubleArray,
        rowCols: Array<IntArray>,
        rowVals: Array<DoubleArray>,
        bRhs: DoubleArray,
        colToRows: Array<IntArrayList>,
        colToRowVals: Array<ArrayList<Double>>,
        x: DoubleArray,
        y: DoubleArray,
        zL: DoubleArray,
        zU: DoubleArray,
    ): Pair<Double, Double> {
        var maxP = 0.0
        var bNorm = 1.0
        for (rPos in 0 until mTotal) {
            var ax = 0.0
            val rc = rowCols[rPos]
            val rv = rowVals[rPos]
            for (k in rc.indices) ax += rv[k] * x[rc[k]]
            maxP = max(maxP, abs(ax - bRhs[rPos]))
            bNorm = max(bNorm, abs(bRhs[rPos]))
        }
        var maxD = 0.0
        var cNorm = 1.0
        for (j in 0 until nTotal) {
            var aTy = 0.0
            val rj = colToRows[j]
            val vj = colToRowVals[j]
            for (k in 0 until rj.size) aTy += vj[k] * y[rj[k]]
            maxD = max(maxD, abs(hx[j] + cRed[j] - aTy - zL[j] + zU[j]))
            cNorm = max(cNorm, abs(cRed[j]))
        }
        return (maxP / bNorm) to (maxD / cNorm)
    }

    private fun reconstructFullPrimal(
        nOrig: Int,
        origToFree: IntArray,
        varLower: DoubleArray,
        freeX: DoubleArray,
    ): DoubleArray = DoubleArray(nOrig) { j ->
        val f = origToFree[j]
        if (f >= 0) freeX[f] else varLower[j]
    }

    private fun reconstructFullRowDuals(
        numOrigRows: Int,
        activeRowIndices: IntArrayList,
        ySource: DoubleArray,
        offset: Int,
    ): DoubleArray {
        val fullY = DoubleArray(numOrigRows)
        for (rPos in 0 until activeRowIndices.size) {
            fullY[activeRowIndices[rPos]] = ySource[offset + rPos]
        }
        return fullY
    }

    private fun evaluateObjective(problem: NumericalQpProblem, x: DoubleArray): Double {
        var total = problem.constant + problem.hessian.quadraticForm(x)
        for (j in 0 until problem.numVars) {
            total += problem.linearCosts[j] * x[j]
        }
        return total
    }
}
