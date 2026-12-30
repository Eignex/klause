package com.eignex.klause.arithmetic.quadratic

import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min

internal class QuadraticCandidates(private val control: QuadraticControl = QuadraticControl()) {
    fun stationary(model: QuadraticModel, activeRows: List<Int>): QuadraticStationaryCertificate? = control.operation {
        control.step()
        val rows = model.rows
        require(activeRows.distinct().size == activeRows.size && activeRows.all { it in rows.indices })
        val selected = rows.indices.filter { rows[it].relation == QuadraticRowRelation.EQ || it in activeRows }
        require(selected.size <= Int.MAX_VALUE - model.dimension - 1)
        val size = model.dimension + selected.size
        control.matrix(size + 1)
        val hessian = model.hessian
        val linear = model.linear
        val coefficients = rows.map { it.coefficients }
        val matrix = Array(size) { Array(size + 1) { BigFraction.ZERO } }
        for (i in 0 until model.dimension) {
            for (j in 0 until model.dimension) {
                control.step()
                matrix[i][j] = hessian[i][j]
            }
            for ((j, row) in selected.withIndex()) {
                control.step()
                matrix[i][model.dimension + j] = coefficients[row][i]
                matrix[model.dimension + j][i] = coefficients[row][i]
            }
            matrix[i][size] = linear[i].negated()
        }
        for ((j, row) in selected.withIndex()) {
            control.step()
            matrix[model.dimension + j][size] = rows[row].rhs
        }
        val solution = eliminate(matrix) ?: return@operation null
        val multipliers = MutableList(rows.size) { BigFraction.ZERO }
        for ((j, row) in selected.withIndex()) {
            control.step()
            multipliers[row] = solution[model.dimension + j]
        }
        control.poll()
        return@operation QuadraticStationaryCertificate(solution.take(model.dimension), multipliers)
    }

    fun proposeActiveRows(
        model: QuadraticModel, start: List<Double>, iterations: Int = 32,
    ): List<Int>? = control.operation(256) {
        control.step()
        require(start.size == model.dimension && iterations >= 0)
        val numeric = prepare(model, start) ?: return@operation null
        control.execution.pollingCost(start.size)
        val point = start.toDoubleArray()
        if (!improve(numeric, point, iterations)) return@operation null
        return@operation activeRows(numeric, point)
    }

    private fun prepare(model: QuadraticModel, start: List<Double>): NumericalProposal? {
        control.execution.pollingCost(model.dimension)
        val hessian = model.hessian.map { row ->
            control.execution.pollingCost(row.size)
            DoubleArray(row.size) { row[it].toDouble() }
        }
        val linear = model.linear.let { values -> DoubleArray(values.size) { values[it].toDouble() } }
        val rows = model.rows
        val coefficients = rows.map { row ->
            row.coefficients.let { values ->
                control.execution.pollingCost(values.size)
                DoubleArray(values.size) { values[it].toDouble() }
            }
        }
        val rhs = DoubleArray(rows.size) { rows[it].rhs.toDouble() }
        if (hessian.any { row -> row.any { !it.isFinite() } } || linear.any { !it.isFinite() } ||
            coefficients.any { row -> row.any { !it.isFinite() } } || rhs.any { !it.isFinite() } ||
            start.any { !it.isFinite() }
        )
            return null
        var norm = hessian.maxOfOrNull { row ->
            control.execution.pollingCost(row.size)
            var sum = 0.0
            for (value in row) sum += abs(value)
            sum
        } ?: 0.0
        for (row in coefficients) norm += 16.0 * dot(0.0, row, row)
        if (!norm.isFinite()) return null
        val step = 1.0 / max(1.0, norm)
        return NumericalProposal(hessian, linear, rows, coefficients, rhs, step)
    }

    private fun improve(numeric: NumericalProposal, point: DoubleArray, iterations: Int): Boolean {
        control.execution.pollingCost(point.size)
        val gradient = DoubleArray(point.size)
        repeat(iterations) {
            for (i in point.indices) gradient[i] = dot(numeric.linear[i], numeric.hessian[i], point)
            if (gradient.any { !it.isFinite() } || !penalize(numeric, point, gradient)) return false
            if (gradient.any { !it.isFinite() }) return false
            axpy(-numeric.step, gradient, point)
            if (point.any { !it.isFinite() }) return false
        }
        return true
    }

    private fun penalize(numeric: NumericalProposal, point: DoubleArray, gradient: DoubleArray): Boolean {
        for (j in numeric.rows.indices) {
            val residual = dot(-numeric.rhs[j], numeric.coefficients[j], point)
            if (!residual.isFinite()) return false
            if (numeric.rows[j].relation == QuadraticRowRelation.EQ || residual > 0.0) {
                val penalty = 16.0 * residual
                if (!penalty.isFinite()) return false
                axpy(penalty, numeric.coefficients[j], gradient)
            }
        }
        return true
    }

    private fun activeRows(numeric: NumericalProposal, point: DoubleArray): List<Int>? {
        val active = mutableListOf<Int>()
        for (j in numeric.rows.indices) {
            val residual = dot(-numeric.rhs[j], numeric.coefficients[j], point)
            if (!residual.isFinite()) return null
            if (numeric.rows[j].relation == QuadraticRowRelation.EQ || residual >= -1e-6) active += j
        }
        return active
    }

    private class NumericalProposal(
        val hessian: List<DoubleArray>,
        val linear: DoubleArray,
        val rows: List<QuadraticRow>,
        val coefficients: List<DoubleArray>,
        val rhs: DoubleArray,
        val step: Double,
    )

    private fun dot(initial: Double, left: DoubleArray, right: DoubleArray): Double {
        if (left.isEmpty()) return initial
        if (left.size == 1) control.step() else control.steps(left.size)
        var sum = 0.0
        for (i in left.indices) sum += left[i] * right[i]
        return initial + sum
    }

    private fun axpy(alpha: Double, source: DoubleArray, destination: DoubleArray) {
        if (source.isEmpty()) return
        if (source.size == 1) control.step() else control.steps(source.size)
        for (i in source.indices) destination[i] += alpha * source[i]
    }

    private fun eliminate(matrix: Array<Array<BigFraction>>): List<BigFraction>? {
        val size = matrix.size
        var row = 0
        val pivots = mutableListOf<Int>()
        for (column in 0 until size) {
            control.step()
            val pivot = (row until size).firstOrNull {
                control.step()
                !matrix[it][column].isZero
            } ?: continue
            val swap = matrix[row]
            matrix[row] = matrix[pivot]
            matrix[pivot] = swap
            val pivotRow = matrix[row]
            val scale = pivotRow[column].reciprocal()
            for (j in column..size) {
                val entry = pivotRow[j]
                if (entry.isZero) continue
                control.exactStep(entry, scale)
                pivotRow[j] = entry * scale
            }
            for (i in 0 until size) {
                if (i == row) continue
                val targetRow = matrix[i]
                val factor = targetRow[column]
                if (factor.isZero) {
                    control.step()
                    continue
                }
                for (j in column..size) {
                    val pivotEntry = pivotRow[j]
                    if (pivotEntry.isZero) continue
                    control.exactStep(targetRow[j], factor, pivotEntry)
                    targetRow[j] = targetRow[j] - factor * pivotEntry
                }
            }
            pivots += column
            row++
        }
        for (i in row until size) {
            control.step()
            if (!matrix[i][size].isZero) return null
        }
        val solution = MutableList(size) { BigFraction.ZERO }
        for ((i, column) in pivots.withIndex()) {
            control.step()
            solution[column] = matrix[i][size]
        }
        return solution
    }

    // Solves a convex [QuadraticModel] exactly by proposing active inequality sets from the numerical IPM and
    // refining them with exact rational KKT steps until [checker] certifies both PSD and primal-dual optimality.
    @Suppress("ReturnCount")
    fun solveConvexExact(
        model: QuadraticModel,
        checker: QuadraticCertification,
        singletonGuesses: Int,
    ): CheckedQuadraticOptimum? {
        if (!checker.positiveSemidefinite(model)) return null
        val hasInequality = model.rows.any { it.relation == QuadraticRowRelation.LE }
        if (!hasInequality) {
            val stationary = stationary(model, emptyList()) ?: return null
            val bound = checker.bound(model, stationary, psdVerified = true) ?: return null
            return checker.optimum(bound)
        }
        val visited = HashSet<List<Int>>()
        val refinedSeeds = buildList {
            addAll(proposeIpmActiveRows(model))
            proposeActiveRows(model, List(model.dimension) { 0.0 })
                ?.filter { model.rows[it].relation == QuadraticRowRelation.LE }
                ?.let(::add)
            add(emptyList())
        }.distinct()
        for (seed in refinedSeeds) {
            refineActiveSet(model, checker, seed, visited, QP_EXACT_ACTIVE_SET_MAX_STEPS)?.let { return it }
        }
        var checkedSingletons = 0
        for (row in model.rows.indices) {
            if (checkedSingletons >= singletonGuesses) break
            if (model.rows[row].relation != QuadraticRowRelation.LE) continue
            checkedSingletons++
            refineActiveSet(model, checker, listOf(row), visited, maxSteps = 1)?.let { return it }
        }
        return null
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun refineActiveSet(
        model: QuadraticModel,
        checker: QuadraticCertification,
        initial: List<Int>,
        visited: MutableSet<List<Int>>,
        maxSteps: Int,
    ): CheckedQuadraticOptimum? {
        var working = initial.filter { model.rows[it].relation == QuadraticRowRelation.LE }.distinct().sorted()
        repeat(maxSteps) {
            control.poll()
            if (!visited.add(working)) return null
            val candidate = stationary(model, working) ?: return null
            val point = candidate.anchor
            var mostViolatedRow = -1
            var mostViolatedAmount = BigFraction.ZERO
            var strictViolated = false
            for (r in model.rows.indices) {
                val row = model.rows[r]
                if (row.relation == QuadraticRowRelation.EQ) continue
                val residual = exactResidual(row, point)
                val sign = residual.signum()
                if (row.relation == QuadraticRowRelation.LT) {
                    if (sign >= 0) strictViolated = true
                } else if (sign > 0 && residual > mostViolatedAmount) {
                    mostViolatedAmount = residual
                    mostViolatedRow = r
                }
            }
            var mostNegativeRow = -1
            var mostNegativeMultiplier = BigFraction.ZERO
            for (r in working) {
                val mult = candidate.multipliers[r]
                if (mult.signum() < 0 && mult < mostNegativeMultiplier) {
                    mostNegativeMultiplier = mult
                    mostNegativeRow = r
                }
            }
            if (mostViolatedRow < 0 && mostNegativeRow < 0) {
                if (strictViolated) return null
                val bound = checker.bound(model, candidate, psdVerified = true) ?: return null
                return checker.optimum(bound)
            }
            working = if (mostViolatedRow >= 0) {
                (working + mostViolatedRow).sorted()
            } else {
                working.filter { it != mostNegativeRow }
            }
        }
        return null
    }

    private fun exactResidual(row: QuadraticRow, point: List<BigFraction>): BigFraction {
        var sum = row.rhs.negated()
        val coeffs = row.coefficients
        for (i in coeffs.indices) {
            val c = coeffs[i]
            val p = point[i]
            if (c.isZero || p.isZero) {
                control.step()
                continue
            }
            control.exactStep(c, p)
            sum += c * p
        }
        return sum
    }

    // Uses the numerical primal-dual IPM to suggest tight LE active sets; exact arithmetic certifies or rejects them.
    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    internal fun proposeIpmActiveRows(model: QuadraticModel): List<List<Int>> {
        val n = model.dimension
        if (n == 0 || model.rows.none { it.relation == QuadraticRowRelation.LE }) return emptyList()
        val stop = control.execution.cancellation
        if (stop()) return emptyList()
        val hRows = IntArrayList()
        val hCols = IntArrayList()
        val hVals = ArrayList<Double>()
        val hessian = model.hessian
        for (i in 0 until n) {
            control.step()
            val row = hessian[i]
            for (j in i until n) {
                val entry = row[j]
                if (entry.isZero) continue
                val d = entry.toDouble()
                if (!d.isFinite()) return emptyList()
                hRows.add(i)
                hCols.add(j)
                hVals.add(d)
            }
        }
        val linear = DoubleArray(n) { i ->
            control.step()
            val d = model.linear[i].toDouble()
            if (!d.isFinite()) return emptyList()
            d
        }
        val constant = model.constant.toDouble()
        if (!constant.isFinite()) return emptyList()
        val varLower = DoubleArray(n) { Double.NEGATIVE_INFINITY }
        val varUpper = DoubleArray(n) { Double.POSITIVE_INFINITY }
        val ipmRows = ArrayList<NumericalQpLinearRow>()
        val modelRowToIpmRow = IntArray(model.rows.size) { -1 }
        val rowNorms = DoubleArray(model.rows.size)
        val rowCols = arrayOfNulls<IntArray>(model.rows.size)
        val rowCoeffs = arrayOfNulls<DoubleArray>(model.rows.size)
        val rowRhs = DoubleArray(model.rows.size)
        for (r in model.rows.indices) {
            control.step()
            val row = model.rows[r]
            val rhs = row.rhs.toDouble()
            if (!rhs.isFinite()) return emptyList()
            rowRhs[r] = rhs
            val cols = IntArrayList()
            val vals = ArrayList<Double>()
            val coeffs = row.coefficients
            var maxAbs = 0.0
            for (j in 0 until n) {
                val entry = coeffs[j]
                if (entry.isZero) continue
                val d = entry.toDouble()
                if (!d.isFinite()) return emptyList()
                cols.add(j)
                vals.add(d)
                val absVal = abs(d)
                if (absVal > maxAbs) maxAbs = absVal
            }
            val cArr = cols.toIntArray()
            val vArr = vals.toDoubleArray()
            rowCols[r] = cArr
            rowCoeffs[r] = vArr
            rowNorms[r] = max(1.0, max(maxAbs, abs(rhs)))
            if (cArr.isEmpty()) continue
            if (cArr.size == 1) {
                val col = cArr[0]
                val coeff = vArr[0]
                val bound = rhs / coeff
                if (!bound.isFinite()) return emptyList()
                if (row.relation == QuadraticRowRelation.EQ) {
                    varLower[col] = max(varLower[col], bound)
                    varUpper[col] = min(varUpper[col], bound)
                } else if (coeff > 0.0) {
                    varUpper[col] = min(varUpper[col], bound)
                } else {
                    varLower[col] = max(varLower[col], bound)
                }
            } else {
                modelRowToIpmRow[r] = ipmRows.size
                val lo = if (row.relation == QuadraticRowRelation.EQ) rhs else Double.NEGATIVE_INFINITY
                ipmRows.add(NumericalQpLinearRow(cArr, vArr, lo, rhs))
            }
        }
        val sparseH = SparseSymmetricMatrix(n, hRows.toIntArray(), hCols.toIntArray(), hVals.toDoubleArray())
        val psd = (NumericalConvexQpSolver.checkConvexity(sparseH, stop) as? NumericalQpPsdCheck.Convex)
            ?.decomposition ?: return emptyList()
        val problem = NumericalQpProblem(n, sparseH, linear, constant, varLower, varUpper, ipmRows)
        val solution = NumericalConvexQpSolver.solve(problem, psd, QP_IPM_DEFAULT_TOL, stop) ?: return emptyList()
        val x = solution.primal
        if (x.any { !it.isFinite() }) return emptyList()
        val strictSet = ArrayList<Int>()
        val tightSet = ArrayList<Int>()
        val looseSet = ArrayList<Int>()
        for (r in model.rows.indices) {
            if (model.rows[r].relation != QuadraticRowRelation.LE) continue
            val cArr = rowCols[r] ?: continue
            val vArr = rowCoeffs[r] ?: continue
            var activity = 0.0
            for (k in cArr.indices) activity += vArr[k] * x[cArr[k]]
            val scaledResidual = (activity - rowRhs[r]) / rowNorms[r]
            if (!scaledResidual.isFinite()) continue
            val ipmIdx = modelRowToIpmRow[r]
            val dualActive = ipmIdx >= 0 && abs(solution.rowDuals[ipmIdx]) > QP_EXACT_IPM_ACTIVE_DUAL_TOL
            if (scaledResidual >= -QP_EXACT_IPM_STRICT_RESIDUAL_TOL ||
                (scaledResidual >= -QP_EXACT_IPM_TIGHT_RESIDUAL_TOL && dualActive)
            ) {
                strictSet.add(r)
            }
            if (scaledResidual >= -QP_EXACT_IPM_TIGHT_RESIDUAL_TOL) tightSet.add(r)
            if (scaledResidual >= -QP_EXACT_IPM_LOOSE_RESIDUAL_TOL) looseSet.add(r)
        }
        return listOf(strictSet, tightSet, looseSet).distinct()
    }
}
