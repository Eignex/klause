package com.eignex.klause.arithmetic.quadratic

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class QuadraticCertification(private val control: QuadraticControl = QuadraticControl()) {
    private val half = BigFraction.ofLong(2).reciprocal()

    fun evaluate(model: QuadraticModel, point: List<BigFraction>): BigFraction = control.operation {
        control.step()
        require(point.size == model.dimension)
        val hessian = model.hessian
        var value = model.constant + control.dot(model.linear, point)
        for (i in point.indices) {
            control.step()
            val pi = point[i]
            if (pi.isZero) continue
            val row = hessian[i]
            for (j in point.indices) {
                val hij = row[j]
                val pj = point[j]
                if (hij.isZero || pj.isZero) continue
                control.exactStep(pi, hij, pj)
                value += half * pi * hij * pj
            }
        }
        return@operation value
    }

    fun feasible(model: QuadraticModel, point: List<BigFraction>): Boolean =
        point.size == model.dimension && feasible(model.rows, point)

    fun feasible(rows: List<QuadraticRow>, point: List<BigFraction>): Boolean = control.operation {
        control.step()
        return@operation rows.all { it.relation.holds((control.dot(it.coefficients, point) - it.rhs).signum()) }
    }

    fun bound(
        model: QuadraticModel,
        certificate: QuadraticStationaryCertificate,
        psdVerified: Boolean = false,
    ): CheckedQuadraticBound? =
        control.operation {
            control.step()
            val point = certificate.anchor
            val multipliers = certificate.multipliers
            val rows = model.rows
            val hessian = model.hessian
            val linear = model.linear
            if (point.size != model.dimension || multipliers.size != rows.size) return@operation null
            if (!psdVerified && !positiveSemidefinite(model)) return@operation null
            for (i in rows.indices) {
                control.step()
                if (rows[i].relation != QuadraticRowRelation.EQ && multipliers[i].signum() < 0) return@operation null
            }
            val rowCoeffs = List(rows.size) { rows[it].coefficients }
            for (i in point.indices) {
                var gradient = linear[i] + control.dot(hessian[i], point)
                for (j in rows.indices) {
                    val mult = multipliers[j]
                    if (mult.isZero) continue
                    val coefficient = rowCoeffs[j][i]
                    if (coefficient.isZero) continue
                    control.exactStep(mult, coefficient)
                    gradient += mult * coefficient
                }
                if (!gradient.isZero) return@operation null
            }
            var value = evaluate(model, point)
            for (i in rows.indices) {
                val mult = multipliers[i]
                if (mult.isZero) continue
                control.exactStep(mult)
                value += mult * (control.dot(rowCoeffs[i], point) - rows[i].rhs)
            }
            control.poll()
            return@operation CheckedQuadraticBound(model, value, certificate)
        }

    fun optimum(bound: CheckedQuadraticBound): CheckedQuadraticOptimum? = control.operation {
        val point = bound.certificate.anchor
        if (!feasible(bound.model, point) || evaluate(bound.model, point) != bound.value) return@operation null
        control.poll()
        return@operation CheckedQuadraticOptimum(bound)
    }

    fun isImprovingRay(
        model: QuadraticModel,
        base: List<BigFraction>,
        direction: List<BigFraction>,
    ): Boolean = control.operation {
        control.step()
        if (direction.size != model.dimension || !feasible(model, base)) return@operation false
        for (row in model.rows) {
            val slope = control.dot(row.coefficients, direction)
            if (row.relation == QuadraticRowRelation.EQ && !slope.isZero) return@operation false
            if (row.relation != QuadraticRowRelation.EQ && slope.signum() > 0) return@operation false
        }
        val hessian = model.hessian
        var curvature = BigFraction.ZERO
        var slope = control.dot(model.linear, direction)
        for (i in direction.indices) {
            control.exactStep(direction[i])
            curvature += direction[i] * control.dot(hessian[i], direction)
            slope += direction[i] * control.dot(hessian[i], base)
        }
        if (curvature.signum() > 0 || (curvature.isZero && slope.signum() >= 0)) return@operation false
        control.poll()
        true
    }

    fun positiveSemidefinite(model: QuadraticModel): Boolean = control.operation {
        control.matrix(model.dimension)
        val matrix = model.hessian.map { it.toMutableList() }
        for (i in matrix.indices) {
            control.step()
            val pivot = matrix[i][i]
            if (pivot.signum() < 0) return@operation false
            if (pivot.isZero) {
                for (j in i + 1 until matrix.size) {
                    control.step()
                    if (!matrix[i][j].isZero) return@operation false
                }
            } else {
                val invPivot = pivot.reciprocal()
                for (j in i + 1 until matrix.size) {
                    control.step()
                    val mji = matrix[j][i]
                    if (mji.isZero) continue
                    val factor = mji * invPivot
                    for (k in j until matrix.size) {
                        val mik = matrix[i][k]
                        if (mik.isZero) continue
                        control.exactStep(matrix[j][k], mji, mik, pivot)
                        val entry = matrix[j][k] - factor * mik
                        matrix[j][k] = entry
                        matrix[k][j] = entry
                    }
                }
            }
        }
        control.poll()
        return@operation true
    }
}
