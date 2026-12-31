package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.PollStride
import com.eignex.util.numbers.BigFraction

// Bench profiles look up this form by reflection.
@InternalKlauseApi
fun LpModel.authoritativeModel(): ExactLpModel? = authoritativeModel(ExecutionControl.Never)

// Stored normalized Long/IEEE data is authoritative; probe sides are absent, origins stay finite.
@InternalKlauseApi
fun LpModel.authoritativeModel(
    cancellation: ExecutionControl = ExecutionControl.Never,
    structuralColumn: ((Int) -> ExactLpColumn?)? = null,
): ExactLpModel? {
    if (cancellation()) return null
    exactState?.let { return it.model }
    if (!finiteExactInput(cancellation)) return null
    val stride = if (cancellation === ExecutionControl.Never) null else PollStride()
    val dv = doubleView
    val integralRows = logicalIntegrality(cancellation) ?: return null
    val compactScalars = if (dv == null) CompactAuthorityScalars() else null
    val pointers = dv?.colPtr ?: csc.colPtr
    return ExactLpModel.fromOwnedStorage(
        List(n) { column ->
            if (stride?.due() == true && cancellation()) return null
            buildList(pointers[column + 1] - pointers[column]) {
                if (compactScalars != null) {
                    forEachInColumn(column) { row, value ->
                        if (stride?.due() == true && cancellation()) return null
                        add(ExactLpEntry(row, compactScalars.value(value)))
                    }
                } else {
                    forEachInColumnD(column) { row, value ->
                        if (stride?.due() == true && cancellation()) return null
                        add(ExactLpEntry(row, ExactLpNumber.ofIeee(value)))
                    }
                }
            }
        },
        dv?.let { view ->
            List(m) { view.shifts.value.rhs(it)?.let(ExactLpNumber::of) ?: ExactLpNumber.ofIeee(view.rhs[it]) }
        } ?: List(m) { requireNotNull(compactScalars).value(rhs[it]) },
        List(numVars) { column ->
            if (stride?.due() == true && cancellation()) return null
            // The adapter validates prepared columns against this normalized layout before import.
            (if (column < n && dv == null) structuralColumn?.invoke(column) else null) ?: ExactLpColumn(
                authoritativeBounds(column),
                origin = if (column >= n) {
                    ExactLpNumber.of(0L)
                } else {
                    dv?.let { ExactLpNumber.ofIeee(it.loShift[column]) } ?: ExactLpNumber.of(loShift[column])
                },
                integral = if (column < n) !colContinuous[column] else integralRows[column - n],
                tag = if (column < n) tag[column] else -1,
            )
        },
        List(m) { row ->
            if (stride?.due() == true && cancellation()) return null
            ExactLpRow(
                rowGlobal[row],
                rowStrict[row],
                rowPremises[row]?.toExact(),
            )
        },
        ExactLpObjective(
            dv?.cost?.map(ExactLpNumber::ofIeee) ?: List(numVars) { requireNotNull(compactScalars).value(cost[it]) },
            dv?.let { view ->
                val exact = view.exactObjConstant()
                if (exact == exactDouble(view.objConstant)) {
                    ExactLpNumber.ofIeee(view.objConstant)
                } else {
                    ExactLpNumber.of(exact)
                }
            } ?: ExactLpNumber.of(objConstant),
            sense = sense,
        ),
    ).takeUnless { cancellation() }
}

private class CompactAuthorityScalars {
    private val values = arrayOfNulls<ExactLpNumber>(2 * COMPACT_AUTHORITY_SCALAR_RADIUS + 1)

    fun value(scalar: Long): ExactLpNumber {
        if (scalar < -COMPACT_AUTHORITY_SCALAR_RADIUS || scalar > COMPACT_AUTHORITY_SCALAR_RADIUS) {
            return ExactLpNumber.of(scalar)
        }
        val index = scalar.toInt() + COMPACT_AUTHORITY_SCALAR_RADIUS
        return values[index] ?: ExactLpNumber.of(scalar).also { values[index] = it }
    }
}

private fun LpModel.logicalIntegrality(cancellation: ExecutionControl): BooleanArray? {
    val stride = if (cancellation === ExecutionControl.Never) null else PollStride()
    val integral = BooleanArray(m) { true }
    if (doubleView == null) {
        // Integral coefficients, RHS and shifts leave only continuous participation to check.
        for (column in 0 until n) {
            if (stride?.due() == true && cancellation()) return null
            if (!colContinuous[column]) continue
            forEachInColumn(column) { row, value ->
                if (stride?.due() == true && cancellation()) return null
                if (value != 0L) integral[row] = false
            }
        }
        return integral
    }
    val rowOrigins = MutableList(m) { exactRhs(it) }
    for (column in 0 until n) {
        if (stride?.due() == true && cancellation()) return null
        forEachRationalColumn(column) { row, value ->
            if (stride?.due() == true && cancellation()) return null
            if (!value.isZero) {
                if (colContinuous[column] || !value.isInteger) integral[row] = false
                rowOrigins[row] += value * exactShift(column)
            }
        }
    }
    for (row in 0 until m) integral[row] = integral[row] && rowOrigins[row].isInteger
    return integral
}

private fun LpModel.authoritativeBounds(column: Int): ExactLpBounds = ExactLpBounds(
    if (hasFiniteLower(column)) {
        ExactLpSide(
            doubleView?.let { view ->
                view.shifts.value.lower(column)?.let(ExactLpNumber::of) ?: ExactLpNumber.ofIeee(view.lower[column])
            } ?: ExactLpNumber.of(lower[column]),
            strict = column >= n && rowStrict[column - n],
        )
    } else {
        null
    },
    if (hasFiniteUpper(column)) {
        ExactLpSide(
            doubleView?.let { view ->
                view.shifts.value.upper(column)?.let(ExactLpNumber::of) ?: ExactLpNumber.ofIeee(view.upper[column])
            } ?: ExactLpNumber.of(upper[column]),
        )
    } else {
        null
    },
)

@InternalKlauseApi
fun LpModel.exactShift(j: Int): BigFraction = exactState?.model?.column(j)?.origin?.value
    ?: doubleView?.let { exactDouble(it.loShift[j]) }
    ?: BigFraction.ofLong(loShift[j])

@InternalKlauseApi
fun LpModel.exactCost(j: Int): BigFraction = exactState?.model?.objective?.cost(j)?.value
    ?: doubleView?.let { exactDouble(it.cost[j]) }
    ?: BigFraction.ofLong(cost[j])

@InternalKlauseApi
fun LpModel.exactUpper(j: Int): BigFraction = exactState?.model?.column(j)?.bounds?.upper?.number?.value
    ?: doubleView?.exactUpper(j)
    ?: BigFraction.ofLong(upper[j])

@InternalKlauseApi
fun LpModel.exactRhs(i: Int): BigFraction = exactState?.model?.rhs(i)?.value
    ?: doubleView?.exactRhs(i)
    ?: BigFraction.ofLong(rhs[i])

@InternalKlauseApi
fun LpModel.exactConstant(): BigFraction = exactState?.model?.objective?.constant?.value
    ?: doubleView?.exactObjConstant()
    ?: BigFraction.ofLong(objConstant)

@InternalKlauseApi
fun LpModel.exactLower(j: Int): BigFraction = exactState?.model?.column(j)?.bounds?.lower?.number?.value
    ?: doubleView?.exactLower(j)
    ?: BigFraction.ofLong(lower[j])

@InternalKlauseApi
fun LpModel.exactBounds(j: Int): ExactLpBounds {
    exactState?.model?.let { return it.effectiveBounds(j) }
    val bounds = ExactLpBounds(
        if (hasFiniteLower(j)) ExactLpSide(ExactLpNumber.of(exactLower(j))) else null,
        if (hasFiniteUpper(j)) ExactLpSide(ExactLpNumber.of(exactUpper(j))) else null,
    )
    return if (j >= n && exactRowStrict(j - n) && bounds.lower?.number?.value?.isZero == true) {
        bounds.copy(lower = bounds.lower.copy(strict = true))
    } else {
        bounds
    }
}

@InternalKlauseApi
fun ExactLpModel.effectiveBounds(column: Int): ExactLpBounds {
    val bounds = column(column).bounds
    if (column < n || !row(column - n).strict) return bounds
    val lower = bounds.lower ?: return bounds
    return if (lower.number.value.isZero) bounds.copy(lower = lower.copy(strict = true)) else bounds
}

@InternalKlauseApi
fun LpModel.exactRowStrict(row: Int): Boolean = exactState?.model?.row(row)?.strict ?: rowStrict[row]

@InternalKlauseApi
fun LpModel.sourceObjective(value: BigFraction): BigFraction = exactState?.model?.objective?.let {
    value * it.scale.value.reciprocal() + it.externalConstant.value
} ?: value

@InternalKlauseApi
fun LpModel.finiteExactInput(cancellation: ExecutionControl = ExecutionControl.Never): Boolean {
    if (cancellation()) return false
    val stride = if (cancellation === ExecutionControl.Never) null else PollStride()
    if (exactState != null) return exactState.model.n == n && exactState.model.m == m
    if (n < 0 || m < 0 || n > Int.MAX_VALUE - m) return false
    if (colContinuous.size != n ||
        rowStrict.size != m || rowGlobal.size != m || rowPremises.size != m || tag.size != n || flippedRhs.size != m
    ) {
        return false
    }
    if (rowPremises.any {
            it != null && (
                it.vars.size != it.isUpper.size || it.vars.size != it.thresholds.size ||
                    it.vars.any { variable -> variable < 0 } || it.boolLits.any { literal -> literal < 0 }
                )
        }
    ) {
        return false
    }
    val dv = doubleView
    val pointers = dv?.colPtr ?: csc.colPtr
    val rows = dv?.rowIdx ?: csc.rowIdx
    val count = dv?.colVal?.size ?: csc.colVal.size
    if (pointers.size != n + 1 || pointers[0] != 0 || pointers[n] != count || rows.size != count) return false
    for (j in 0 until n) {
        if (stride?.due() == true && cancellation()) return false
        if (pointers[j] > pointers[j + 1] || pointers[j] < 0 || pointers[j + 1] > count) return false
        var previous = -1
        for (entry in pointers[j] until pointers[j + 1]) {
            if (stride?.due() == true && cancellation()) return false
            if (rows[entry] !in 0 until m || rows[entry] <= previous) return false
            previous = rows[entry]
        }
    }
    if (dv == null) {
        return rhs.size == m && cost.size == numVars && lower.size == numVars && hasLower.size == numVars &&
            upper.size == numVars && hasUpper.size == numVars && loShift.size == n &&
            (0 until numVars).all { !(hasLower[it] && hasUpper[it]) || lower[it] <= upper[it] }
    }
    if (dv.inexactCoefficients) return false
    return dv.rhs.size == m && dv.cost.size == numVars && dv.lower.size == numVars && dv.hasLower.size == numVars &&
        dv.upper.size == numVars && dv.hasUpper.size == numVars && dv.loShift.size == n &&
        dv.colVal.all { it.isFinite() } && dv.rhs.all { it.isFinite() } && dv.cost.all { it.isFinite() } &&
        dv.loShift.all { it.isFinite() } && dv.objConstant.isFinite() &&
        dv.lower.indices.all { !dv.hasLower[it] || dv.lower[it].isFinite() } &&
        dv.upper.indices.all { !dv.hasUpper[it] || dv.upper[it].isFinite() } &&
        (0 until numVars).all { !(dv.hasLower[it] && dv.hasUpper[it]) || dv.lower[it] <= dv.upper[it] }
}

@InternalKlauseApi
inline fun ExactLpModel.forEachRationalColumn(j: Int, action: (Int, BigFraction) -> Unit) {
    if (j >= n) action(j - n, BigFraction.ONE)
    else for (entry in columnEntries(j)) action(entry.row, entry.number.value)
}

@InternalKlauseApi
inline fun LpModel.forEachRationalColumn(j: Int, action: (Int, BigFraction) -> Unit) {
    if (j >= n) {
        action(j - n, BigFraction.ONE)
    } else {
        val source = exactState?.model
        if (source != null) {
            source.forEachRationalColumn(j, action)
            return
        }
        val dv = doubleView
        if (dv == null) {
            forEachInColumn(j) { row, a -> action(row, BigFraction.ofLong(a)) }
        } else {
            for (p in dv.colPtr[j] until dv.colPtr[j + 1]) action(dv.rowIdx[p], exactDouble(dv.colVal[p]))
        }
    }
}

@InternalKlauseApi
fun LpModel.hasIntegralObjective(): Boolean {
    if (!finiteExactInput()) return false
    exactState?.model?.let { source ->
        val scale = source.objective.scale.value.reciprocal()
        var constant = source.objective.constant.value * scale + source.objective.externalConstant.value
        for (j in 0 until numVars) {
            val c = source.objective.cost(j).value * scale
            if (c.isZero) continue
            if (j >= n || !source.column(j).integral || !c.isInteger) return false
            constant -= c * source.column(j).origin.value
        }
        return constant.isInteger
    }
    if (doubleView == null) return cost.indices.all { cost[it] == 0L || (it < n && !colContinuous[it]) }
    var sourceConstant = exactConstant()
    for (j in 0 until numVars) {
        val c = exactCost(j)
        if (c.isZero) continue
        if (j >= n || colContinuous[j] || !c.isInteger) return false
        sourceConstant -= c * exactShift(j)
    }
    return sourceConstant.isInteger
}
