package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.numbers.BIG_ONE

private const val COMPACT_AUTHORITY_SCALAR_RADIUS = 8

// Stored normalized Long/IEEE data is authoritative; probe sides are absent, origins stay finite.
internal fun LpModel.authoritativeModel(): ExactLpModel? = authoritativeModel(null)

internal fun LpModel.authoritativeModel(
    structuralColumn: ((Int) -> ExactLpColumn?)?,
): ExactLpModel? = authoritativeModel(ExecutionControl.Never, structuralColumn)

internal fun LpModel.authoritativeModel(
    cancellation: ExecutionControl,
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
                if (colContinuous[column] || value.den != BIG_ONE) integral[row] = false
                rowOrigins[row] += value * exactShift(column)
            }
        }
    }
    for (row in 0 until m) integral[row] = integral[row] && (rowOrigins[row].den == BIG_ONE)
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
