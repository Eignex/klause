package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import kotlin.test.assertNotNull

@InternalKlauseApi
fun exactColumn(
    lower: Long? = null,
    upper: Long? = null,
    integral: Boolean = true,
): ExactLpColumn = ExactLpColumn(
    ExactLpBounds(
        lower?.let { ExactLpSide(ExactLpNumber.of(it)) },
        upper?.let { ExactLpSide(ExactLpNumber.of(it)) },
    ),
    integral = integral,
)

@InternalKlauseApi
fun exactColumn(lower: ExactLpNumber, upper: ExactLpNumber? = null): ExactLpColumn =
    ExactLpColumn(ExactLpBounds(ExactLpSide(lower), upper?.let { ExactLpSide(it) }))

// One matrix column, listing its coefficient in every row from the first.
@InternalKlauseApi
fun exactEntries(vararg coefficients: Long): List<ExactLpEntry> =
    coefficients.mapIndexed { row, value -> ExactLpEntry(row, ExactLpNumber.of(value)) }

// `columns` lists the structural columns and then one slack for every row.
@InternalKlauseApi
fun exactModel(
    columns: List<ExactLpColumn>,
    rhs: LongArray = longArrayOf(),
    matrix: List<List<ExactLpEntry>> = List(columns.size - rhs.size) { emptyList() },
    rows: List<ExactLpRow> = List(rhs.size) { ExactLpRow() },
    costs: LongArray = LongArray(columns.size),
    objective: ExactLpObjective = ExactLpObjective(costs.map { ExactLpNumber.of(it) }),
): ExactLpModel = ExactLpModel(matrix, rhs.map { ExactLpNumber.of(it) }, columns, rows, objective)

@InternalKlauseApi
fun scopedRow(
    id: Long,
    vararg coefficients: Pair<Int, Long>,
    rhs: Long,
    logical: ExactLpColumn = exactColumn(0L),
    metadata: ExactLpRow = ExactLpRow(),
): LpScopedRow = LpScopedRow(
    id,
    coefficients.map { (column, value) -> column to ExactLpNumber.of(value) },
    ExactLpNumber.of(rhs),
    logical,
    metadata,
)

@InternalKlauseApi
fun guardedRow(literal: Int): ExactLpRow =
    ExactLpRow(global = false, premises = ExactLpPremises(emptyList(), listOf(literal)))

// One refinement of `state` for the solver that owns it, charged to that solver's own cache.
@InternalKlauseApi
fun LpScopedSolver.refine(
    state: LpExactState,
    limits: LpRefinementLimits,
    basis: Basis? = null,
    witness: ExactLpWitness? = null,
): LpRefinementResult = refineLp(
    assertNotNull(state.toWorkingModel()),
    LpRefinementRequest(this, refinementCache, limits),
    basis = basis,
    witness = witness,
)

@InternalKlauseApi
fun scopedLowerBoundModel(): ExactLpModel = exactModel(
    listOf(exactColumn(0L, 10L), exactColumn(0L)),
    matrix = listOf(exactEntries(-1L)),
    rhs = longArrayOf(-1L),
    costs = longArrayOf(1L, 0L),
)

// Compare independently built exact relaxations in the same coordinates.
@InternalKlauseApi
fun ExactLpModel.recentered(origins: List<ExactLpNumber>): ExactLpModel {
    require(origins.size == n)
    if (origins.indices.all { origins[it] == column(it).origin }) return this
    require(objective.constant.ieeeBits == null)
    val rhs = MutableList(m) { rhs(it) }
    val columns = MutableList(numVars) { column(it) }
    var constant = objective.constant.value
    for (j in origins.indices) {
        val column = columns[j]
        if (origins[j] == column.origin) continue
        require(origins[j].ieeeBits == null && column.origin.ieeeBits == null && objective.cost(j).ieeeBits == null)
        val delta = origins[j].value - column.origin.value
        for (entry in columnEntries(j)) {
            require(rhs[entry.row].ieeeBits == null && entry.number.ieeeBits == null)
            rhs[entry.row] = ExactLpNumber.of(rhs[entry.row].value - entry.number.value * delta)
        }
        constant += objective.cost(j).value * delta
        fun shift(side: ExactLpSide?): ExactLpSide? {
            require(side?.number?.ieeeBits == null)
            return side?.copy(number = ExactLpNumber.of(side.number.value - delta))
        }
        val bounds = ExactLpBounds(shift(column.bounds.lower), shift(column.bounds.upper))
        columns[j] = column.copy(bounds = bounds, origin = origins[j])
    }
    val shifted = ExactLpObjective(
        List(numVars) { objective.cost(it) }, ExactLpNumber.of(constant),
        objective.scale, objective.externalConstant, objective.sense,
    )
    return ExactLpModel(List(n) { columnEntries(it) }, rhs, columns, List(m) { row(it) }, shifted)
}
