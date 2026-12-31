package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import kotlin.math.abs

// Nonbasic variables are pinned to a finite bound, or to zero when free.
@InternalKlauseApi
enum class VarStatus {
    BASIC,

    AT_LOWER,

    AT_UPPER,

    FIXED,

    FREE,
}

// Where a column rests on one side of its box. An equality is recognized only where exact bounds back it.
internal fun LpModel.sideStatus(column: Int, upper: Boolean): VarStatus = when {
    exactState != null && fixed(column) -> VarStatus.FIXED
    upper -> VarStatus.AT_UPPER
    else -> VarStatus.AT_LOWER
}

internal fun VarStatus.allowsReducedCost(value: Double, tolerance: Double): Boolean = when (this) {
    VarStatus.AT_LOWER -> value >= -tolerance
    VarStatus.AT_UPPER -> value <= tolerance
    VarStatus.FREE -> abs(value) <= tolerance
    VarStatus.BASIC, VarStatus.FIXED -> true
}

// Whether a column with these sides can rest at this status. `fixed` is read only for a fixed seat.
@InternalKlauseApi
inline fun VarStatus.fits(lower: Boolean, upper: Boolean, fixed: () -> Boolean): Boolean = when (this) {
    VarStatus.BASIC -> true
    VarStatus.AT_LOWER -> lower
    VarStatus.AT_UPPER -> upper
    VarStatus.FIXED -> fixed()
    VarStatus.FREE -> !lower && !upper
}

@InternalKlauseApi
fun VarStatus.fits(bounds: ExactLpBounds): Boolean =
    fits(bounds.lower != null, bounds.upper != null) { bounds.fixed }

// Whether the headings are distinct and name every basic column.
@InternalKlauseApi
fun headingsMatchStatuses(headings: IntArray, statuses: Array<VarStatus>): Boolean =
    headings.distinct().size == headings.size && statuses.count { it == VarStatus.BASIC } == headings.size &&
        headings.all { it in statuses.indices && statuses[it] == VarStatus.BASIC }

// Branch-and-bound only tightens bounds, so a parent basis stays dual-feasible and a child re-optimizes with a few
// pivots instead of a cold solve.
@Suppress("LongParameterList")
@InternalKlauseApi
class Basis(
    // Position identifies the basis coordinate.
    val basicVars: IntArray,
    val status: Array<VarStatus>,
    // A solver projection can be valid while its original status declaration has no capture-v1 wire code.
    val captureEligible: Boolean = true,
    // Exact scaled dual steepest-edge weights γ_i = ||B⁻ᵀ e_i||₂² for rows 0 until weightPrefixRows.
    val dualWeights: DoubleArray? = null,
    val weightScaleVersion: Long = 0L,
    val weightPrefixRows: Int = basicVars.size,
    val weightPrefixCols: Int = status.size - basicVars.size,
    val residualBackoff: ResidualBackoffState? = null,
)

@InternalKlauseApi
fun Basis.validFor(model: ExactLpModel): Boolean =
    basicVars.size == model.m && status.size == model.numVars && headingsMatchStatuses(basicVars, status) &&
        status.indices.all { status[it].fits(model.column(it).bounds) }

// The basis itself when it fits `model`. If global cuts were appended after it was captured, it is extended with
// their slack columns. Null when neither gives a valid basis.
@InternalKlauseApi
fun Basis.adaptedTo(model: ExactLpModel): Basis? {
    if (validFor(model)) return this
    val prevRows = basicVars.size
    val prevVars = status.size
    val prevN = prevVars - prevRows
    if (prevN == model.n && prevRows < model.m) {
        val headings = IntArray(model.m) { i ->
            if (i < prevRows) basicVars[i] else model.n + i
        }
        val statuses = Array(model.numVars) { j ->
            if (j < prevVars) status[j] else VarStatus.BASIC
        }
        val extended = Basis(headings, statuses, captureEligible = false, residualBackoff = residualBackoff)
        if (extended.validFor(model)) return extended
    }
    return null
}

// Appended structural columns are zero in the previous rows; the appended rows' logicals complete a block
// triangular basis.
@InternalKlauseApi
fun Basis.extended(previous: ExactLpModel, next: ExactLpModel): Basis? {
    if (basicVars.size != previous.m || status.size != previous.numVars || next.n < previous.n ||
        next.m < previous.m || !headingsMatchStatuses(basicVars, status)
    ) {
        return null
    }
    fun remap(column: Int): Int = if (column < previous.n) column else column + next.n - previous.n
    fun seat(column: Int): VarStatus {
        val bounds = next.column(column).bounds
        return when {
            bounds.fixed -> VarStatus.FIXED
            bounds.upper != null && next.objective.cost(column).value.signum() < 0 -> VarStatus.AT_UPPER
            bounds.lower != null -> VarStatus.AT_LOWER
            bounds.upper != null -> VarStatus.AT_UPPER
            else -> VarStatus.FREE
        }
    }
    val headings = IntArray(next.m) { if (it < previous.m) remap(basicVars[it]) else next.n + it }
    val seats = Array(next.numVars, ::seat)
    for (column in status.indices) {
        val mapped = remap(column)
        val bounds = next.column(mapped).bounds
        seats[mapped] = when (val side = status[column]) {
            VarStatus.BASIC -> side
            VarStatus.AT_LOWER -> if (bounds.lower != null) side else seat(mapped)
            VarStatus.AT_UPPER -> if (bounds.upper != null) side else seat(mapped)
            VarStatus.FIXED -> if (bounds.fixed) side else seat(mapped)
            VarStatus.FREE -> seat(mapped)
        }
    }
    for (row in previous.m until next.m) seats[next.n + row] = VarStatus.BASIC
    val extendedWeights = dualWeights?.takeIf {
        it.size == weightPrefixRows && weightPrefixRows in 1..previous.m && weightPrefixCols <= previous.n
    }?.copyOf()
    return Basis(
        headings,
        seats,
        captureEligible = false,
        dualWeights = extendedWeights,
        weightScaleVersion = weightScaleVersion,
        weightPrefixRows = weightPrefixRows,
        weightPrefixCols = weightPrefixCols,
        residualBackoff = residualBackoff,
    ).takeIf { it.validFor(next) }
}

// The heading order is part of the factor contract; this declaration does not establish nonsingularity.
@InternalKlauseApi
class ExactLpBasis(headings: List<Int>, statuses: List<VarStatus>) {
    private val headings = headings.toList()
    private val statuses = statuses.toList()

    init {
        require(this.headings.distinct().size == this.headings.size) { "basis headings must be unique" }
        require(this.headings.all { it in this.statuses.indices }) { "basis heading outside columns" }
        require(this.statuses.indices.all { (it in this.headings) == (this.statuses[it] == VarStatus.BASIC) }) {
            "basis headings and basic statuses disagree"
        }
    }

    fun heading(position: Int): Int = headings[position]
    fun status(column: Int): VarStatus = statuses[column]

    fun validFor(model: ExactLpModel): Boolean {
        if (headings.size != model.m || statuses.size != model.numVars) return false
        return statuses.indices.all { j ->
            val bounds = model.column(j).bounds
            bounds.consistent && statuses[j].fits(bounds)
        }
    }
}
