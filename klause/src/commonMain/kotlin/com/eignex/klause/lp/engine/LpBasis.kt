package com.eignex.klause.lp.engine

import kotlin.math.abs

// Nonbasic variables are pinned to a finite bound, or to zero when free.
internal enum class VarStatus {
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

// Branch-and-bound only tightens bounds, so a parent basis stays dual-feasible and a child re-optimizes with a few
// pivots instead of a cold solve.
@Suppress("LongParameterList")
internal class Basis(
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

internal fun Basis.validFor(model: ExactLpModel): Boolean {
    if (basicVars.size != model.m || status.size != model.numVars || basicVars.distinct().size != model.m ||
        status.count { it == VarStatus.BASIC } != model.m ||
        basicVars.any { it !in status.indices || status[it] != VarStatus.BASIC }
    ) {
        return false
    }
    return status.indices.all { column ->
        val bounds = model.column(column).bounds
        when (status[column]) {
            VarStatus.BASIC -> true
            VarStatus.AT_LOWER -> bounds.lower != null
            VarStatus.AT_UPPER -> bounds.upper != null
            VarStatus.FIXED -> bounds.fixed
            VarStatus.FREE -> bounds.lower == null && bounds.upper == null
        }
    }
}

// The basis itself when it fits `model`. If global cuts were appended after it was captured, it is extended with
// their slack columns. Null when neither gives a valid basis.
internal fun Basis.adaptedTo(model: ExactLpModel): Basis? {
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
internal fun Basis.extended(previous: ExactLpModel, next: ExactLpModel): Basis? {
    if (basicVars.size != previous.m || status.size != previous.numVars || next.n < previous.n ||
        next.m < previous.m || basicVars.distinct().size != previous.m ||
        status.count { it == VarStatus.BASIC } != previous.m ||
        basicVars.any { it !in status.indices || status[it] != VarStatus.BASIC }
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

internal enum class ExactLpStatus { BASIC, AT_LOWER, AT_UPPER, FIXED, FREE }

// The heading order is part of the factor contract; this declaration does not establish nonsingularity.
internal class ExactLpBasis(headings: List<Int>, statuses: List<ExactLpStatus>) {
    private val headings = headings.toList()
    private val statuses = statuses.toList()

    init {
        require(this.headings.distinct().size == this.headings.size) { "basis headings must be unique" }
        require(this.headings.all { it in this.statuses.indices }) { "basis heading outside columns" }
        require(this.statuses.indices.all { (it in this.headings) == (this.statuses[it] == ExactLpStatus.BASIC) }) {
            "basis headings and basic statuses disagree"
        }
    }

    fun heading(position: Int): Int = headings[position]
    fun status(column: Int): ExactLpStatus = statuses[column]

    fun validFor(model: ExactLpModel): Boolean {
        if (headings.size != model.m || statuses.size != model.numVars) return false
        return statuses.indices.all { j ->
            val bounds = model.column(j).bounds
            bounds.consistent && when (statuses[j]) {
                ExactLpStatus.BASIC -> true
                ExactLpStatus.AT_LOWER -> bounds.lower != null
                ExactLpStatus.AT_UPPER -> bounds.upper != null
                ExactLpStatus.FIXED -> bounds.fixed
                ExactLpStatus.FREE -> bounds.lower == null && bounds.upper == null
            }
        }
    }
}
