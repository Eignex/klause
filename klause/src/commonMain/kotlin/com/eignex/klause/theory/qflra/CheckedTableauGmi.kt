package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.asFraction
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactBasisAuthority
import com.eignex.klause.lp.engine.ExactBasisDecline
import com.eignex.klause.lp.engine.ExactBasisLimits
import com.eignex.klause.lp.engine.ExactBasisMeter
import com.eignex.klause.lp.engine.ExactBasisPhase
import com.eignex.klause.lp.engine.ExactBasisStop
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LogicalBasisCore
import com.eignex.klause.lp.engine.LpExactCitedSide
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpExactSupport
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpScopedRows
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.exactBounds
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.floorDiv

internal class CheckedTableauGmi(
    val terms: ExactLpRowTerms,
    val bound: ExactLpNumber,
    val support: LpExactSupport,
)

internal class SmtGmiBasis private constructor(
    val basis: Basis,
    private val base: ExactLpModel,
    private val rows: LpScopedRows,
) {
    // Bounds can change while headings still address the same matrix. The derivation checks the current sides.
    fun addresses(state: LpExactState): Boolean = base === state.baseModel && rows === state.rows

    companion object {
        fun capture(result: FloatLpResult): SmtGmiBasis? = result.exactState?.takeIf { result.optimal }?.let {
            SmtGmiBasis(result.basis, it.baseModel, it.rows)
        }
    }
}

internal fun checkedTableauGmi(
    state: LpExactState,
    hint: SmtGmiBasis,
    point: List<BigFraction>,
    limits: ExactBasisLimits,
    stop: ExecutionControl,
    onCost: (Long, Long) -> Unit,
): CheckedTableauGmi? {
    if (!hint.addresses(state) || point.size < state.model.n || stop()) return null
    val projection = LpProjectionMeter(limits.factor.work, limits.factor.allocationBytes, stop)
    val model = state.ownerWorkingModel(projection)
    onCost(projection.work, projection.allocation)
    if (model == null) return null
    val meter = ExactBasisMeter(limits.copy(factor = limits.factor.copy(
        work = limits.factor.work - projection.work,
        allocationBytes = limits.factor.allocationBytes - projection.allocation,
    )), stop)
    var decline: ExactBasisDecline? = null
    return try {
        val authority = ExactBasisAuthority(model, hint.basis, meter)
        val separator = TableauGmiSeparation(state, authority)
        separator.separate(point)
    } catch (stopped: ExactBasisStop) {
        decline = stopped.reason
        null
    } finally {
        val cost = meter.snapshot(decline)
        onCost(cost.work, cost.allocation)
    }
}

private class TableauGmiSeparation(
    private val state: LpExactState,
    private var authority: ExactBasisAuthority,
) {
    private val meter = authority.meter
    private val model = state.model

    fun separate(point: List<BigFraction>): CheckedTableauGmi? {
        // The SMT LP keeps structural coordinates in source units.
        if (authority.origins.any { !it.isZero }) return null
        val slots = IntArrayList()
        for (slot in authority.headings.indices) {
            meter.charge()
            val column = authority.headings[slot]
            if (column < model.n && model.column(column).integral && !point[column].isInteger()) slots.add(slot)
        }
        if (slots.isEmpty()) return null
        val initial = authority
        val factors = LogicalBasisCore.build(initial, primalOnly = true) { null }
        for (index in 0 until slots.size) {
            authority = initial
            separateSlot(slots[index], factors, point)?.let { return it }
        }
        return null
    }

    private fun separateSlot(
        slot: Int,
        initialFactors: LogicalBasisCore,
        point: List<BigFraction>,
    ): CheckedTableauGmi? {
        var factors = initialFactors
        while (true) {
            meter.phase = ExactBasisPhase.DUAL
            meter.charge(model.m.toLong(), 64L + model.m * 8L)
            val unit = List(model.m) { if (it == slot) BigFraction.ONE else BigFraction.ZERO }
            val inverse = factors.solve(authority, unit, transpose = true, meter)
            meter.phase = ExactBasisPhase.VERIFICATION
            var freeColumn = -1
            verifyRow(authority.headings[slot], inverse, point) { freeColumn = it }?.let { return it }
            if (freeColumn < 0) return null
            val reseated = reseatFreeColumn(factors, slot, freeColumn) ?: return null
            authority = ExactBasisAuthority(authority.model, reseated, meter)
            factors = LogicalBasisCore.build(authority, primalOnly = true) { null }
        }
    }

    private fun reseatFreeColumn(factors: LogicalBasisCore, targetSlot: Int, freeColumn: Int): Basis? {
        meter.phase = ExactBasisPhase.PRIMAL
        val headings = authority.headings
        if (headings.indices.none { slot ->
                meter.charge()
                val bounds = model.column(headings[slot]).bounds
                slot != targetSlot && (bounds.lower != null || bounds.upper != null)
            }
        ) return null
        meter.charge(model.m.toLong(), 64L + model.m * 8L)
        val column = MutableList(model.m) { BigFraction.ZERO }
        for ((row, value) in authority.matrix[freeColumn]) column[row] = value
        val direction = factors.solve(authority, column, transpose = false, meter)
        val basics = factors.solve(authority, authority.primalRhs(), transpose = false, meter)
        for (slot in headings.indices) {
            meter.charge()
            if (slot == targetSlot || direction[slot].isZero) continue
            val leaving = headings[slot]
            val seated = tightStatus(leaving, basics[slot]) ?: continue
            // An exact nonzero pivot at a tight seat preserves the closure point and removes a free nonbasic column.
            meter.charge(model.numVars.toLong(), 64L + model.numVars * 8L)
            val nextHeadings = headings.copyOf().also { it[slot] = freeColumn }
            val nextStatuses = authority.statuses.copyOf().also {
                it[leaving] = seated
                it[freeColumn] = VarStatus.BASIC
            }
            return Basis(nextHeadings, nextStatuses, captureEligible = false)
        }
        return null
    }

    private fun tightStatus(column: Int, value: BigFraction): VarStatus? {
        val bounds = authority.model.exactBounds(column)
        return when {
            bounds.lower?.number?.value == value -> if (bounds.fixed) VarStatus.FIXED else VarStatus.AT_LOWER
            bounds.upper?.number?.value == value -> VarStatus.AT_UPPER
            else -> null
        }
    }

    private fun verifyRow(
        basic: Int,
        inverse: List<BigFraction>,
        point: List<BigFraction>,
        onFreeColumn: (Int) -> Unit,
    ): CheckedTableauGmi? {
        val rows = ArrayList<Pair<Int, ExactLpRow>>()
        var rhs = BigFraction.ZERO
        for (row in inverse.indices) {
            meter.charge()
            if (inverse[row].isZero) continue
            if (!state.rows.row(row).active) return null
            rows += row to model.row(row)
            rhs = meter.subtractProduct(rhs, inverse[row].negated(), authority.rhs[row])
        }
        val sides = ArrayList<LpExactCitedSide>()
        val deviations = ArrayList<TableauDeviation>()
        for (column in authority.statuses.indices) {
            val entries = authority.matrix[column]
            meter.charge(entries.size + 1L)
            var coefficient = BigFraction.ZERO
            for ((row, value) in entries) {
                if (!inverse[row].isZero) {
                    coefficient = meter.subtractProduct(coefficient, inverse[row].negated(), value)
                }
            }
            val status = authority.statuses[column]
            if (status == VarStatus.BASIC) {
                val expected = if (column == basic) BigFraction.ONE else BigFraction.ZERO
                if (coefficient != expected) return null
                continue
            }
            if (coefficient.isZero) continue
            if (status == VarStatus.FREE) {
                // Integral multiples of free integers can be included in the integral pivot expression.
                if (model.column(column).integral && coefficient.isInteger()) continue
                onFreeColumn(column)
                return null
            }
            val upper = status == VarStatus.AT_UPPER
            val seat = takeSide(column, upper, sides) ?: return null
            rhs = meter.subtractProduct(rhs, coefficient, seat)
            if (status == VarStatus.FIXED) {
                if (takeSide(column, true, sides) != seat) return null
            } else {
                meter.charge(bytes = 48L)
                deviations += TableauDeviation(column, seat, upper, if (upper) coefficient.negated() else coefficient)
            }
        }
        val fraction = fractionPart(rhs)
        if (fraction.isZero) return null
        return projectCut(fraction, deviations, rows, sides, point)
    }

    private fun takeSide(column: Int, upper: Boolean, sides: MutableList<LpExactCitedSide>): BigFraction? {
        val active = state.activeSide(column, upper) ?: return null
        val bounds = authority.model.exactBounds(column)
        val effective = if (upper) bounds.upper else bounds.lower
        val bound = active.side.number.value
        if (effective?.number?.value != bound || bound != authority.seats[column]) return null
        meter.charge(bytes = 48L)
        sides += LpExactCitedSide(column, upper, active.side, active.witness)
        return bound
    }

    private fun projectCut(
        fraction: BigFraction,
        deviations: List<TableauDeviation>,
        rows: List<Pair<Int, ExactLpRow>>,
        sides: List<LpExactCitedSide>,
        point: List<BigFraction>,
    ): CheckedTableauGmi? {
        val complement = meter.add(BigFraction.ONE, fraction.negated())
        meter.charge(model.numVars.toLong(), 64L + model.numVars * 8L)
        val weights = MutableList(model.numVars) { BigFraction.ZERO }
        val threshold = meter.subtractProduct(BigFraction.ZERO, fraction.negated(), complement)
        var bound = threshold.negated()
        for (deviation in deviations) {
            val (column, seat, upper) = deviation
            val weight = gmiWeight(model.column(column), seat, deviation.coefficient, fraction, complement)
            if (weight.isZero) continue
            val signed = if (upper) weight.negated() else weight
            weights[column] = signed.negated()
            bound = meter.subtractProduct(bound, signed, seat)
            if (column >= model.n) {
                val row = column - model.n
                bound = meter.subtractProduct(bound, signed.negated(), authority.rhs[row])
            }
        }
        oppositeSidesRefuting(threshold, deviations, weights)?.let { opposite ->
            return CheckedTableauGmi(
                ExactLpRowTerms.Empty, ExactLpNumber.of(-1L), LpExactSupport(state, rows, sides + opposite),
            )
        }
        var violation = bound.negated()
        val terms = ExactLpRowTerms.Builder()
        for (column in 0 until model.n) {
            val entries = authority.matrix[column]
            meter.charge(entries.size + 1L)
            var coefficient = weights[column]
            for ((row, value) in entries) {
                val logical = weights[model.n + row]
                if (!logical.isZero) coefficient = meter.subtractProduct(coefficient, logical, value)
            }
            if (coefficient.isZero) continue
            meter.charge(bytes = 48L)
            terms.add(column, ExactLpNumber.of(coefficient))
            violation = meter.subtractProduct(violation, coefficient.negated(), point[column])
        }
        meter.poll()
        if (violation.signum() <= 0) return null
        return CheckedTableauGmi(terms.build(), ExactLpNumber.of(bound), LpExactSupport(state, rows, sides))
    }

    private fun oppositeSidesRefuting(
        threshold: BigFraction,
        deviations: List<TableauDeviation>,
        weights: List<BigFraction>,
    ): List<LpExactCitedSide>? {
        var gap = threshold
        var strict = false
        val sides = ArrayList<LpExactCitedSide>()
        for ((column, seat, upper) in deviations) {
            meter.charge()
            val weight = weights[column]
            if (weight.isZero) continue
            val opposite = state.activeSide(column, !upper) ?: return null
            val bounds = authority.model.exactBounds(column)
            val effective = (if (upper) bounds.lower else bounds.upper) ?: return null
            if (effective.number != opposite.side.number) return null
            val endpoint = effective.number.value
            val distance = meter.add(endpoint, seat.negated())
            gap = meter.subtractProduct(gap, weight.negated(), distance)
            if (gap.signum() < 0) return null
            strict = strict || effective.strict
            meter.charge(bytes = 48L)
            sides += LpExactCitedSide(column, !upper, opposite.side, opposite.witness)
        }
        meter.poll()
        return sides.takeIf { gap.signum() > 0 || strict }
    }

    private fun gmiWeight(
        column: ExactLpColumn,
        seat: BigFraction,
        coefficient: BigFraction,
        fraction: BigFraction,
        complement: BigFraction,
    ): BigFraction {
        // Removing integer multiples of integral deviations preserves the fractional part of the equation.
        val adjusted = if (column.integral && seat.isInteger()) {
            val remainder = fractionPart(coefficient)
            if (remainder <= fraction) remainder else meter.add(remainder, BigFraction.ONE.negated())
        } else coefficient
        // The adjusted sum must reach f or -(1-f). Scaling the two directions gives the same cut threshold.
        val scale = if (adjusted.signum() < 0) fraction else complement.negated()
        return meter.subtractProduct(BigFraction.ZERO, adjusted, scale)
    }

    private fun fractionPart(value: BigFraction): BigFraction =
        meter.add(value, floorDiv(value.num, value.den).asFraction().negated())
}

private data class TableauDeviation(
    val column: Int,
    val seat: BigFraction,
    val upper: Boolean,
    val coefficient: BigFraction,
)
