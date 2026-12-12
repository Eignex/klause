package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.indicatedLinearForm
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.complemented
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.exactForm
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.ExactRealPoint
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.withMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.uuid.Uuid

internal class NumericalLinearModel private constructor(
    val problem: Problem,
    val context: SourceProofContext,
    val costs: List<BigFraction>,
    val constant: BigFraction,
    val columns: List<ExactLpColumn>,
    private val groups: List<RowGroup>,
    private val clauses: List<Clause>,
) {
    fun coordinate(integer: Int) = SourceCoordinate(SourceCoordinate.Kind.Integer, integer)

    fun rejectsBooleanPrefix(condition: SourceCondition, stop: ExecutionControl): Boolean? {
        if (clauses.isEmpty()) return false
        val truth = condition.bools
        for (clause in clauses) {
            val violated = clause.literals.all { literal ->
                if (stop()) return null
                truth[Lit.variable(literal)] == !Lit.isPositive(literal)
            }
            if (violated) return true
        }
        return false
    }

    // The branch LP leaves an indicator row out until its discrete premise is established by the box.
    fun indicatorStates(condition: SourceCondition, stop: ExecutionControl): List<IndicatorState>? {
        val states = ArrayList<IndicatorState>()
        for (group in groups) {
            if (stop()) return null
            val indicator = group.indicator ?: continue
            val id = indicator.first
            val value = indicator.second
            val lower = integerLower(id, condition)
            val upper = integerUpper(id, condition)
            states += when {
                (lower != null && lower > value) || (upper != null && upper < value) -> IndicatorState.Inactive
                lower == value && upper == value -> IndicatorState.Active
                else -> IndicatorState.Open
            }
        }
        return states
    }

    fun indicatorSplit(condition: SourceCondition, states: List<IndicatorState>): Pair<SourceCoordinate, BigFraction>? {
        var index = 0
        for (group in groups) {
            val (id, value) = group.indicator ?: continue
            if (states[index++] != IndicatorState.Open) continue
            return coordinate(id) to if (integerLower(id, condition) == value) value else value - BigFraction.ONE
        }
        return null
    }

    fun rows(
        condition: SourceCondition,
        indicators: List<IndicatorState>,
        stop: ExecutionControl,
    ): List<ExactRationalInequality>? {
        val rows = ArrayList<ExactRationalInequality>()
        val booleans = condition.bools
        var indicator = 0
        for (group in groups) {
            if (stop()) return null
            if (group.indicator != null && indicators[indicator++] != IndicatorState.Active) continue
            val selector = group.selector
            val members = if (selector == null) group.rows else
                listOf(group.rows.getOrNull(selector.select(booleans)) ?: return null)
            for (row in members) {
                if (stop()) return null
                row.emit(booleans, rows)
            }
        }
        return rows
    }

    fun hasInvalidChoice(condition: SourceCondition): Boolean {
        val booleans = condition.bools
        return groups.any { group -> group.selector?.select(booleans)?.let { it !in group.rows.indices } == true }
    }

    // FlatZinc integer and Boolean rows are discrete, even when the float rows read a tolerance.
    fun checksDiscreteRows(sample: Sample, stop: ExecutionControl): Boolean {
        val point = ExactRealPoint(sample, checkNotNull(sample.exactReals))
        for (group in groups) {
            if (stop()) return false
            if (group.hasRealColumns) continue
            val indicator = group.indicator
            if (indicator != null &&
                BigFraction.of(sample.exactIntValue(indicator.first), BIG_ONE) != indicator.second
            ) continue
            fun holds(row: SelectedRow): Boolean =
                row.form.comparison(row.active(sample::boolValue), sample::boolValue).holdsAt(point)
            if (group.selector == null) {
                if (!group.rows.all(::holds)) return false
            } else if (!group.rows.any(::holds)) return false
        }
        return true
    }

    fun integerLower(id: Int, condition: SourceCondition): BigFraction? {
        val declared = columns[problem.numRealVars + id].bounds.lower?.number?.value
        val branch = condition.boundValue(coordinate(id), upper = false)
        return if (declared != null && (branch == null || declared > branch)) declared else branch
    }

    fun integerUpper(id: Int, condition: SourceCondition): BigFraction? {
        val declared = columns[problem.numRealVars + id].bounds.upper?.number?.value
        val branch = condition.boundValue(coordinate(id), upper = true)
        return if (declared != null && (branch == null || declared < branch)) declared else branch
    }

    enum class IndicatorState { Inactive, Open, Active }

    private class Selector(val first: Int, val bits: Int) {
        fun select(booleans: Map<Int, Boolean>): Int {
            var selected = 0
            for (bit in 0 until bits) {
                if (booleans.getValue(first + bit)) selected = selected or (1 shl bit)
            }
            return selected
        }
    }

    private class RowGroup(
        val rows: List<SelectedRow>,
        val selector: Selector?,
        val indicator: Pair<Int, BigFraction>?,
        val hasRealColumns: Boolean,
    )

    private class SelectedRow(
        row: LinearRow,
        realColumns: Int,
        private val side: Selector?,
        private val margin: BigFraction,
    ) {
        val form = row.exactForm(realColumns)
        private val activator = row.activator

        fun active(value: (Int) -> Boolean): Boolean = activator == LinearRow.ALWAYS || value(activator)

        fun emit(booleans: Map<Int, Boolean>, rows: MutableList<ExactRationalInequality>) {
            val truth = booleans::getValue
            val comparison = form.comparison(active(truth), truth)
            val stated = when {
                !margin.isZero -> comparison.withMargin(margin)
                comparison.strict && !comparison.hasReals &&
                    (comparison.op == LinearOp.LE || comparison.op == LinearOp.GE) ->
                    comparison.withMargin(BigFraction.ONE)
                else -> comparison
            }
            val direction = side?.select(booleans)?.let { if (it == 0) LinearOp.LE else LinearOp.GE }
            stated.rowsInto(rows, direction, retainConstant = true)
        }
    }

    companion object {
        fun capture(
            request: OpenTheoryRequest,
            problem: Problem,
            funding: SourceLpFunding,
            stop: ExecutionControl,
        ): NumericalLinearModel? = capture(problem, request.minimizedObjective, funding, stop, rangedIndicators = false)

        fun captureRepair(
            problem: Problem,
            objective: LinearObjective?,
            funding: SourceLpFunding,
            stop: ExecutionControl,
        ): NumericalLinearModel? = capture(problem, objective, funding, stop, rangedIndicators = true)

        private fun capture(
            problem: Problem,
            objective: LinearObjective?,
            funding: SourceLpFunding,
            stop: ExecutionControl,
            rangedIndicators: Boolean,
        ): NumericalLinearModel? {
            val groups = ArrayList<RowGroup>()
            val clauses = ArrayList<Clause>()
            var booleans = problem.numBoolVars
            val usedBooleans = BooleanArray(booleans)
            val margin = problem.semantics.effective.feasibilityTolerance.strictMargin()
            fun selector(choices: Int): Selector? {
                if (choices < 2) return null
                val bits = Int.SIZE_BITS - (choices - 1).countLeadingZeroBits()
                if (booleans > Int.MAX_VALUE - bits) return null
                return Selector(booleans, bits).also { booleans += bits }
            }
            for (factor in problem.factors) {
                if (stop() || funding.paused) return null
                val variables = factor.variables
                for (id in variables.boolVars) usedBooleans[id] = true
                if (factor is Clause) {
                    clauses += factor
                    continue
                }
                val indicator = if (rangedIndicators || factor is LinearIndicator) factor.indicatedLinearForm else null
                val form = indicator?.form ?: factor.linearForm ?: return null
                if (form is LinearForm.Relaxation) return null
                val alternatives = if (form is LinearForm.Disjunction) {
                    if (form.rows.isEmpty()) return null
                    selector(form.rows.size)
                } else null
                if (form is LinearForm.Disjunction && form.rows.size > 1 && alternatives == null) return null
                val rows = ArrayList<SelectedRow>()
                val strictMargin = if (factor.statesStrictMargin(margin)) margin else BigFraction.ZERO
                for (row in form.rows) {
                    if (stop() || funding.paused) return null
                    funding.charge(1L + row.size)
                    if (!funding.reserveAllocation(192L + 160L * row.size)) return null
                    val disequality = row.relation == LinearOp.NE ||
                        (row.activator != LinearRow.ALWAYS && row.relation.complemented() == LinearOp.NE)
                    val side = if (disequality) selector(2) ?: return null else null
                    rows += SelectedRow(row, problem.numRealVars, side, strictMargin)
                }
                groups += RowGroup(rows, alternatives, indicator?.let {
                    it.indicator to BigFraction.ofLong(it.trigger)
                }, hasRealColumns = variables.reals.isNotEmpty())
            }
            val real = problem.numRealVars
            val integers = problem.numIntVars
            if (!funding.reserveAllocation(224L * (real.toLong() + integers + booleans))) return null
            val coordinates = buildSet {
                for (id in 0 until booleans) add(SourceCoordinate(SourceCoordinate.Kind.Boolean, id))
                for (id in 0 until integers) add(SourceCoordinate(SourceCoordinate.Kind.Integer, id))
                for (id in 0 until real) add(SourceCoordinate(SourceCoordinate.Kind.Real, id))
            }
            val identity = Uuid.random().toString()
            val freeBooleans = buildMap {
                for (id in usedBooleans.indices) {
                    if (stop()) return null
                    if (!usedBooleans[id]) put(id, (objective?.boolWeightValues?.getOrElse(id) { 0L } ?: 0L) < 0L)
                }
            }
            val scope = SourceScope(SourceRevision(identity, "klause-ir-numerical-linear-v1"),
                condition = SourceCondition(bools = freeBooleans),
                objective = objective?.let { SourceObjective("$identity/objective", ObjectiveSense.MINIMIZE) })
            val costs = buildList {
                for (id in 0 until real) {
                    val coefficient = objective?.realCoefficientValues?.getOrElse(id) { 0.0 } ?: 0.0
                    add(BigFraction.ofDouble(coefficient) ?: return null)
                }
                for (id in 0 until integers) {
                    val coefficient = objective?.intCoefficientValues?.getOrElse(id) { 0L } ?: 0L
                    add(BigFraction.ofLong(coefficient))
                }
            }
            fun side(value: BigFraction?) = value?.let { ExactLpSide(ExactLpNumber.of(it)) }
            val columns = buildList {
                for (id in 0 until real) {
                    if (stop()) return null
                    add(ExactLpColumn(ExactLpBounds(side(BigFraction.ofDouble(problem.realLower[id])),
                        side(BigFraction.ofDouble(problem.realUpper[id]))), integral = false))
                }
                val bounds = problem.intBounds
                for (id in 0 until integers) {
                    if (stop()) return null
                    add(ExactLpColumn(ExactLpBounds(
                        side(if (bounds.hasLower(id)) BigFraction.ofLong(bounds.lower(id)) else null),
                        side(if (bounds.hasUpper(id)) BigFraction.ofLong(bounds.upper(id)) else null),
                    ), integral = false))
                }
            }
            val coefficients = coordinates.associateWith { coordinate ->
                when (coordinate.kind) {
                    SourceCoordinate.Kind.Boolean -> BigFraction.ofLong(
                        objective?.boolWeightValues?.getOrElse(coordinate.id) { 0L } ?: 0L,
                    )
                    SourceCoordinate.Kind.Integer -> costs[real + coordinate.id]
                    SourceCoordinate.Kind.Real -> costs[coordinate.id]
                }
            }.filterValues { !it.isZero }
            val constant = BigFraction.ofLong(objective?.constant ?: 0L)
            val context = SourceProofContext(scope, coordinates, emptyMap(), coefficients, constant,
                semantics = problem.semantics)
            return NumericalLinearModel(problem, context, costs, constant, columns, groups, clauses)
        }
    }
}
