package com.eignex.klause.bnb.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.complemented
import com.eignex.klause.ir.linear.ExactComparison
import com.eignex.klause.ir.linear.IntegerRowRounding
import com.eignex.klause.ir.linear.exactForm
import com.eignex.klause.ir.toleranceRows
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.ExactRealPoint
import com.eignex.klause.solver.validation.booleanTruth
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.withMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.MAX_SCALE_EXPONENT
import com.eignex.klause.util.numeric.MIN_SCALE_EXPONENT
import com.eignex.klause.util.numeric.roundedBinaryLog
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.rows.ToleranceRowScale
import com.eignex.klause.util.rows.absoluteRowSlack
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import kotlin.math.abs
import kotlin.uuid.Uuid

@InternalKlauseApi
class NumericalLinearModel private constructor(
    val problem: Problem,
    val context: SourceProofContext,
    val costs: List<BigFraction>,
    val constant: BigFraction,
    val columns: List<ExactLpColumn>,
    private val groups: List<RowGroup>,
    private val clauses: List<Clause>,
    private val cardinalities: List<Cardinality>,
    private val xors: List<Xor>,
    internal val distinct: List<NumericalDistinct>,
    private val columnModel: BooleanColumnModel?,
) {
    private val hasPositiveTolerance: Boolean = problem.semantics.effective.feasibilityTolerance?.isExact == false

    fun coordinate(integer: Int) = SourceCoordinate(SourceCoordinate.Kind.Integer, integer)

    fun rejectsBooleanPrefix(condition: SourceCondition, stop: ExecutionControl): Boolean? {
        val truth = condition.bools
        for (global in distinct) {
            if (stop()) return null
            if (global.rejectsPrefix(truth)) return true
        }
        for (clause in clauses) {
            val violated = clause.literals.all { literal ->
                if (stop()) return null
                truth[Lit.variable(literal)] == !Lit.isPositive(literal)
            }
            if (violated) return true
        }
        for (cardinality in cardinalities) {
            var definiteTrue = 0
            var possibleTrue = 0
            for (literal in cardinality.literals) {
                if (stop()) return null
                val assigned = truth[Lit.variable(literal)]
                if (assigned == null) {
                    possibleTrue++
                } else if (Lit.evaluate(literal, assigned)) {
                    definiteTrue++
                    possibleTrue++
                }
            }
            if (definiteTrue > cardinality.max || possibleTrue < cardinality.min) return true
        }
        for (xor in xors) {
            var parity = 0
            var complete = true
            for (literal in xor.literals) {
                if (stop()) return null
                val assigned = truth[Lit.variable(literal)]
                if (assigned == null) {
                    complete = false
                    break
                }
                if (Lit.evaluate(literal, assigned)) parity = parity xor 1
            }
            if (complete && parity != xor.targetParity) return true
        }
        return false
    }

    fun rows(
        condition: SourceCondition,
        stop: ExecutionControl,
    ): List<ExactRationalInequality>? = rowsWithExponents(condition, stop)?.first

    fun rowsWithExponents(
        condition: SourceCondition,
        stop: ExecutionControl,
    ): Pair<List<ExactRationalInequality>, IntArray>? {
        val rows = ArrayList<ExactRationalInequality>()
        val exponents = ArrayList<Int>()
        val booleans = condition.bools
        for (group in groups) {
            if (stop()) return null
            if (group.activatorLit != Lit.NONE &&
                !Lit.evaluate(group.activatorLit, booleans.getValue(Lit.variable(group.activatorLit)))
            ) continue
            val selector = group.selector
            val members = if (selector == null) group.rows else
                listOf(group.rows.getOrNull(selector.select(booleans)) ?: return null)
            for (row in members) {
                if (stop()) return null
                val before = rows.size
                row.emit(booleans, rows)
                for (i in before until rows.size) {
                    val (normalized, shift) = normalizePowerOfTwo(rows[i])
                    rows[i] = normalized
                    val exponent = if (hasPositiveTolerance) {
                        (row.rowExponent + shift).coerceIn(MIN_SCALE_EXPONENT, MAX_SCALE_EXPONENT)
                    } else 0
                    exponents.add(exponent)
                }
            }
        }
        for (global in distinct) {
            if (stop()) return null
            if (global.invalidPair(booleans)) return null
            val equality = global.equality(booleans) ?: continue
            for (row in checkNotNull(equality.linearForm).rows) {
                val before = rows.size
                SelectedRow(row, problem.numRealVars, null, BigFraction.ZERO).emit(booleans, rows)
                for (i in before until rows.size) exponents.add(0)
            }
        }
        if (columnModel != null) {
            for (r in columnModel.rows) {
                rows += r
                exponents.add(FBBT_SKIP_ROW_EXPONENT)
            }
            for (guarded in columnModel.guardedRows) {
                if (guarded.slack >= 0) {
                    rows += guarded.row
                    exponents.add(FBBT_SKIP_ROW_EXPONENT)
                }
            }
        }
        return rows to IntArray(exponents.size) { exponents[it] }
    }

    // The slack columns of the guarded rows that bind within these integer bounds.
    fun closedSlacks(lower: Array<BigFraction?>, upper: Array<BigFraction?>): List<Int> =
        columnModel?.guardedRows?.filter { it.slack >= 0 && it.isBinding(lower, upper) }?.map { it.slack }.orEmpty()

    fun openGuard(point: DoubleArray, lower: Array<BigFraction?>, upper: Array<BigFraction?>) =
        columnModel?.openGuard(point, lower, upper)

    fun hasInvalidChoice(condition: SourceCondition): Boolean {
        val booleans = condition.bools
        return groups.any { group -> group.selector?.select(booleans)?.let { it !in group.rows.indices } == true } ||
            distinct.any { it.invalidPair(booleans) }
    }

    // FlatZinc integer and Boolean rows are discrete, even when the float rows read a tolerance.
    fun checksDiscreteRows(sample: Sample, stop: ExecutionControl): Boolean {
        if (!checksDistinct(sample, stop)) return false
        for (family in listOf(clauses, cardinalities, xors)) {
            for (factor in family) if (stop() || factor.booleanTruth(sample) == false) return false
        }
        val point = ExactRealPoint(sample, checkNotNull(sample.exactReals))
        for (group in groups) {
            if (stop()) return false
            if (group.hasRealColumns) continue
            if (group.activatorLit != Lit.NONE &&
                !Lit.evaluate(group.activatorLit, sample.boolValue(Lit.variable(group.activatorLit)))
            ) continue
            fun holds(row: SelectedRow): Boolean =
                row.form.comparison(row.active(sample::boolValue), sample::boolValue).holdsAt(point)
            if (group.selector == null) {
                if (!group.rows.all(::holds)) return false
            } else if (!group.rows.any(::holds)) return false
        }
        return true
    }

    fun checksDistinct(sample: Sample, stop: ExecutionControl): Boolean =
        distinct.none { it.violation(sample, stop) != null || stop() }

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

    internal class Selector(private val first: Int, private val bits: Int) {
        fun hasTrueBit(booleans: Map<Int, Boolean>): Boolean = (0 until bits).any { booleans[first + it] == true }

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
        val activatorLit: Int,
        val hasRealColumns: Boolean,
    )

    private class SelectedRow(
        row: LinearRow,
        realColumns: Int,
        private val side: Selector?,
        private val margin: BigFraction,
        val rowExponent: Int = 0,
    ) {
        val form = row.exactForm(realColumns)
        private val activator = row.activator
        private val rounding = if (form.hasReals) null else IntegerRowRounding(form.ordered)

        fun active(value: (Int) -> Boolean): Boolean = activator == LinearRow.ALWAYS || value(activator)

        fun emit(booleans: Map<Int, Boolean>, rows: MutableList<ExactRationalInequality>) {
            val truth = booleans::getValue
            val comparison = form.comparison(active(truth), truth)
            val direction = side?.select(booleans)?.let { if (it == 0) LinearOp.LE else LinearOp.GE }
            if (rounding != null) return rounding.rowsInto(rows, comparison, direction)
            val stated = when {
                margin.isZero -> comparison
                comparison.strict && (comparison.op == LinearOp.LE || comparison.op == LinearOp.GE) ->
                    comparison.withMargin(margin)
                comparison.op == LinearOp.NE && direction != null ->
                    ExactComparison(comparison.ordered, comparison.bound, direction, strict = true, hasReals = true)
                        .withMargin(margin)
                else -> comparison
            }
            stated.rowsInto(rows, if (stated.op == LinearOp.NE) direction else null, retainConstant = true)
        }
    }

    @InternalKlauseApi
    companion object {
        fun capture(
            problem: Problem,
            objective: LinearObjective?,
            funding: SourceLpFunding,
            stop: ExecutionControl,
            rangedIndicators: Boolean,
            columnModel: BooleanColumnModel? = null,
            objectiveOffset: BigFraction = BigFraction.ZERO,
            rowScaleOverride: ToleranceRowScale? = null,
        ): NumericalLinearModel? {
            val groups = ArrayList<RowGroup>()
            val clauses = ArrayList<Clause>()
            val cardinalities = ArrayList<Cardinality>()
            val xors = ArrayList<Xor>()
            val distinct = ArrayList<NumericalDistinct>()
            var booleans = problem.numBoolVars
            val usedBooleans = BooleanArray(booleans)
            val margin = problem.semantics.effective.feasibilityTolerance.strictMargin()
            val hasPositiveTolerance = problem.semantics.effective.feasibilityTolerance?.isExact == false
            val rowScale by lazy(LazyThreadSafetyMode.NONE) { rowScaleOverride ?: problem.toleranceRowScale(stop) }
            fun selector(choices: Int): Selector? {
                if (choices < 2) return null
                val bits = Int.SIZE_BITS - (choices - 1).countLeadingZeroBits()
                if (booleans > Int.MAX_VALUE - bits) return null
                return Selector(booleans, bits).also { booleans += bits }
            }
            for ((factorIndex, factor) in problem.factors.withIndex()) {
                if (stop() || funding.paused) return null
                val variables = factor.variables
                for (id in variables.boolVars) usedBooleans[id] = true
                if (factor is Clause) {
                    clauses += factor
                    continue
                }
                if (factor is Cardinality) {
                    cardinalities += factor
                    continue
                }
                if (factor is Xor) {
                    xors += factor
                    continue
                }
                if (factor is AllDifferent && factor.isAffine && variables.reals.isEmpty()) {
                    val bounds = problem.intBounds
                    val open = variables.ints.any { !bounds.hasLower(it) || !bounds.hasUpper(it) }
                    distinct += NumericalDistinct.capture(factor, open, funding, stop, ::selector) ?: return null
                    continue
                }
                val implied = factor is Linear && factor.isImplied && (rangedIndicators || !factor.isRange)
                val form = (if (implied) factor.guardedForm else factor.linearForm) ?: return null
                if (form is LinearForm.Relaxation) return null
                val alternatives = if (form is LinearForm.Disjunction) {
                    if (form.rows.isEmpty()) return null
                    selector(form.rows.size)
                } else null
                if (form is LinearForm.Disjunction && form.rows.size > 1 && alternatives == null) return null
                val rows = ArrayList<SelectedRow>()
                val activeScale = if (hasPositiveTolerance) rowScale ?: return null else null
                val tolRowCount = if (activeScale != null) factor.toleranceRows.size else 0
                for ((position, row) in form.rows.withIndex()) {
                    if (stop() || funding.paused) return null
                    funding.charge(1L + row.size)
                    if (!funding.reserveAllocation(192L + 160L * row.size)) return null
                    val disequality = row.relation == LinearOp.NE ||
                        (row.activator != LinearRow.ALWAYS && row.relation.complemented() == LinearOp.NE)
                    val side = if (disequality) selector(2) ?: return null else null
                    val exponent = if (activeScale != null && tolRowCount > 0) {
                        activeScale.exponent(factorIndex, if (position < tolRowCount) position else 0)
                    } else 0
                    val rowMargin = if (!margin.isZero && variables.reals.isNotEmpty()) {
                        absoluteRowSlack(margin, exponent)
                    } else BigFraction.ZERO
                    rows += SelectedRow(row, problem.numRealVars, side, rowMargin, exponent)
                }
                groups += RowGroup(
                    rows, alternatives,
                    activatorLit = if (implied) factor.activatorLit else Lit.NONE,
                    hasRealColumns = variables.reals.isNotEmpty(),
                )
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
                    ), integral = true))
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
            val constant = BigFraction.ofLong(objective?.constant ?: 0L) + objectiveOffset
            val context = SourceProofContext(scope, coordinates, emptyMap(), coefficients, constant,
                semantics = problem.semantics)
            return NumericalLinearModel(problem, context, costs, constant, columns, groups, clauses, cardinalities,
                xors, distinct, columnModel)
        }
    }
}

// Scales out extreme power-of-two factors (such as binary64 denominator clearing on exact MIP rows) while
// preserving exact rational semantics and paired opposite equality rows.
@Suppress("ReturnCount")
private fun normalizePowerOfTwo(inequality: ExactRationalInequality): Pair<ExactRationalInequality, Int> {
    var maxAbs = 0.0
    for (coeff in inequality.coefficients) {
        val mag = abs(coeff.toDouble())
        if (!mag.isFinite()) return inequality to 0
        if (mag > maxAbs) maxAbs = mag
    }
    if (maxAbs == 0.0 || maxAbs in SOURCE_ROW_NORMALIZE_MIN_COEFF..SOURCE_ROW_NORMALIZE_MAX_COEFF) {
        return inequality to 0
    }
    val shift = roundedBinaryLog(maxAbs).coerceIn(MIN_SCALE_EXPONENT, MAX_SCALE_EXPONENT)
    if (shift == 0) return inequality to 0
    val factor = if (shift > 0) {
        BigFraction.of(BIG_ONE, BIG_ONE shl shift)
    } else {
        BigFraction.ofInteger(BIG_ONE shl -shift)
    }
    val scaled = ExactRationalInequality(
        inequality.columns,
        inequality.coefficients.map { it * factor },
        inequality.rhs * factor,
        inequality.strict,
    )
    return scaled to shift
}
