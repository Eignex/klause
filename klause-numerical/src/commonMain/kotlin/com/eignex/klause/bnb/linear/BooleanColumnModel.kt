package com.eignex.klause.bnb.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linear.ExactComparison
import com.eignex.klause.ir.linear.IntegerRowRounding
import com.eignex.klause.ir.linear.add
import com.eignex.klause.ir.linear.exactForm
import com.eignex.klause.ir.linear.exactRow
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.rows.ToleranceRowScale
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.isZero
import kotlin.math.abs
import kotlin.math.round

// States every Boolean as a 0/1 integer column behind the source integers, so one neighborhood pins, dives on and
// branches over truth values and integers alike. A disequality or a disjunction takes further 0/1 columns that choose
// its side. A guarded row whose activity is bounded carries its guards as big-M terms. Any other guarded row has a
// real slack column behind the source reals, whose upper bound closes at zero once the node fixes the guards.
@InternalKlauseApi
class BooleanColumnModel private constructor(
    private val source: Problem,
    val problem: Problem,
    val objective: LinearObjective,
    val rows: List<ExactRationalInequality>,
    val guardedRows: List<GuardedRow>,
) {
    @InternalKlauseApi
    class Guard(val integer: Int, val value: Boolean)

    // `slack` is -1 where big-M terms in `rows` state the guards.
    @InternalKlauseApi
    class GuardedRow(val guards: List<Guard>, val row: ExactRationalInequality, val slack: Int) {
        fun isBinding(lower: Array<BigFraction?>, upper: Array<BigFraction?>): Boolean = guards.all {
            if (it.value) lower[it.integer] == BigFraction.ONE else upper[it.integer]?.isZero == true
        }
    }

    // The source point of a sample over the columns.
    fun sourceSample(sample: Sample): Sample = Sample(
        BooleanArray(source.numBoolVars) { !sample.exactIntValue(source.numIntVars + it).isZero() },
        if (sample.exactInts == null) LongArray(source.numIntVars, sample::intValue) else LongArray(0),
        DoubleArray(source.numRealVars, sample::approximateRealValue),
        sample.exactReals?.take(source.numRealVars),
        sample.exactInts?.take(source.numIntVars),
    )

    // A guard the node leaves open although the point takes its value and violates the row behind it. A big-M row
    // counts too: a guard within the integrality tolerance of its value still relaxes the row.
    fun openGuard(point: DoubleArray, lower: Array<BigFraction?>, upper: Array<BigFraction?>): Guard? {
        for (guarded in guardedRows) {
            val taken = guarded.guards.all { (round(point[problem.numRealVars + it.integer]) != 0.0) == it.value }
            if (!taken || !guarded.violatedAt(point)) continue
            guarded.guards.firstOrNull { lower[it.integer] != upper[it.integer] }?.let { return it }
        }
        return null
    }

    private val rowTolerance =
        guardedRowTolerance(source.semantics.effective.feasibilityTolerance.simplexFeasibilityTolerance())

    private fun GuardedRow.violatedAt(point: DoubleArray): Boolean {
        val bound = row.rhs.toDouble()
        var activity = 0.0
        var scale = 1.0 + abs(bound)
        for (index in row.columns.indices) {
            if (row.columns[index] == slack) continue
            val term = row.coefficients[index].toDouble() * point[row.columns[index]]
            activity += term
            scale += abs(term)
        }
        return activity > bound + rowTolerance * scale
    }

    // Keeps the factors stated so far, so a build longer than one slice resumes at the next factor.
    @InternalKlauseApi
    class Builder(
        private val source: Problem,
        private val sourceObjective: LinearObjective,
        private val funding: SourceLpFunding,
        tuning: BnbTuning = BnbTuning.DEFAULT,
    ) {
        private val maxGuardCoefficient = BigFraction.ofLong(tuning.maxGuardCoefficient)
        private val rows = ArrayList<ExactRationalInequality>()

        // Rows over the source columns until `advance` places the slacks between the reals and the integers.
        private val guardedRows = ArrayList<GuardedRow>()
        private val margin = source.semantics.effective.feasibilityTolerance.strictMargin()
        private var rowScale: ToleranceRowScale? = null
        private var choices = 0
        private var slacks = 0

        var statedFactors = 0
            private set

        private fun booleanInteger(id: Int): Int = source.numIntVars + id

        private fun column(integer: Int): Int = source.numRealVars + integer

        private fun choice(): Int = source.numIntVars + source.numBoolVars + choices++

        // Null while paused, and for good on a factor without linear rows.
        fun advance(stop: ExecutionControl): BooleanColumnModel? {
            if (!margin.isZero && rowScale == null) rowScale = source.toleranceRowScale(stop) ?: return null
            while (statedFactors < source.factors.size) {
                if (stop() || funding.paused) return null
                if (!stateFactor(statedFactors)) return null
                statedFactors++
            }
            if (!funding.reserveAllocation(64L * (source.numIntVars + source.numBoolVars + choices + slacks))) {
                return null
            }
            return BooleanColumnModel(source, columnProblem(), columnObjective(), rows.map(::shifted),
                guardedRows.map { GuardedRow(it.guards, shifted(it.row, it.slack), it.slack) })
        }

        private fun stateFactor(id: Int): Boolean {
            val factor = source.factors[id]
            val activator = if (factor is Linear && factor.isImplied) factor.activatorLit else Lit.NONE
            val form = (if (activator == Lit.NONE) factor.linearForm else (factor as Linear).guardedForm)
                ?: return false
            if (form is LinearForm.Relaxation || form.rows.isEmpty()) return false
            val terms = form.rows.sumOf { it.size.toLong() }
            if (!funding.reserveAllocation(192L * form.rows.size + 160L * terms)) return false
            funding.charge(form.rows.size + terms)
            val guards = if (activator == Lit.NONE) emptyList() else
                listOf(Guard(booleanInteger(Lit.variable(activator)), Lit.isPositive(activator)))
            val alternatives = if (form is LinearForm.Disjunction && form.rows.size > 1) {
                form.rows.map { choice() }.also { chosen ->
                    rows += exactRow(chosen.associate { column(it) to BigFraction.MINUS_ONE }, BigFraction.MINUS_ONE)
                }
            } else null
            val rowMargin = strictRowMargin(margin, rowScale, id)
            for ((index, row) in form.rows.withIndex()) {
                state(row, if (alternatives == null) guards else guards + Guard(alternatives[index], true), rowMargin)
            }
            return true
        }

        private fun state(row: LinearRow, guards: List<Guard>, margin: BigFraction) {
            val form = row.exactForm(source.numRealVars)
            if (row.activator == LinearRow.ALWAYS) {
                state(form.columnComparison(true) { column(booleanInteger(it)) }, guards, margin)
                return
            }
            for (truth in listOf(true, false)) {
                state(form.columnComparison(truth) { column(booleanInteger(it)) },
                    guards + Guard(booleanInteger(row.activator), truth), margin)
            }
        }

        private fun state(comparison: ExactComparison, guards: List<Guard>, margin: BigFraction) {
            if (comparison.op != LinearOp.NE) {
                emit(comparison, guards, margin, null)
                return
            }
            val side = choice()
            emit(comparison, guards + Guard(side, false), margin, LinearOp.LE)
            emit(comparison, guards + Guard(side, true), margin, LinearOp.GE)
        }

        private fun emit(comparison: ExactComparison, guards: List<Guard>, margin: BigFraction, side: LinearOp?) {
            val stated = ArrayList<ExactRationalInequality>(2)
            if (comparison.hasReals) comparison.rowsInto(stated, side, retainConstant = true)
            else IntegerRowRounding(comparison.ordered).rowsInto(stated, comparison, side)
            for (row in stated) emit(row.closedBy(margin), guards)
        }

        private fun emit(row: ExactRationalInequality, guards: List<Guard>) {
            if (guards.isEmpty()) {
                rows += row
                return
            }
            val excess = row.maximumActivity()?.let { it - row.rhs }
            when {
                excess == null || excess > maxGuardCoefficient || row.strict ->
                    guardedRows += GuardedRow(guards, row, source.numRealVars + slacks++)
                excess > BigFraction.ZERO -> {
                    rows += row.relaxedBy(guards, excess)
                    guardedRows += GuardedRow(guards, row, slack = -1)
                }
            }
        }

        // The LP reads a strict row as closed, so its optimum would rest on the boundary the source refuses.
        private fun ExactRationalInequality.closedBy(margin: BigFraction): ExactRationalInequality =
            if (!strict || margin.isZero) this else ExactRationalInequality(columns, coefficients, rhs - margin)

        private fun ExactRationalInequality.relaxedBy(
            guards: List<Guard>,
            excess: BigFraction,
        ): ExactRationalInequality {
            val terms = LinkedHashMap<Int, BigFraction>()
            for (index in columns.indices) terms.add(columns[index], coefficients[index])
            var bound = rhs
            for (guard in guards) {
                if (guard.value) bound += excess
                terms.add(column(guard.integer), if (guard.value) excess else excess.negated())
            }
            return exactRow(terms, bound)
        }

        private fun ExactRationalInequality.maximumActivity(): BigFraction? {
            var total = BigFraction.ZERO
            for (index in columns.indices) {
                val coefficient = coefficients[index]
                total += coefficient * (extreme(columns[index], upper = coefficient > BigFraction.ZERO) ?: return null)
            }
            return total
        }

        private fun extreme(column: Int, upper: Boolean): BigFraction? {
            if (column < source.numRealVars) {
                return BigFraction.ofDouble(if (upper) source.realUpper[column] else source.realLower[column])
            }
            val id = column - source.numRealVars
            val bounds = source.intBounds
            return when {
                id >= source.numIntVars -> if (upper) BigFraction.ONE else BigFraction.ZERO
                upper -> if (bounds.hasUpper(id)) BigFraction.ofLong(bounds.upper(id)) else null
                else -> if (bounds.hasLower(id)) BigFraction.ofLong(bounds.lower(id)) else null
            }
        }

        private fun shifted(row: ExactRationalInequality, slack: Int = -1): ExactRationalInequality {
            if (slacks == 0) return row
            if (slack < 0) {
                return ExactRationalInequality(IntArray(row.columns.size) { shifted(row.columns[it]) },
                    row.coefficients, row.rhs, row.strict)
            }
            val terms = LinkedHashMap<Int, BigFraction>()
            for (index in row.columns.indices) terms[shifted(row.columns[index])] = row.coefficients[index]
            terms[slack] = BigFraction.MINUS_ONE
            return exactRow(terms, row.rhs, row.strict)
        }

        private fun shifted(column: Int): Int = if (column < source.numRealVars) column else column + slacks

        private fun columnProblem(): Problem {
            val integers = source.numIntVars
            val total = integers + source.numBoolVars + choices
            val bounds = source.intBounds
            val openLower = Bits(total)
            val openUpper = Bits(total)
            val lower = LongArray(total)
            val upper = LongArray(total) { 1L }
            for (id in 0 until integers) {
                if (bounds.hasLower(id)) lower[id] = bounds.lower(id) else openLower.set(id)
                if (bounds.hasUpper(id)) upper[id] = bounds.upper(id) else openUpper.set(id)
            }
            val truth = IntDomain(0, 1)
            return Problem(
                0, total, Array(total) { if (it < integers) source.finiteIntDomain(it) else truth }, emptyArray(),
                numRealVars = source.numRealVars + slacks,
                realLower = source.realLower + DoubleArray(slacks),
                realUpper = source.realUpper + DoubleArray(slacks) { Double.POSITIVE_INFINITY },
                modelBounds = IntBounds.fromModelBounds(lower, upper, openLower, openUpper),
                settings = source.settings, semantics = source.semantics,
            )
        }

        private fun columnObjective(): LinearObjective {
            val integers = source.numIntVars
            return LinearObjective(
                intCoefficients = LongArray(integers + source.numBoolVars) {
                    if (it < integers) sourceObjective.intCoefficientValues.getOrElse(it) { 0L }
                    else sourceObjective.boolWeightValues.getOrElse(it - integers) { 0L }
                },
                constant = sourceObjective.constant, realCoefficients = sourceObjective.realCoefficientValues,
            )
        }
    }

    @InternalKlauseApi
    companion object {
        // Integers and reals alone need no further columns unless a relation has to choose a side.
        fun isNeeded(problem: Problem): Boolean = problem.numBoolVars > 0 || problem.factors.any { factor ->
            factor.linearForm is LinearForm.Disjunction || factor.linearRows.any { it.relation == LinearOp.NE }
        }
    }
}
