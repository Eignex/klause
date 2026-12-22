package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.add
import com.eignex.klause.lp.exactForm
import com.eignex.klause.lp.exactRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.isZero
import kotlin.math.abs
import kotlin.math.round

// States every Boolean as a 0/1 integer column behind the source integers, so one neighborhood pins, dives on and
// branches over truth values and integers alike. A disequality or a disjunction takes further 0/1 columns that choose
// its side. A guarded row whose activity is bounded carries its guards as big-M terms; any other guarded row binds
// once the node fixes its guards.
internal class BooleanColumnModel private constructor(
    private val source: Problem,
    val problem: Problem,
    val objective: LinearObjective,
    val rows: List<ExactRationalInequality>,
    val guardedRows: List<GuardedRow>,
) {
    class Guard(val integer: Int, val value: Boolean)

    class GuardedRow(val guards: List<Guard>, val row: ExactRationalInequality) {
        fun isBinding(lower: (Int) -> BigFraction?, upper: (Int) -> BigFraction?): Boolean = guards.all {
            if (it.value) lower(it.integer) == BigFraction.ONE else upper(it.integer)?.isZero == true
        }
    }

    // The source point of a sample over the columns.
    fun sourceSample(sample: Sample): Sample = Sample(
        BooleanArray(source.numBoolVars) { !sample.exactIntValue(source.numIntVars + it).isZero() },
        if (sample.exactInts == null) LongArray(source.numIntVars, sample::intValue) else LongArray(0),
        DoubleArray(source.numRealVars, sample::approximateRealValue),
        sample.exactReals,
        sample.exactInts?.take(source.numIntVars),
    )

    // A guard the node leaves open although the point takes its value and violates the row behind it.
    fun openGuard(point: DoubleArray, lower: Array<BigFraction?>, upper: Array<BigFraction?>): Guard? {
        for (guarded in guardedRows) {
            val taken = guarded.guards.all { (round(point[problem.numRealVars + it.integer]) != 0.0) == it.value }
            if (!taken || !guarded.row.violatedAt(point)) continue
            guarded.guards.firstOrNull { lower[it.integer] != upper[it.integer] }?.let { return it }
        }
        return null
    }

    private fun ExactRationalInequality.violatedAt(point: DoubleArray): Boolean {
        var activity = 0.0
        var scale = 1.0 + abs(rhs.toDouble())
        for (index in columns.indices) {
            val term = coefficients[index].toDouble() * point[columns[index]]
            activity += term
            scale += abs(term)
        }
        return activity > rhs.toDouble() + GUARDED_ROW_TOL * scale
    }

    private class Builder(
        private val source: Problem,
        private val funding: SourceLpFunding,
        private val stop: ExecutionControl,
    ) {
        private val rows = ArrayList<ExactRationalInequality>()
        private val guardedRows = ArrayList<GuardedRow>()
        private var choices = 0

        private fun booleanInteger(id: Int): Int = source.numIntVars + id

        private fun column(integer: Int): Int = source.numRealVars + integer

        private fun choice(): Int = source.numIntVars + source.numBoolVars + choices++

        fun build(objective: LinearObjective): BooleanColumnModel? {
            val margin = source.semantics.effective.feasibilityTolerance.strictMargin()
            for ((id, factor) in source.factors.withIndex()) {
                val activator = if (factor is Linear && factor.isImplied) factor.activatorLit else Lit.NONE
                val form = (if (activator == Lit.NONE) factor.linearForm else (factor as Linear).guardedForm)
                    ?: return null
                if (form is LinearForm.Relaxation || form.rows.isEmpty()) return null
                val guards = if (activator == Lit.NONE) emptyList() else
                    listOf(Guard(booleanInteger(Lit.variable(activator)), Lit.isPositive(activator)))
                val rowMargin = if (factor.statesStrictMargin(margin)) {
                    strictRowMargin(margin, source.toleranceRowScale(stop) ?: return null, id)
                } else BigFraction.ZERO
                val alternatives = if (form is LinearForm.Disjunction && form.rows.size > 1) {
                    form.rows.map { choice() }.also { chosen ->
                        rows += exactRow(chosen.associate { column(it) to BigFraction.MINUS_ONE },
                            BigFraction.MINUS_ONE)
                    }
                } else null
                for ((index, row) in form.rows.withIndex()) {
                    if (stop() || funding.paused) return null
                    funding.charge(1L + row.size)
                    if (!funding.reserveAllocation(192L + 160L * row.size)) return null
                    state(row, if (alternatives == null) guards else guards + Guard(alternatives[index], true),
                        rowMargin)
                }
            }
            if (!funding.reserveAllocation(64L * (source.numIntVars + source.numBoolVars + choices))) return null
            return BooleanColumnModel(source, columnProblem(), columnObjective(objective), rows, guardedRows)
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
            comparison.statedWith(margin).rowsInto(stated, side, retainConstant = true)
            if (guards.isEmpty()) {
                rows += stated
                return
            }
            for (row in stated) {
                val excess = row.maximumActivity()?.let { it - row.rhs }
                when {
                    excess == null || excess > MAX_GUARD_COEFFICIENT -> guardedRows += GuardedRow(guards, row)
                    excess > BigFraction.ZERO -> rows += row.relaxedBy(guards, excess)
                }
            }
        }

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
            return exactRow(terms, bound, strict)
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
                numRealVars = source.numRealVars, realLower = source.realLower, realUpper = source.realUpper,
                modelBounds = IntBounds.fromModelBounds(lower, upper, openLower, openUpper),
                settings = source.settings, semantics = source.semantics,
            )
        }

        private fun columnObjective(objective: LinearObjective): LinearObjective {
            val integers = source.numIntVars
            return LinearObjective(
                intCoefficients = LongArray(integers + source.numBoolVars) {
                    if (it < integers) objective.intCoefficientValues.getOrElse(it) { 0L }
                    else objective.boolWeightValues.getOrElse(it - integers) { 0L }
                },
                constant = objective.constant, realCoefficients = objective.realCoefficientValues,
            )
        }
    }

    companion object {
        // Integers and reals alone need no further columns unless a relation has to choose a side.
        fun isNeeded(problem: Problem): Boolean = problem.numBoolVars > 0 || problem.factors.any { factor ->
            factor.linearForm is LinearForm.Disjunction || factor.linearRows.any { it.relation == LinearOp.NE }
        }

        fun prepare(problem: Problem, objective: LinearObjective, funding: SourceLpFunding,
            stop: ExecutionControl): BooleanColumnModel? = Builder(problem, funding, stop).build(objective)
    }
}

// A guard within the integrality tolerance of its value still relaxes its row by the coefficient times that
// tolerance, so a wider row waits for its guards instead.
private val MAX_GUARD_COEFFICIENT = BigFraction.ofLong(10_000L)
private const val GUARDED_ROW_TOL = 1e-7
