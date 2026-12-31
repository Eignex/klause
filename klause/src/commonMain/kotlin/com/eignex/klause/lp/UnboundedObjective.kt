package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.linear.ExactWitness
import com.eignex.klause.ir.linear.add
import com.eignex.klause.ir.linear.asFraction
import com.eignex.klause.ir.linear.exactColumnLower
import com.eignex.klause.ir.linear.exactColumnUpper
import com.eignex.klause.ir.linear.exactComparison
import com.eignex.klause.ir.linear.exactRow
import com.eignex.klause.ir.linearRows
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.rows.commonRowDenominator
import com.eignex.util.numbers.BigFraction

// The witness fixes every conditional row, disjunct and disequality side, leaving a polyhedron inside the
// model that contains it; a rational recession direction strictly decreasing the objective is then a ray of
// the model. The cone of a rational polyhedron holding a mixed-integer point is the cone of its
// mixed-integer hull (R. R. Meyer, "On the existence of optimal solutions to integer and mixed-integer
// programming problems", Math. Programming 7, 1974, https://doi.org/10.1007/BF01585518), so the direction
// scales to integral integer steps, and is returned at that scale over real columns followed by integer ones.
//
// `None`: this witness's branch carries no such direction (a bounded branch of an unbounded model answers
// that too). `null`: not decided.
internal fun Problem.objectiveUnboundedBelow(
    terms: IntArray,
    coefficients: LongArray,
    witness: ExactWitness,
    cancellation: ExecutionControl = ExecutionControl.Never,
    onWork: (SourceLpWorkStats) -> Unit,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): DescendingDirection? {
    val intCoeffs = LongArray(numIntVars)
    for (index in terms.indices) {
        val column = terms[index]
        if (column in intCoeffs.indices) intCoeffs[column] += coefficients[index]
    }
    return objectiveUnboundedBelow(
        LinearObjective(intCoefficients = intCoeffs),
        witness,
        cancellation,
        onWork,
        lpTuning,
    )
}

internal fun Problem.objectiveUnboundedBelow(
    objective: LinearObjective,
    witness: ExactWitness,
    cancellation: ExecutionControl = ExecutionControl.Never,
    onWork: (SourceLpWorkStats) -> Unit,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): DescendingDirection? {
    val budget = SourceLpBudget(onWork = onWork, lpTuning = lpTuning)
    return budget.run(emptyList(), numRealVars + numIntVars, cancellation) { token ->
        if (token()) return@run null
        val activity = objectiveActivity(objective, token) ?: return@run null
        if (activity.isEmpty() || descentSidesClosed(objective)) return@run DescendingDirection.None
        val point = verifiedWitnessPoint(witness, token) ?: return@run null
        val rows = branchRowsAt(witness, token, skipBoundedOnly = true) ?: return@run null
        budget.run(rows, point.size, token) checked@{ checkedToken ->
            if (!point.satisfiesSourceRows(rows, checkedToken)) return@checked null
            val found = sourceDescendingDirection(
                rows,
                exactRow(activity, BigFraction.ZERO),
                point.size,
                checkedToken,
                budget,
            )
            if (found is DescendingDirection.Found) integralSteps(found.direction, checkedToken) else found
        }
    }
}

private fun Problem.integralSteps(direction: List<BigFraction>, stop: ExecutionControl): DescendingDirection? {
    val scale = commonRowDenominator(direction.subList(numRealVars, direction.size),
        before = { _, _ -> if (stop.stoppedAfter()) return null }) ?: return null
    val factor = BigFraction.ofInteger(scale)
    return DescendingDirection.Found(direction.map { it * factor })
}

// First certifies whether the witness's full mixed-integer branch has a descending ray; if the branch is bounded
// and the objective weights continuous columns, optimizes the witness's continuous slice (holding Booleans and
// integers fixed) so rational descent jumps directly to the branch optimum or its strict boundary infimum.
internal fun Problem.optimizeContinuousBranch(
    objective: LinearObjective,
    witness: ExactWitness,
    cancellation: ExecutionControl = ExecutionControl.Never,
    onWork: (SourceLpWorkStats) -> Unit,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): BranchOptimum {
    when (val found = objectiveUnboundedBelow(objective, witness, cancellation, onWork, lpTuning)) {
        is DescendingDirection.Found -> return BranchOptimum.Unbounded(found.direction)
        null -> return BranchOptimum.Undecided
        DescendingDirection.None -> Unit
    }
    if (objective.realCoefficientValues.none { it != 0.0 }) return BranchOptimum.Undecided
    val budget = SourceLpBudget(onWork = onWork, lpTuning = lpTuning)
    return budget.run(emptyList(), numRealVars + numIntVars, cancellation) { token ->
        if (token()) return@run BranchOptimum.Undecided
        val activity = objectiveActivity(objective, token) ?: return@run BranchOptimum.Undecided
        if (activity.isEmpty()) return@run BranchOptimum.Undecided
        val point = verifiedWitnessPoint(witness, token) ?: return@run BranchOptimum.Undecided
        val rows = continuousBranchRowsAt(witness, point, token) ?: return@run BranchOptimum.Undecided
        budget.run(rows, point.size, token) checked@{ checkedToken ->
            if (!point.satisfiesSourceRows(rows, checkedToken)) return@checked BranchOptimum.Undecided
            solveClosedBranchSlice(objective, witness, activity, point, rows, checkedToken, budget)
        } ?: BranchOptimum.Undecided
    } ?: BranchOptimum.Undecided
}

private fun Problem.solveClosedBranchSlice(
    objective: LinearObjective,
    witness: ExactWitness,
    activity: Map<Int, BigFraction>,
    point: List<BigFraction>,
    rows: List<ExactRationalInequality>,
    token: ExecutionControl,
    budget: SourceLpBudget,
): BranchOptimum {
    val offset = BigFraction.ofLong(objective.constant) + boolObjectiveOffset(objective, witness)
    return optimizeClosedRows(activity, point, rows, token, budget).shifted(offset)
}

// The least [activity] over [rows] from a [point] that satisfies them, for rows that bound it. The closure is
// optimized, so an optimum the strict rows exclude comes back as a limit.
internal fun optimizeClosedRows(
    activity: Map<Int, BigFraction>,
    point: List<BigFraction>,
    rows: List<ExactRationalInequality>,
    token: ExecutionControl,
    budget: SourceLpBudget,
): BranchOptimum {
    var pointActivity = BigFraction.ZERO
    for ((column, coefficient) in activity) {
        if (token()) return BranchOptimum.Undecided
        pointActivity += coefficient * point[column]
    }
    val closedRows = rows.map { ExactRationalInequality(it.columns, it.coefficients, it.rhs, strict = false) } +
        exactRow(activity, pointActivity)
    val solved = SourceLp(closedRows, point.size, budget).use { lp ->
        lp.solve(token, activity = rows.size)
    } ?: return BranchOptimum.Undecided
    val optPoint = solved.exactPrimal?.take(point.size) ?: return BranchOptimum.Undecided
    val optActivity = solved.witness?.objective ?: return BranchOptimum.Undecided
    val lowerBound = solved.lowerBound ?: return BranchOptimum.Undecided
    if (lowerBound != optActivity) return BranchOptimum.Undecided
    return when {
        optPoint.satisfiesSourceRows(rows, token) -> BranchOptimum.Attained(optPoint, optActivity)
        optActivity < pointActivity -> BranchOptimum.Limit(optActivity)
        else -> BranchOptimum.Attained(point, optActivity)
    }
}

// A model with no disjunct, conditional row or disequality states one cone, so a descent can ask
// `objectiveUnboundedBelow` once instead of rebuilding the exact cone system per improvement.
internal fun Problem.statesOneBranch(): Boolean = factors.all { factor ->
    if (movesNoRay(factor)) return@all true
    if (factor is Linear && factor.isImplied) return@all false
    factor.linearForm is LinearForm.Conjunction && factor.linearRows.all { row ->
        row.activator == LinearRow.ALWAYS && row.relation != LinearOp.NE
    }
}

private fun Problem.objectiveActivity(
    objective: LinearObjective,
    token: ExecutionControl,
): HashMap<Int, BigFraction>? {
    val activity = HashMap<Int, BigFraction>()
    val realLimit = minOf(objective.realCoefficientValues.size, numRealVars)
    for (real in 0 until realLimit) {
        if (token()) return null
        val coeff = objective.realCoefficientValues[real]
        if (coeff != 0.0) {
            token.charge(1L)
            val exact = BigFraction.ofDouble(coeff) ?: return null
            activity.add(real, exact)
        }
    }
    val intLimit = minOf(objective.intCoefficientValues.size, numIntVars)
    for (integer in 0 until intLimit) {
        if (token()) return null
        val coeff = objective.intCoefficientValues[integer]
        if (coeff != 0L) {
            token.charge(1L)
            activity.add(numRealVars + integer, BigFraction.ofLong(coeff))
        }
    }
    return activity
}

private fun boolObjectiveOffset(objective: LinearObjective, witness: ExactWitness): BigFraction {
    var total = BigFraction.ZERO
    for (id in objective.boolWeightValues.indices) {
        val weight = objective.boolWeightValues[id]
        if (weight != 0L && witness.truth(id)) total += BigFraction.ofLong(weight)
    }
    return total
}

private fun Problem.verifiedWitnessPoint(witness: ExactWitness, token: ExecutionControl): List<BigFraction>? {
    val totalVars = numRealVars + numIntVars
    token.charge(totalVars.toLong() + 1L)
    val point = List(totalVars) { column ->
        if (token()) return null
        witness.at(column)
    }
    for (column in numRealVars until point.size) {
        if (token()) return null
        if (!point[column].isInteger) return null
    }
    return point
}

private fun Problem.descentSidesClosed(objective: LinearObjective): Boolean {
    val realLimit = minOf(objective.realCoefficientValues.size, numRealVars)
    for (real in 0 until realLimit) {
        val coeff = objective.realCoefficientValues[real]
        if (coeff > 0.0 && !realLower[real].isFinite()) return false
        if (coeff < 0.0 && !realUpper[real].isFinite()) return false
    }
    val intLimit = minOf(objective.intCoefficientValues.size, numIntVars)
    for (integer in 0 until intLimit) {
        val coeff = objective.intCoefficientValues[integer]
        if (coeff > 0L && !intBounds.hasLower(integer)) return false
        if (coeff < 0L && !intBounds.hasUpper(integer)) return false
    }
    return true
}

// Declared bounds enter as rows, so a declared value set needs no reading: its column is closed on both
// sides and no cone direction moves it.
private fun Problem.branchRowsAt(
    witness: ExactWitness,
    token: ExecutionControl,
    skipBoundedOnly: Boolean,
): List<ExactRationalInequality>? {
    val rows = ArrayList<ExactRationalInequality>()
    if (!appendDeclaredBounds(rows, token)) return null
    for (factor in factors) {
        if (token()) return null
        if (skipBoundedOnly && movesNoRay(factor)) continue
        if (!appendFactorBranchRows(factor, witness, rows, token)) return null
    }
    return rows.takeUnless { token() }
}

private fun Problem.continuousBranchRowsAt(
    witness: ExactWitness,
    point: List<BigFraction>,
    token: ExecutionControl,
): List<ExactRationalInequality>? {
    val rows = ArrayList<ExactRationalInequality>()
    for (real in 0 until numRealVars) {
        if (token()) return null
        token.charge(1L)
        realLower[real].takeIf(Double::isFinite)?.let { rows += exactColumnLower(real, it.asFraction()) }
        realUpper[real].takeIf(Double::isFinite)?.let { rows += exactColumnUpper(real, it.asFraction()) }
    }
    for (integer in 0 until numIntVars) {
        if (token()) return null
        token.charge(1L)
        val column = numRealVars + integer
        val fixed = point[column]
        rows += exactColumnLower(column, fixed)
        rows += exactColumnUpper(column, fixed)
    }
    for (factor in factors) {
        if (token()) return null
        if (factor.variables.reals.isEmpty()) continue
        if (!appendFactorBranchRows(factor, witness, rows, token)) return null
    }
    return rows.takeUnless { token() }
}

private fun Problem.appendDeclaredBounds(
    rows: MutableList<ExactRationalInequality>,
    token: ExecutionControl,
): Boolean {
    for (integer in 0 until numIntVars) {
        if (token()) return false
        token.charge(1L)
        val column = numRealVars + integer
        intBounds.lowerAsBigInteger(integer)?.let { rows += exactColumnLower(column, it.asFraction()) }
        intBounds.upperAsBigInteger(integer)?.let { rows += exactColumnUpper(column, it.asFraction()) }
    }
    for (real in 0 until numRealVars) {
        if (token()) return false
        token.charge(1L)
        realLower[real].takeIf(Double::isFinite)?.let { rows += exactColumnLower(real, it.asFraction()) }
        realUpper[real].takeIf(Double::isFinite)?.let { rows += exactColumnUpper(real, it.asFraction()) }
    }
    return true
}

private fun Problem.appendFactorBranchRows(
    factor: Factor,
    witness: ExactWitness,
    rows: MutableList<ExactRationalInequality>,
    token: ExecutionControl,
): Boolean {
    val form = if (factor is Linear && factor.isImplied) {
        if (!Lit.evaluate(factor.activatorLit, witness.truth(Lit.variable(factor.activatorLit)))) return true
        factor.guardedForm ?: return false
    } else {
        factor.linearForm ?: return false
    }
    if (form is LinearForm.Relaxation) return false
    val factorRows = if (factor is Linear && factor.isImplied) form.rows else factor.linearRows
    val comparisons = factorRows.map { row ->
        if (token()) return false
        token.charge(row.size.toLong() + 1L)
        val constants = row.constants
        if (constants is RealConstants &&
            (!constants.bound.isFinite() || (0 until row.size).any { constants.exactCoeff(it) == null })
        ) {
            return false
        }
        row.exactComparison(
            numRealVars,
            row.activator == LinearRow.ALWAYS || witness.truth(row.activator),
            witness::truth,
        )
    }
    if (form is LinearForm.Disjunction) {
        val selected = comparisons.firstOrNull { it.holdsAt(witness) } ?: return false
        selected.rowsInto(rows, witness)
    } else {
        for (comparison in comparisons) comparison.rowsInto(rows, witness)
    }
    return true
}

// Such a factor's homogeneous row reads `0 ≤ 0`, so leaving it out relaxes nothing; this is the only way a
// factor outside the linear shapes can appear here.
private fun Problem.movesNoRay(factor: Factor): Boolean =
    factor.intVars.all { intBounds.hasLower(it) && intBounds.hasUpper(it) } &&
        factor.variables.reals.all { realLower[it].isFinite() && realUpper[it].isFinite() }
