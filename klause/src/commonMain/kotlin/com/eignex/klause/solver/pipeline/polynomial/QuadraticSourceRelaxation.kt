package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.arithmetic.quadratic.CheckedQuadraticOptimum
import com.eignex.klause.arithmetic.quadratic.QuadraticCertification
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.arithmetic.quadratic.QuadraticInterrupted
import com.eignex.klause.arithmetic.quadratic.QuadraticModel
import com.eignex.klause.arithmetic.quadratic.QuadraticRow
import com.eignex.klause.arithmetic.quadratic.QuadraticRowRelation
import com.eignex.klause.arithmetic.quadratic.QuadraticStop
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.lp.SourceLp
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.theory.qfnra.ConvexPolynomialOptimum
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialBooleanCondition
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.theory.qfnra.PolynomialFormulaReduction
import com.eignex.klause.theory.qfnra.PolynomialIntegerRecession
import com.eignex.klause.theory.qfnra.PolynomialObjectiveResult
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.compactAffineRows
import com.eignex.klause.theory.qfnra.compactQuadraticModel
import com.eignex.klause.theory.qfnra.expandedPolynomial
import com.eignex.klause.theory.qfnra.polynomialPointFixings
import com.eignex.klause.theory.qfnra.preparePolynomialObjectiveImage
import com.eignex.klause.theory.qfnra.tighten
import com.eignex.klause.theory.qfnra.tryConvexCompactOptimum
import com.eignex.klause.theory.qfnra.tryPolynomialIntegerRecession
import com.eignex.klause.theory.qfnra.verifyExactAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.earlierDeadline
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.klause.util.work.RetainedArithmeticCursor
import com.eignex.klause.util.work.awaitNext
import com.eignex.klause.util.work.awaitResult
import com.eignex.klause.util.work.resumeOwned
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BigFraction

internal sealed interface QuadraticRelaxationResult {
    data class Minimum(
        val assignment: QfNraAssignment,
        val value: AlgebraicReal,
        val attained: Boolean,
        val proof: SourceDerivation,
    ) : QuadraticRelaxationResult
    data class Unbounded(val assignment: QfNraAssignment, val proof: SourceDerivation) : QuadraticRelaxationResult
    data class Infeasible(val condition: PolynomialCondition) : QuadraticRelaxationResult
    data class Unknown(val resource: PolynomialResource? = null) : QuadraticRelaxationResult
}

internal class QuadraticSourceRelaxation(
    private val formula: PolynomialRealFormula,
    private val objective: PolynomialExpression,
    private val boolCount: Int,
    private val numericCount: Int,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    private val limits = params.polynomialLimits
    private var operation: ExecutionControl = ExecutionControl.Never
    private val polynomial = JoinedStop(native.polynomial) { operation }
    private val numerical = JoinedStop(native.numerical) { operation }
    val arithmetic = PolynomialArithmetic(polynomial, limits)
    val algebraic = AlgebraicArithmetic(arithmetic)
    private val pointFixings = PolynomialPointFixings(formula)

    fun integerRecession(
        condition: PolynomialCondition,
        assignment: QfNraAssignment,
        integers: List<Int>,
        cancellation: ExecutionControl,
    ): PolynomialIntegerRecession? {
        operation = cancellation
        return try {
            val conditioned = condition.apply(formula, boolCount, numericCount, arithmetic::step)
            tryPolynomialIntegerRecession(
                conditioned, objective, assignment, integers, arithmetic,
                QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells),
            )
        } catch (_: QuadraticInterrupted) {
            null
        } catch (_: PolynomialResourceLimit) {
            null
        } finally {
            operation = ExecutionControl.Never
        }
    }

    fun prepare(
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
        onFeasible: ((QfNraAssignment) -> Unit)? = null,
    ): RetainedArithmeticCursor<QuadraticRelaxationResult> = boundQuadraticCondition(
        formula, objective, boolCount, numericCount, proposed, limits, native,
        JoinedStop(native.polynomial) { cancellation }, JoinedStop(native.numerical) { cancellation }, pointFixings,
        tuning = tuning,
        onFeasible = onFeasible,
    ) { result, _, _ -> result }
}

// Work of [parent] that also stops with the control [joined] names at each poll.
internal class JoinedStop(
    private val parent: ExecutionControl,
    private val joined: () -> ExecutionControl,
) : ExecutionControl(parent) {
    override fun isCancelled(): Boolean = parent() || joined()()
    override fun deadline() = earlierDeadline(parent.deadline(), joined().deadline())
}

// The coordinates that [formula] fixes to one point under a Boolean condition. The unconditioned answer is kept.
internal class PolynomialPointFixings(private val formula: PolynomialRealFormula) {
    private var unconditioned: Map<Int, BigFraction>? = null

    fun under(bools: Map<Int, Boolean>, step: () -> Unit): Map<Int, BigFraction> =
        if (bools.isEmpty()) unconditioned ?: polynomialPointFixings(formula, step).also { unconditioned = it }
        else polynomialPointFixings(PolynomialBooleanCondition.apply(formula, bools, step), step)
}

// Bounds the objective under one condition. `conclude` learns whether the objective image was searched, and runs
// under the same allowance, so an interruption while it captures a point ends in an unknown result.
@Suppress("LongParameterList", "LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth")
internal fun <R : Any> boundQuadraticCondition(
    formula: PolynomialRealFormula,
    objective: PolynomialExpression,
    boolCount: Int,
    numericCount: Int,
    proposed: PolynomialCondition,
    limits: PolynomialLimits,
    native: QuadraticNativeScope,
    polynomial: ExecutionControl,
    numerical: ExecutionControl,
    pointFixings: PolynomialPointFixings,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    onFeasible: ((QfNraAssignment) -> Unit)? = null,
    feasibilityOnly: Boolean = false,
    conclude: (result: QuadraticRelaxationResult, searched: Boolean, AlgebraicArithmetic) -> R,
): RetainedArithmeticCursor<R> = RetainedArithmeticCursor { own ->
    sequence {
        val arithmetic = PolynomialArithmetic(polynomial, limits)
        val algebraic = AlgebraicArithmetic(arithmetic)
        val finished = try {
            arithmetic.step()
            val lower = proposed.lower.toMutableMap()
            val upper = proposed.upper.toMutableMap()
            for ((id, value) in pointFixings.under(proposed.bools, arithmetic::step)) {
                arithmetic.step()
                lower.tighten(id, value, upper = false)
                upper.tighten(id, value, upper = true)
            }
            val condition = PolynomialCondition(proposed.bools, lower, upper)
            fun proof(bound: SourceDerivation) =
                QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition), bound)
            var searched = false
            val result: QuadraticRelaxationResult = if (boundsCross(lower, upper, arithmetic)) {
                QuadraticRelaxationResult.Infeasible(condition)
            } else {
                val conditioned = condition.apply(formula, boolCount, numericCount, arithmetic::step)
                val fixed = LinkedHashMap<Int, BigFraction>()
                for ((id, value) in lower) {
                    arithmetic.step()
                    if (upper[id] == value) fixed[id] = value
                }
                val solve = ConditionSolve(
                    conditioned, objective, boolCount, numericCount, condition, limits, polynomial, numerical,
                    tuning.lpEngine, arithmetic, algebraic, ::proof, onFeasible, feasibilityOnly,
                )
                val fast = if (numericCount == 0) solve.withoutReals() else with(solve) { withReals(fixed) }
                val theoryParams = QfNraParams(
                    polynomial, polynomialLimits = limits, bnbTuning = tuning.bnb, lpEngineTuning = tuning.lpEngine,
                )
                when {
                    fast != null -> fast
                    feasibilityOnly -> {
                        val fibre = QfNraQuery(conditioned, boolCount, numericCount, theoryParams, condition)
                        own(fibre)
                        val checked = awaitNext { fibre.next() }
                        own(null)
                        native.observe(checked.stats)
                        when (checked) {
                            is QfNraResult.Satisfiable -> {
                                val coordinates = (0 until numericCount).associateWith {
                                    arithmetic.step()
                                    checked.assignment.realValue(it)
                                }
                                val exactValue = algebraic.evaluate(
                                    expandedPolynomial(objective, arithmetic), coordinates,
                                )
                                onFeasible?.invoke(checked.assignment)
                                QuadraticRelaxationResult.Minimum(
                                    checked.assignment, exactValue, false,
                                    proof(QuadraticEngineDerivation.Condition(condition)),
                                )
                            }
                            is QfNraResult.Unsatisfiable -> QuadraticRelaxationResult.Infeasible(condition)
                            is QfNraResult.Unknown -> QuadraticRelaxationResult.Unknown(checked.resource)
                        }
                    }
                    else -> {
                        searched = true
                        val image = preparePolynomialObjectiveImage(
                            formula, objective, boolCount, numericCount, theoryParams, condition,
                        )
                        val outcome = resumeOwned(image, own)
                        native.observe(outcome.stats)
                        when (outcome) {
                            is PolynomialObjectiveResult.Optimum -> QuadraticRelaxationResult.Minimum(
                                outcome.assignment, outcome.value, true,
                                proof(QuadraticEngineDerivation.Image(outcome.evidence)),
                            )
                            is PolynomialObjectiveResult.Infimum -> QuadraticRelaxationResult.Minimum(
                                outcome.incumbent, outcome.value, false,
                                proof(QuadraticEngineDerivation.Image(outcome.evidence)),
                            )
                            is PolynomialObjectiveResult.Unbounded -> QuadraticRelaxationResult.Unbounded(
                                outcome.incumbent, proof(QuadraticEngineDerivation.Image(outcome.evidence)),
                            )
                            is PolynomialObjectiveResult.Infeasible -> QuadraticRelaxationResult.Infeasible(condition)
                            is PolynomialObjectiveResult.Unknown -> QuadraticRelaxationResult.Unknown(outcome.resource)
                        }
                    }
                }
            }
            conclude(result, searched, algebraic)
        } catch (_: PolynomialInterrupted) {
            conclude(QuadraticRelaxationResult.Unknown(), false, algebraic)
        } catch (stop: PolynomialResourceLimit) {
            conclude(QuadraticRelaxationResult.Unknown(stop.resource), false, algebraic)
        } catch (_: QuadraticInterrupted) {
            conclude(QuadraticRelaxationResult.Unknown(), false, algebraic)
        }
        yield(finished)
    }.iterator()
}

// Solves one condition exactly where its rows are affine. An answer of null leaves it to the polynomial theory.
@Suppress("LongParameterList")
private class ConditionSolve(
    private val conditioned: PolynomialRealFormula,
    private val objective: PolynomialExpression,
    private val boolCount: Int,
    private val numericCount: Int,
    private val condition: PolynomialCondition,
    private val limits: PolynomialLimits,
    private val polynomial: ExecutionControl,
    private val numerical: ExecutionControl,
    private val lpEngineTuning: LpEngineTuning,
    private val arithmetic: PolynomialArithmetic,
    private val algebraic: AlgebraicArithmetic,
    private val proof: (SourceDerivation) -> SourceDerivation,
    private val onFeasible: ((QfNraAssignment) -> Unit)?,
    private val feasibilityOnly: Boolean,
) {
    private val infeasible = QuadraticRelaxationResult.Infeasible(condition)
    private val checker = QuadraticCertification(QuadraticControl(polynomial))

    fun withoutReals(): QuadraticRelaxationResult {
        val normalized = normalized(emptyMap())
        val bools = (if (normalized.isConstantFalse) null else completedBools(normalized)) ?: return infeasible
        val value = expandedPolynomial(objective, arithmetic).coefficient(Monomial.ONE)
        return minimum(QfNraAssignment(bools, emptyList()), value)
    }

    @Suppress("ReturnCount")
    suspend fun <R : Any> SequenceScope<R?>.withReals(fixed: Map<Int, BigFraction>): QuadraticRelaxationResult? {
        val normalized = normalized(fixed)
        if (normalized.isConstantFalse) return infeasible
        val direct = if (normalized.booleanVariables.isEmpty()) {
            normalized.conjunctiveAtoms(arithmetic, Int.MAX_VALUE)
        } else null
        if (direct != null && direct.all { isAffinePolynomial(it.polynomial) }) {
            val propagated = propagateConstantFixings(direct, fixed, arithmetic) ?: return infeasible
            val expanded = expandedPolynomial(objective, arithmetic, propagated.fixed)
            val freeVars = collectFreeVariables(propagated.atoms, expanded, arithmetic)
            if (freeVars.isEmpty()) return singlePoint(expanded, assumedBools(), propagated.fixed, null)
            return solveAffine(propagated.atoms, expanded, freeVars, propagated.fixed, null)
        }
        val reduction = awaitResult(PolynomialFormulaReduction.prepare(normalized, numericCount, arithmetic))
        if (reduction.inconsistent) return infeasible
        val expanded = expandedPolynomial(objective, arithmetic, fixed)
        val reduced = try {
            reduction.substituteForward(expanded, arithmetic)
        } catch (_: PolynomialResourceLimit) {
            null
        } ?: return null
        if (reduction.booleanDefinitions.isNotEmpty()) return null
        val freeVars = collectFreeVariables(reduction.formula.atoms, reduced, arithmetic)
        if (freeVars.isEmpty()) {
            val bools = completedBools(reduction.formula) ?: return infeasible
            return singlePoint(reduced, bools, fixed, reduction)
        }
        if (reduction.formula.booleanVariables.isNotEmpty()) return null
        val conjuncts = reduction.formula.conjunctiveAtoms(arithmetic, Int.MAX_VALUE) ?: return null
        if (!conjuncts.all { isAffinePolynomial(it.polynomial) }) return null
        val (constant, open) = conjuncts.partition {
            arithmetic.step()
            it.polynomial.variables.isEmpty()
        }
        if (!constant.all { it.constantTruth() }) return infeasible
        return solveAffine(open, reduced, freeVars, fixed, reduction)
    }

    private fun normalized(fixed: Map<Int, BigFraction>): PolynomialFormula = PolynomialFormula.normalize(
        PolynomialBooleanCondition.apply(conditioned, condition.bools, arithmetic::step), arithmetic, fixed,
    )

    private fun assumedBools(completed: BooleanArray? = null) = BooleanArray(boolCount) {
        arithmetic.step()
        condition.bools[it] ?: completed?.get(it) ?: false
    }

    // Booleans that satisfy a formula whose atoms are all constant.
    private fun completedBools(formula: PolynomialFormula): BooleanArray? {
        val atomTruths = IntArray(formula.atoms.size) { index ->
            arithmetic.step()
            if (formula.atoms[index].constantTruth()) PolynomialFormula.TRUE else PolynomialFormula.FALSE
        }
        return formula.completeBooleans(boolCount, atomTruths, arithmetic)?.let(::assumedBools)
    }

    private fun minimum(
        assignment: QfNraAssignment,
        value: BigFraction,
        attained: Boolean = true,
        bound: SourceDerivation = QuadraticEngineDerivation.Condition(condition),
    ) = QuadraticRelaxationResult.Minimum(assignment, algebraic.rational(value), attained, proof(bound))

    private fun verify(assignment: QfNraAssignment, value: BigFraction?) =
        verifyExactAssignment(conditioned, objective, boolCount, assignment, value, arithmetic, algebraic)

    private suspend fun <R : Any> SequenceScope<R?>.singlePoint(
        objectivePoly: Polynomial,
        bools: BooleanArray,
        fixed: Map<Int, BigFraction>,
        reduction: PolynomialFormulaReduction?,
    ): QuadraticRelaxationResult {
        val assignment = assignment(bools, fixed, reduction)
        val value = objectivePoly.coefficient(Monomial.ONE)
        verify(assignment, value)
        return minimum(assignment, value)
    }

    private suspend fun <R : Any> SequenceScope<R?>.solveAffine(
        atoms: List<PolynomialAtom>,
        objectivePoly: Polynomial,
        freeVars: List<Int>,
        fixed: Map<Int, BigFraction>,
        reduction: PolynomialFormulaReduction?,
    ): QuadraticRelaxationResult? {
        val outcome = when (val solved = solveCompactAffine(atoms, objectivePoly, freeVars)) {
            CompactAffineOutcome.Infeasible -> return infeasible
            CompactAffineOutcome.Undecided -> return null
            is CompactAffineOutcome.Point -> solved
        }
        val coordinates = LinkedHashMap(fixed)
        for ((index, id) in freeVars.withIndex()) coordinates[id] = outcome.point[index]
        val assignment = assignment(assumedBools(), coordinates, reduction)
        verify(assignment, outcome.value)
        val value = outcome.value ?: return QuadraticRelaxationResult.Unbounded(
            assignment, proof(QuadraticEngineDerivation.Condition(condition)),
        )
        outcome.optimum?.let {
            val convex = ConvexPolynomialOptimum(conditioned, objective, assignment, it, condition.bools)
            return minimum(assignment, value, bound = QuadraticEngineDerivation.Convex(convex))
        }
        onFeasible?.invoke(assignment)
        return if (feasibilityOnly) minimum(assignment, value, attained = false) else null
    }

    // The source assignment at [coordinates], zero where they and [reduction] leave a variable open.
    private suspend fun <R : Any> SequenceScope<R?>.assignment(
        bools: BooleanArray,
        coordinates: Map<Int, BigFraction>,
        reduction: PolynomialFormulaReduction?,
    ): QfNraAssignment {
        val kept = LinkedHashMap<Int, AlgebraicReal>(numericCount)
        for (id in 0 until numericCount) {
            arithmetic.step()
            if (reduction == null || id !in reduction.eliminatedVariables) {
                kept[id] = algebraic.rational(coordinates[id] ?: BigFraction.ZERO)
            }
        }
        val full = if (reduction == null) kept
        else awaitResult(reduction.prepareReconstruction(kept, arithmetic, algebraic))
        return QfNraAssignment(bools, List(numericCount) { id ->
            arithmetic.step()
            full[id] ?: algebraic.rational(BigFraction.ZERO)
        })
    }

    @Suppress("ReturnCount")
    private fun solveCompactAffine(
        atoms: List<PolynomialAtom>,
        objectivePoly: Polynomial,
        freeVars: List<Int>,
    ): CompactAffineOutcome {
        val n = freeVars.size
        val varToCompact = MutableIntIntMap()
        for (i in 0 until n) {
            arithmetic.step()
            varToCompact.put(freeVars[i], i)
        }
        val compactAtoms = atoms.map { atom ->
            PolynomialAtom(remapPolynomial(atom.polynomial, varToCompact, arithmetic), atom.relation)
        }
        val rows = compactAffineRows(compactAtoms, n, arithmetic) ?: return CompactAffineOutcome.Undecided
        val control = QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells)
        val compactObjective = remapPolynomial(objectivePoly, varToCompact, arithmetic)
        val model = withinMatrixLimit { compactQuadraticModel(rows, compactObjective, n, arithmetic, control) }
        val optimum = model?.let { withinMatrixLimit { tryConvexCompactOptimum(it, control) } }
        if (optimum != null) return CompactAffineOutcome.Point(optimum.point, optimum.bound.value, optimum)
        val point = when (val feasible = findExactLinearFeasiblePoint(rows, n)) {
            ExactLinearFeasibility.Infeasible -> return CompactAffineOutcome.Infeasible
            ExactLinearFeasibility.Undecided -> return CompactAffineOutcome.Undecided
            is ExactLinearFeasibility.Feasible -> feasible.point
        }
        if (model != null && hasUnboundedCoordinateRay(model, point, checker)) {
            return CompactAffineOutcome.Point(point, value = null)
        }
        val coordinates = freeVars.indices.associate { freeVars[it] to algebraic.rational(point[it]) }
        val value = checkNotNull(algebraic.evaluate(objectivePoly, coordinates).rational)
        return CompactAffineOutcome.Point(point, value)
    }

    @Suppress("ReturnCount")
    private fun findExactLinearFeasiblePoint(rows: List<QuadraticRow>, dimension: Int): ExactLinearFeasibility {
        val origin = List(dimension) { BigFraction.ZERO }
        if (checker.feasible(rows, origin)) return ExactLinearFeasibility.Feasible(origin)
        val lower = HashMap<Int, BigFraction>()
        val upper = HashMap<Int, BigFraction>()
        for (row in rows) {
            arithmetic.step()
            val coefficients = row.coefficients
            val column = coefficients.indices.singleOrNull { !coefficients[it].isZero } ?: continue
            val bound = row.rhs * coefficients[column].reciprocal()
            val equality = row.relation == QuadraticRowRelation.EQ
            val rising = coefficients[column].signum() > 0
            if (equality || rising) upper.tighten(column, bound, upper = true)
            if (equality || !rising) lower.tighten(column, bound, upper = false)
        }
        if (boundsCross(lower, upper, arithmetic)) return ExactLinearFeasibility.Infeasible
        val half = BigFraction.ofLong(2).reciprocal()
        val clamped = List(dimension) { j ->
            val lo = lower[j]
            val hi = upper[j]
            when {
                lo != null && hi != null -> (lo + hi) * half
                lo != null && lo.signum() > 0 -> lo
                hi != null && hi.signum() < 0 -> hi
                else -> BigFraction.ZERO
            }
        }
        if (checker.feasible(rows, clamped)) return ExactLinearFeasibility.Feasible(clamped)
        val inequalities = ArrayList<ExactRationalInequality>(rows.size * 2)
        for (row in rows) {
            arithmetic.step()
            val dense = row.coefficients
            val columns = dense.indices.filter { !dense[it].isZero }.toIntArray()
            if (columns.isEmpty()) {
                if (!row.relation.holds(row.rhs.negated().signum())) return ExactLinearFeasibility.Infeasible
                continue
            }
            val coefficients = columns.map { dense[it] }
            val strict = row.relation == QuadraticRowRelation.LT
            inequalities.add(ExactRationalInequality(columns, coefficients, row.rhs, strict))
            if (row.relation == QuadraticRowRelation.EQ) {
                inequalities.add(
                    ExactRationalInequality(columns, coefficients.map { it.negated() }, row.rhs.negated(), false),
                )
            }
        }
        val budget = SourceLpBudget(
            solveContext = { LpSolveContext.Production.copy(tuning = lpEngineTuning) },
        )
        val lpResult = SourceLp(inequalities, dimension, budget).use { it.solve(cancellation = polynomial) }
        if (polynomial()) throw PolynomialInterrupted()
        if (lpResult?.verdict == LpVerdict.INFEASIBLE) return ExactLinearFeasibility.Infeasible
        val point = lpResult?.exactPrimal?.take(dimension)
        return if (point != null && checker.feasible(rows, point)) ExactLinearFeasibility.Feasible(point)
        else ExactLinearFeasibility.Undecided
    }
}

private sealed interface CompactAffineOutcome {
    // A feasible point with its objective value, null when the objective is unbounded from there.
    class Point(
        val point: List<BigFraction>,
        val value: BigFraction?,
        val optimum: CheckedQuadraticOptimum? = null,
    ) : CompactAffineOutcome
    data object Infeasible : CompactAffineOutcome
    data object Undecided : CompactAffineOutcome
}

private sealed interface ExactLinearFeasibility {
    class Feasible(val point: List<BigFraction>) : ExactLinearFeasibility
    data object Infeasible : ExactLinearFeasibility
    data object Undecided : ExactLinearFeasibility
}

private fun boundsCross(
    lower: Map<Int, BigFraction>,
    upper: Map<Int, BigFraction>,
    arithmetic: PolynomialArithmetic,
): Boolean = lower.any { (id, value) ->
    arithmetic.step()
    upper[id]?.let { value > it } == true
}

private inline fun <T : Any> withinMatrixLimit(solve: () -> T?): T? = try {
    solve()
} catch (stop: QuadraticInterrupted) {
    if (stop.reason != QuadraticStop.MATRIX_LIMIT) throw stop
    null
}

private fun hasUnboundedCoordinateRay(
    model: QuadraticModel,
    base: List<BigFraction>,
    checker: QuadraticCertification,
): Boolean {
    val n = model.dimension
    val hessian = model.hessian
    val linear = model.linear
    for (j in 0 until n) {
        val hjj = hessian[j][j]
        if (hjj.signum() > 0) continue
        var slope = linear[j]
        for (k in 0 until n) {
            val hjk = hessian[j][k]
            val bk = base[k]
            if (!hjk.isZero && !bk.isZero) slope += hjk * bk
        }
        if (hjj.isZero && slope.isZero) continue
        val sign = if (slope.signum() > 0) BigFraction.MINUS_ONE else BigFraction.ONE
        val dir = List(n) { if (it == j) sign else BigFraction.ZERO }
        if (checker.unbounded(model, base, dir) != null) return true
        if (hjj.signum() < 0) {
            val opp = List(n) { if (it == j) sign.negated() else BigFraction.ZERO }
            if (checker.unbounded(model, base, opp) != null) return true
        }
    }
    return false
}

private class PropagatedAffine(val atoms: List<PolynomialAtom>, val fixed: Map<Int, BigFraction>)

@Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
private fun propagateConstantFixings(
    atoms: List<PolynomialAtom>,
    initialFixed: Map<Int, BigFraction>,
    arithmetic: PolynomialArithmetic,
): PropagatedAffine? {
    val fixed = LinkedHashMap(initialFixed)
    var current = atoms
    while (true) {
        val discovered = LinkedHashMap<Int, BigFraction>()
        val remaining = ArrayList<PolynomialAtom>(current.size)
        for (atom in current) {
            arithmetic.step()
            val poly = atom.polynomial
            val vars = poly.variables
            if (vars.isEmpty()) {
                if (!atom.constantTruth()) return null
                continue
            }
            if (atom.relation == PolynomialRelation.EQ && vars.size == 1) {
                val v = vars.single()
                if (poly.degree(v) == 1) {
                    val coeff = poly.coefficient(Monomial.variable(v))
                    val constant = poly.coefficient(Monomial.ONE)
                    val value = constant.negated() * coeff.reciprocal()
                    val existing = fixed[v] ?: discovered[v]
                    if (existing != null && existing != value) return null
                    discovered[v] = value
                    continue
                }
            }
            remaining.add(atom)
        }
        if (discovered.isEmpty()) return PropagatedAffine(remaining, fixed)
        fixed.putAll(discovered)
        current = remaining.map { atom ->
            arithmetic.step()
            var polynomial = atom.polynomial
            for (v in polynomial.variables) {
                val value = discovered[v] ?: continue
                polynomial = arithmetic.substitute(polynomial, v, Polynomial.constant(value))
            }
            PolynomialAtom(polynomial, atom.relation)
        }
    }
}

private fun isAffinePolynomial(polynomial: Polynomial): Boolean {
    for (term in polynomial.terms) {
        val m = term.monomial
        if (m.variableCount > 1 || (m.variableCount == 1 && m.univariateDegree > 1)) return false
    }
    return true
}

private fun collectFreeVariables(
    atoms: List<PolynomialAtom>,
    objective: Polynomial,
    arithmetic: PolynomialArithmetic,
): List<Int> {
    val seen = HashSet<Int>()
    for (atom in atoms) {
        for (v in atom.polynomial.variables) {
            arithmetic.step()
            seen.add(v)
        }
    }
    for (v in objective.variables) {
        arithmetic.step()
        seen.add(v)
    }
    return seen.sorted()
}

private fun remapPolynomial(
    polynomial: Polynomial,
    varToCompact: MutableIntIntMap,
    arithmetic: PolynomialArithmetic,
): Polynomial {
    if (polynomial.terms.isEmpty()) return polynomial
    val terms = ArrayList<PolynomialTerm>(polynomial.terms.size)
    for (term in polynomial.terms) {
        arithmetic.step()
        val m = term.monomial
        if (m.variableCount == 0) {
            terms.add(term)
        } else {
            val mapped = LinkedHashMap<Int, Int>(m.variableCount)
            for (k in 0 until m.variableCount) {
                mapped[varToCompact.getOrDefault(m.variableAt(k), -1)] = m.degreeAt(k)
            }
            terms.add(PolynomialTerm(Monomial.of(mapped), term.coefficient))
        }
    }
    return Polynomial.of(terms)
}
