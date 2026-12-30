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
import com.eignex.klause.simplex.exact.ExactRationalInequality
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
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.awaitNext
import com.eignex.klause.util.awaitResult
import com.eignex.klause.util.earlierDeadline
import com.eignex.klause.util.resumeOwned
import com.eignex.util.collections.IntArrayList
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
            val conflicting = lower.any { (id, value) ->
                arithmetic.step()
                upper[id]?.let { value > it } == true
            }
            var searched = false
            val result: QuadraticRelaxationResult = if (conflicting) {
                QuadraticRelaxationResult.Infeasible(condition)
            } else {
                val conditioned = condition.apply(formula, boolCount, numericCount, arithmetic::step)
                val fixed = LinkedHashMap<Int, BigFraction>()
                for ((id, value) in lower) {
                    arithmetic.step()
                    if (upper[id] == value) fixed[id] = value
                }
                val fast: QuadraticRelaxationResult? = if (numericCount == 0) {
                    solveZeroRealCondition(conditioned, objective, boolCount, condition, arithmetic, algebraic, ::proof)
                } else {
                    solveReducedCondition(
                        conditioned, objective, boolCount, numericCount, condition, fixed, limits,
                        polynomial, numerical, tuning.lpEngine, arithmetic, algebraic, ::proof,
                        onFeasible, feasibilityOnly,
                    )
                }
                when {
                    fast != null -> fast
                    feasibilityOnly -> {
                        val fibre = QfNraQuery(
                            conditioned, boolCount, numericCount,
                            QfNraParams(
                                polynomial, polynomialLimits = limits,
                                bnbTuning = tuning.bnb, lpEngineTuning = tuning.lpEngine,
                            ),
                            condition,
                        )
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
                            formula, objective, boolCount, numericCount,
                            QfNraParams(
                                polynomial, polynomialLimits = limits,
                                bnbTuning = tuning.bnb, lpEngineTuning = tuning.lpEngine,
                            ),
                            condition,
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

private fun solveZeroRealCondition(
    conditioned: PolynomialRealFormula,
    objective: PolynomialExpression,
    boolCount: Int,
    condition: PolynomialCondition,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    proof: (SourceDerivation) -> SourceDerivation,
): QuadraticRelaxationResult {
    val substituted = PolynomialBooleanCondition.apply(conditioned, condition.bools, arithmetic::step)
    val normalized = PolynomialFormula.normalize(substituted, arithmetic)
    val completed = if (normalized.isConstantFalse) null else {
        val atomTruths = IntArray(normalized.atoms.size) { index ->
            arithmetic.step()
            if (normalized.atoms[index].constantTruth()) PolynomialFormula.TRUE else PolynomialFormula.FALSE
        }
        normalized.completeBooleans(boolCount, atomTruths, arithmetic)
    } ?: return QuadraticRelaxationResult.Infeasible(condition)
    val bools = BooleanArray(boolCount) {
        arithmetic.step()
        condition.bools[it] ?: completed[it]
    }
    val assignment = QfNraAssignment(bools, emptyList())
    val value = expandedPolynomial(objective, arithmetic).coefficient(Monomial.ONE)
    return QuadraticRelaxationResult.Minimum(
        assignment, algebraic.rational(value), true, proof(QuadraticEngineDerivation.Condition(condition)),
    )
}

@Suppress("LongParameterList", "LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
private suspend fun <R : Any> SequenceScope<R?>.solveReducedCondition(
    conditioned: PolynomialRealFormula,
    objective: PolynomialExpression,
    boolCount: Int,
    numericCount: Int,
    condition: PolynomialCondition,
    fixed: Map<Int, BigFraction>,
    limits: PolynomialLimits,
    polynomial: ExecutionControl,
    numerical: ExecutionControl,
    lpEngineTuning: LpEngineTuning,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    proof: (SourceDerivation) -> SourceDerivation,
    onFeasible: ((QfNraAssignment) -> Unit)?,
    feasibilityOnly: Boolean,
): QuadraticRelaxationResult? {
    val substituted = PolynomialBooleanCondition.apply(conditioned, condition.bools, arithmetic::step)
    val normalized = PolynomialFormula.normalize(substituted, arithmetic, fixed)
    if (normalized.isConstantFalse) return QuadraticRelaxationResult.Infeasible(condition)
    val directConjuncts = if (normalized.booleanVariables.isEmpty()) {
        normalized.conjunctiveAtoms(arithmetic, Int.MAX_VALUE)
    } else null
    val allAffine = directConjuncts != null && directConjuncts.all { isAffinePolynomial(it.polynomial) }
    if (allAffine) {
        val propagated = propagateConstantFixings(directConjuncts, fixed, arithmetic)
            ?: return QuadraticRelaxationResult.Infeasible(condition)
        val remainingAtoms = propagated.atoms
        val allFixed = propagated.fixed
        val expandedObj = expandedPolynomial(objective, arithmetic, allFixed)
        val freeVars = collectFreeVariables(remainingAtoms, expandedObj, arithmetic)
        if (freeVars.isEmpty()) {
            val bools = BooleanArray(boolCount) {
                arithmetic.step()
                condition.bools[it] ?: false
            }
            val reals = List(numericCount) { id ->
                arithmetic.step()
                algebraic.rational(allFixed[id] ?: BigFraction.ZERO)
            }
            val assignment = QfNraAssignment(bools, reals)
            val value = expandedObj.coefficient(Monomial.ONE)
            verifyExactAssignment(conditioned, objective, boolCount, assignment, value, arithmetic, algebraic)
            return QuadraticRelaxationResult.Minimum(
                assignment, algebraic.rational(value), true, proof(QuadraticEngineDerivation.Condition(condition)),
            )
        }
        val outcome = solveCompactAffine(
            remainingAtoms, expandedObj, freeVars, limits, polynomial, numerical, lpEngineTuning, arithmetic,
        )
        return handleCompactOutcome(
            outcome, conditioned, objective, boolCount, numericCount, condition, freeVars, allFixed,
            reduction = null, arithmetic, algebraic, proof, onFeasible, feasibilityOnly,
        )
    }
    val reduction = awaitResult(PolynomialFormulaReduction.prepare(normalized, numericCount, arithmetic))
    if (reduction.inconsistent) return QuadraticRelaxationResult.Infeasible(condition)
    val expandedObj = expandedPolynomial(objective, arithmetic, fixed)
    val reducedObj = try {
        reduction.substituteForward(expandedObj, arithmetic)
    } catch (_: PolynomialResourceLimit) {
        null
    } ?: return null
    if (reduction.booleanDefinitions.isNotEmpty()) return null
    val freeVars = collectFreeVariables(reduction.formula.atoms, reducedObj, arithmetic)
    if (freeVars.isEmpty()) {
        val atomTruths = IntArray(reduction.formula.atoms.size) { index ->
            arithmetic.step()
            if (reduction.formula.atoms[index].constantTruth()) PolynomialFormula.TRUE else PolynomialFormula.FALSE
        }
        val completed = reduction.formula.completeBooleans(boolCount, atomTruths, arithmetic)
            ?: return QuadraticRelaxationResult.Infeasible(condition)
        val initial = LinkedHashMap<Int, AlgebraicReal>(numericCount)
        for (id in 0 until numericCount) {
            arithmetic.step()
            if (id !in reduction.eliminatedVariables) {
                initial[id] = algebraic.rational(fixed[id] ?: BigFraction.ZERO)
            }
        }
        val reconstructed = awaitResult(reduction.prepareReconstruction(initial, arithmetic, algebraic))
        val bools = BooleanArray(boolCount) {
            arithmetic.step()
            condition.bools[it] ?: completed[it]
        }
        val reals = List(numericCount) { id ->
            arithmetic.step()
            reconstructed[id] ?: algebraic.rational(BigFraction.ZERO)
        }
        val assignment = QfNraAssignment(bools, reals)
        val value = reducedObj.coefficient(Monomial.ONE)
        verifyExactAssignment(conditioned, objective, boolCount, assignment, value, arithmetic, algebraic)
        return QuadraticRelaxationResult.Minimum(
            assignment, algebraic.rational(value), true, proof(QuadraticEngineDerivation.Condition(condition)),
        )
    }
    if (reduction.formula.booleanVariables.isNotEmpty()) return null
    val reducedConjuncts = reduction.formula.conjunctiveAtoms(arithmetic, Int.MAX_VALUE) ?: return null
    if (!reducedConjuncts.all { isAffinePolynomial(it.polynomial) }) return null
    val nonConstant = ArrayList<PolynomialAtom>(reducedConjuncts.size)
    for (atom in reducedConjuncts) {
        arithmetic.step()
        if (atom.polynomial.variables.isEmpty()) {
            if (!atom.constantTruth()) return QuadraticRelaxationResult.Infeasible(condition)
        } else {
            nonConstant.add(atom)
        }
    }
    val outcome = solveCompactAffine(
        nonConstant, reducedObj, freeVars, limits, polynomial, numerical, lpEngineTuning, arithmetic,
    )
    return handleCompactOutcome(
        outcome, conditioned, objective, boolCount, numericCount, condition, freeVars, fixed,
        reduction = reduction, arithmetic, algebraic, proof, onFeasible, feasibilityOnly,
    )
}

private sealed interface CompactAffineOutcome {
    class Optimal(val point: List<BigFraction>, val value: BigFraction, val cert: CheckedQuadraticOptimum) :
        CompactAffineOutcome
    data object Infeasible : CompactAffineOutcome
    class Unbounded(val point: List<BigFraction>) : CompactAffineOutcome
    class FeasiblePoint(val point: List<BigFraction>, val value: BigFraction) : CompactAffineOutcome
    data object Undecided : CompactAffineOutcome
}

@Suppress("LongParameterList", "ReturnCount")
private suspend fun <R : Any> SequenceScope<R?>.buildCompactAssignment(
    compactPoint: List<BigFraction>,
    boolCount: Int,
    numericCount: Int,
    condition: PolynomialCondition,
    freeVars: List<Int>,
    fixed: Map<Int, BigFraction>,
    reduction: PolynomialFormulaReduction?,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
): QfNraAssignment {
    val bools = BooleanArray(boolCount) {
        arithmetic.step()
        condition.bools[it] ?: false
    }
    val initial = LinkedHashMap<Int, AlgebraicReal>(numericCount)
    for ((index, id) in freeVars.withIndex()) {
        arithmetic.step()
        initial[id] = algebraic.rational(compactPoint[index])
    }
    for ((id, value) in fixed) {
        arithmetic.step()
        if (id !in initial) initial[id] = algebraic.rational(value)
    }
    val eliminated = reduction?.eliminatedVariables.orEmpty()
    for (id in 0 until numericCount) {
        arithmetic.step()
        if (id !in initial && id !in eliminated) initial[id] = algebraic.rational(BigFraction.ZERO)
    }
    val full = if (reduction != null) {
        awaitResult(reduction.prepareReconstruction(initial, arithmetic, algebraic))
    } else initial
    val reals = List(numericCount) { id ->
        arithmetic.step()
        full[id] ?: algebraic.rational(BigFraction.ZERO)
    }
    return QfNraAssignment(bools, reals)
}

@Suppress("LongParameterList")
private suspend fun <R : Any> SequenceScope<R?>.handleCompactOutcome(
    outcome: CompactAffineOutcome,
    conditioned: PolynomialRealFormula,
    objective: PolynomialExpression,
    boolCount: Int,
    numericCount: Int,
    condition: PolynomialCondition,
    freeVars: List<Int>,
    fixed: Map<Int, BigFraction>,
    reduction: PolynomialFormulaReduction?,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    proof: (SourceDerivation) -> SourceDerivation,
    onFeasible: ((QfNraAssignment) -> Unit)?,
    feasibilityOnly: Boolean,
): QuadraticRelaxationResult? = when (outcome) {
    is CompactAffineOutcome.Optimal -> {
        val assignment = buildCompactAssignment(
            outcome.point, boolCount, numericCount, condition, freeVars, fixed, reduction, arithmetic, algebraic,
        )
        verifyExactAssignment(conditioned, objective, boolCount, assignment, outcome.value, arithmetic, algebraic)
        val convex = ConvexPolynomialOptimum(conditioned, objective, assignment, outcome.cert, condition.bools)
        QuadraticRelaxationResult.Minimum(
            assignment, algebraic.rational(outcome.value), true,
            proof(QuadraticEngineDerivation.Convex(convex)),
        )
    }
    CompactAffineOutcome.Infeasible -> QuadraticRelaxationResult.Infeasible(condition)
    is CompactAffineOutcome.Unbounded -> {
        val assignment = buildCompactAssignment(
            outcome.point, boolCount, numericCount, condition, freeVars, fixed, reduction, arithmetic, algebraic,
        )
        verifyExactAssignment(conditioned, objective, boolCount, assignment, null, arithmetic, algebraic)
        QuadraticRelaxationResult.Unbounded(assignment, proof(QuadraticEngineDerivation.Condition(condition)))
    }
    is CompactAffineOutcome.FeasiblePoint -> {
        val assignment = buildCompactAssignment(
            outcome.point, boolCount, numericCount, condition, freeVars, fixed, reduction, arithmetic, algebraic,
        )
        verifyExactAssignment(conditioned, objective, boolCount, assignment, outcome.value, arithmetic, algebraic)
        onFeasible?.invoke(assignment)
        if (feasibilityOnly) {
            QuadraticRelaxationResult.Minimum(
                assignment, algebraic.rational(outcome.value), false,
                proof(QuadraticEngineDerivation.Condition(condition)),
            )
        } else null
    }
    CompactAffineOutcome.Undecided -> null
}

@Suppress("LongParameterList", "ReturnCount")
private fun solveCompactAffine(
    atoms: List<PolynomialAtom>,
    objectivePoly: Polynomial,
    freeVars: List<Int>,
    limits: PolynomialLimits,
    polynomial: ExecutionControl,
    numerical: ExecutionControl,
    lpEngineTuning: LpEngineTuning,
    arithmetic: PolynomialArithmetic,
): CompactAffineOutcome {
    val n = freeVars.size
    val varToCompact = MutableIntIntMap()
    for (i in 0 until n) {
        arithmetic.step()
        varToCompact.put(freeVars[i], i)
    }
    val remappedAtoms = atoms.map { atom ->
        PolynomialAtom(remapPolynomial(atom.polynomial, varToCompact, arithmetic), atom.relation)
    }
    val remappedObj = remapPolynomial(objectivePoly, varToCompact, arithmetic)
    val quadControl = QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells)
    val compactModel: QuadraticModel? = try {
        compactQuadraticModel(remappedAtoms, remappedObj, n, arithmetic, quadControl)
    } catch (stop: QuadraticInterrupted) {
        if (stop.reason != QuadraticStop.MATRIX_LIMIT) throw stop
        null
    }
    if (compactModel != null) {
        val convex = try {
            tryConvexCompactOptimum(compactModel, quadControl)
        } catch (stop: QuadraticInterrupted) {
            if (stop.reason != QuadraticStop.MATRIX_LIMIT) throw stop
            null
        }
        if (convex != null) return CompactAffineOutcome.Optimal(convex.point, convex.bound.value, convex)
    }
    val rows = compactAffineRows(remappedAtoms, n, arithmetic) ?: return CompactAffineOutcome.Undecided
    val feasible = findExactLinearFeasiblePoint(rows, n, polynomial, lpEngineTuning, arithmetic)
    return when (feasible) {
        ExactLinearFeasibility.Infeasible -> CompactAffineOutcome.Infeasible
        ExactLinearFeasibility.Undecided -> CompactAffineOutcome.Undecided
        is ExactLinearFeasibility.Feasible -> {
            val point = feasible.point
            if (compactModel != null) {
                val checker = QuadraticCertification(QuadraticControl(polynomial))
                if (hasUnboundedCoordinateRay(compactModel, point, checker)) {
                    return CompactAffineOutcome.Unbounded(point)
                }
                CompactAffineOutcome.FeasiblePoint(point, checker.evaluate(compactModel, point))
            } else {
                CompactAffineOutcome.FeasiblePoint(point, evaluateRationalPolynomial(remappedObj, point, arithmetic))
            }
        }
    }
}

private sealed interface ExactLinearFeasibility {
    class Feasible(val point: List<BigFraction>) : ExactLinearFeasibility
    data object Infeasible : ExactLinearFeasibility
    data object Undecided : ExactLinearFeasibility
}

private fun exactRowsFeasible(
    rows: List<QuadraticRow>,
    rowCoeffs: List<List<BigFraction>>,
    point: List<BigFraction>,
    arithmetic: PolynomialArithmetic,
): Boolean {
    for (r in rows.indices) {
        arithmetic.step()
        val row = rows[r]
        val coeffs = rowCoeffs[r]
        var sum = row.rhs.negated()
        for (j in coeffs.indices) {
            val c = coeffs[j]
            val p = point[j]
            if (c.isZero || p.isZero) continue
            arithmetic.step()
            sum += c * p
        }
        val sign = sum.signum()
        val ok = when (row.relation) {
            QuadraticRowRelation.LE -> sign <= 0
            QuadraticRowRelation.LT -> sign < 0
            QuadraticRowRelation.EQ -> sign == 0
        }
        if (!ok) return false
    }
    return true
}

@Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
private fun findExactLinearFeasiblePoint(
    rows: List<QuadraticRow>,
    dimension: Int,
    polynomial: ExecutionControl,
    lpEngineTuning: LpEngineTuning,
    arithmetic: PolynomialArithmetic,
): ExactLinearFeasibility {
    val rowCoeffs = List(rows.size) { r ->
        arithmetic.step()
        rows[r].coefficients
    }
    val zeroPoint = List(dimension) { BigFraction.ZERO }
    if (exactRowsFeasible(rows, rowCoeffs, zeroPoint, arithmetic)) return ExactLinearFeasibility.Feasible(zeroPoint)
    val lower = arrayOfNulls<BigFraction>(dimension)
    val upper = arrayOfNulls<BigFraction>(dimension)
    for (r in rows.indices) {
        arithmetic.step()
        val row = rows[r]
        val coeffs = rowCoeffs[r]
        var singleCol = -1
        var count = 0
        for (j in 0 until dimension) {
            if (!coeffs[j].isZero) {
                singleCol = j
                if (++count > 1) break
            }
        }
        if (count != 1) continue
        val coeff = coeffs[singleCol]
        val bound = row.rhs * coeff.reciprocal()
        when {
            row.relation == QuadraticRowRelation.EQ -> {
                lower[singleCol] = lower[singleCol]?.let { maxOf(it, bound) } ?: bound
                upper[singleCol] = upper[singleCol]?.let { minOf(it, bound) } ?: bound
            }
            coeff.signum() > 0 -> upper[singleCol] = upper[singleCol]?.let { minOf(it, bound) } ?: bound
            else -> lower[singleCol] = lower[singleCol]?.let { maxOf(it, bound) } ?: bound
        }
    }
    for (j in 0 until dimension) {
        val lo = lower[j]
        val hi = upper[j]
        if (lo != null && hi != null && lo > hi) return ExactLinearFeasibility.Infeasible
    }
    val half = BigFraction.ofLong(2).reciprocal()
    val clamped = List(dimension) { j ->
        val lo = lower[j]
        val hi = upper[j]
        when {
            lo != null && hi != null -> (lo + hi) * half
            lo != null -> if (lo.signum() > 0) lo else BigFraction.ZERO
            hi != null -> if (hi.signum() < 0) hi else BigFraction.ZERO
            else -> BigFraction.ZERO
        }
    }
    if (exactRowsFeasible(rows, rowCoeffs, clamped, arithmetic)) return ExactLinearFeasibility.Feasible(clamped)
    val inequalities = ArrayList<ExactRationalInequality>(rows.size * 2)
    for (r in rows.indices) {
        arithmetic.step()
        val row = rows[r]
        val rawCoeffs = rowCoeffs[r]
        val cols = IntArrayList()
        val coeffs = ArrayList<BigFraction>()
        for (j in 0 until dimension) {
            val c = rawCoeffs[j]
            if (!c.isZero) {
                cols.add(j)
                coeffs.add(c)
            }
        }
        if (cols.isEmpty()) {
            val sign = row.rhs.negated().signum()
            val ok = when (row.relation) {
                QuadraticRowRelation.LE -> sign <= 0
                QuadraticRowRelation.LT -> sign < 0
                QuadraticRowRelation.EQ -> sign == 0
            }
            if (!ok) return ExactLinearFeasibility.Infeasible
            continue
        }
        val colArr = cols.toIntArray()
        when (row.relation) {
            QuadraticRowRelation.LE -> inequalities.add(ExactRationalInequality(colArr, coeffs, row.rhs, false))
            QuadraticRowRelation.LT -> inequalities.add(ExactRationalInequality(colArr, coeffs, row.rhs, true))
            QuadraticRowRelation.EQ -> {
                inequalities.add(ExactRationalInequality(colArr, coeffs, row.rhs, false))
                inequalities.add(
                    ExactRationalInequality(colArr, coeffs.map { it.negated() }, row.rhs.negated(), false),
                )
            }
        }
    }
    val budget = SourceLpBudget(
        solveContext = { LpSolveContext.Production.copy(tuning = lpEngineTuning) },
    )
    val lpResult = SourceLp(inequalities, dimension, budget).use { it.solve(cancellation = polynomial) }
    if (polynomial()) throw PolynomialInterrupted()
    val primal = lpResult?.exactPrimal
    return when {
        lpResult?.verdict == LpVerdict.INFEASIBLE -> ExactLinearFeasibility.Infeasible
        primal != null -> {
            val point = primal.take(dimension)
            if (exactRowsFeasible(rows, rowCoeffs, point, arithmetic)) ExactLinearFeasibility.Feasible(point)
            else ExactLinearFeasibility.Undecided
        }
        else -> ExactLinearFeasibility.Undecided
    }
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
        val substituted = ArrayList<PolynomialAtom>(remaining.size)
        for (atom in remaining) {
            arithmetic.step()
            var poly = atom.polynomial
            for (v in poly.variables) {
                val value = discovered[v] ?: continue
                poly = arithmetic.substitute(poly, v, Polynomial.constant(value))
            }
            if (poly.variables.isEmpty()) {
                if (!PolynomialAtom(poly, atom.relation).constantTruth()) return null
            } else {
                substituted.add(PolynomialAtom(poly, atom.relation))
            }
        }
        current = substituted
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

private fun evaluateRationalPolynomial(
    polynomial: Polynomial,
    point: List<BigFraction>,
    arithmetic: PolynomialArithmetic,
): BigFraction {
    var total = BigFraction.ZERO
    for (term in polynomial.terms) {
        arithmetic.step()
        var prod = term.coefficient
        val m = term.monomial
        for (k in 0 until m.variableCount) {
            val value = point[m.variableAt(k)]
            repeat(m.degreeAt(k)) {
                arithmetic.step()
                prod *= value
            }
        }
        total += prod
    }
    return total
}
