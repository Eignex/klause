package com.eignex.klause.solver.plan
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.localsearch.usesBuiltInScoring
import com.eignex.klause.lp.finiteRelaxationSupported
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.hasCompleteFiniteCheck
import com.eignex.klause.propagation.supportsPropagation
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.theory.EncoderFailure
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.capturedEncoder
import com.eignex.klause.util.MAX_EXACT_INTEGER

internal val witnessAuthority = setOf(ExecutionClaimAuthority.WITNESS)
internal val completeAuthority = ExecutionClaimAuthority.entries.toSet()
internal val sourceOperations = setOf(ExecutionOperation.SATISFY, ExecutionOperation.OPTIMIZE)
internal val finiteOperations = ExecutionOperation.entries.toSet()

internal fun unavailableStrategy(decline: ExecutionDecline): ComponentStrategySupport =
    ComponentStrategySupport(ProcedureCompleteness.UNAVAILABLE, emptySet(), listOf(decline))

internal fun Problem.unplacedArithmeticContract(
    projections: PreparedFactorProjections? = null,
    encoding: EncoderFailure? = null,
): ComponentExecutionContract {
    val missing = unavailableStrategy(ExecutionDecline(ExecutionDeclineCause.SOURCE_COMPLETION, "unplaced-arithmetic",
        encoding?.factorIndex, PreparedPlanDecline.UNOWNED_SOURCE_COMPONENT, encoding))
    val checkedDiscrete = numRealVars == 0 && factors.indices.all { index ->
        val capabilities = projections?.capabilities(index) ?: factors[index].executionCapabilities()
        capabilities.assignmentCheck == AssignmentCheckCapability.EXACT ||
            capabilities.assignmentCheck == AssignmentCheckCapability.REDUNDANT ||
            (capabilities.assignmentCheck == AssignmentCheckCapability.UNSUPPORTED &&
                capabilities.propagationCheck == AssignmentCheckCapability.EXACT)
    }
    val local = if (checkedDiscrete) ComponentStrategySupport(
        ProcedureCompleteness.WITNESS_SEARCH, witnessAuthority) else missing
    return ComponentExecutionContract(missing, local, missing)
}

internal fun unavailableContract(
    cause: ExecutionDeclineCause,
    semantics: String,
    preparation: PreparedPlanDecline? = null,
    encoding: EncoderFailure? = null,
    factorIndex: Int? = encoding?.factorIndex,
): ComponentExecutionContract {
    val support = unavailableStrategy(ExecutionDecline(cause, semantics, factorIndex, preparation, encoding))
    return ComponentExecutionContract(support, support)
}

internal fun checkedCompletionContract(
    completeness: ProcedureCompleteness,
    authorities: Set<ExecutionClaimAuthority> = completeAuthority,
): ComponentExecutionContract = ComponentExecutionContract(
    ComponentStrategySupport(completeness, authorities),
    ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH, witnessAuthority),
)

internal fun Problem.finiteRealCompletionSupported(
    projections: PreparedFactorProjections = selectedFactorProjections(),
): Boolean = if (numRealVars == 0) {
    projections.supportsPropagation
} else {
    realLower.none { it.isNaN() } && realUpper.none { it.isNaN() } && factors.indices.all { index ->
        finiteRealFactorSupported(index, projections)
    }
}

internal fun Problem.finiteRealFactorSupported(index: Int, projections: PreparedFactorProjections): Boolean {
    val factor = factors[index]
    if (projections.capabilities(index).propagation == PropagationCapability.UNSUPPORTED) return false
    if (numRealVars == 0 || factor.variables.reals.isEmpty()) return true
    val encoder = projections.capturedEncoder(index, EncodingTarget.LINEAR) ?: return false
    if (factor is Linear && !factor.hasRealStorage) {
        return encoder.enforcesSource && factor.finiteRelaxationSupported()
    }
    if (!encoder.enforcesSource && encoder.support != EncoderSupport.CONDITIONED) return false
    if (factor is Product && factor.isMixed) return intBounds.hasLower(factor.intOperand) &&
        intBounds.hasUpper(factor.intOperand) &&
        intBounds.lower(factor.intOperand) >= -MAX_EXACT_INTEGER &&
        intBounds.upper(factor.intOperand) <= MAX_EXACT_INTEGER
    val form = if (factor is Linear && factor.isImplied) factor.guardedForm else factor.linearForm
    return (factor is Abs && factor.isReal) || (factor is Element && factor.isReal) ||
        factor is RealFiniteDomain ||
        (factor is ArrayMinMax && factor.isReal && factor.leafEnforced) ||
        (factor is Product && factor.isReal &&
            (factor.hasCompleteLpCompletion() || factor.finiteChoices?.hasGuards == false)) ||
        (factor is Power && factor.base is Power.Coordinate.Real && factor.exponent <= 1) ||
        ((form is LinearForm.Conjunction || form is LinearForm.Disjunction) &&
            form.rows.none { it.strict })
}

internal fun Problem.finiteComponentContract(
    factors: Iterable<Int>,
    integers: List<Int>,
    ownership: ComponentPlan?,
    sourceCompletion: Boolean,
    exactNeighborhood: Boolean,
    projections: PreparedFactorProjections? = null,
    enforcingFactors: Set<Int> = emptySet(),
    authorities: Set<ExecutionClaimAuthority> = completeAuthority,
): ComponentExecutionContract {
    projections?.requireSource(this)
    if (numIntVars == 0 && numRealVars == 0 && projections != null &&
        projections.uniformDeclarations && numFactors > 0
    ) {
        val selected = projections.capabilities(0)
        val exactComplete = selected.propagation != PropagationCapability.UNSUPPORTED &&
            selected.propagationCheck == AssignmentCheckCapability.EXACT
        val exactScore = selected.scoring != ScoringCapability.UNSUPPORTED &&
            (selected.assignmentCheck == AssignmentCheckCapability.EXACT ||
                selected.assignmentCheck == AssignmentCheckCapability.REDUNDANT)
        if (exactComplete && exactScore) {
            val complete = ComponentStrategySupport(ProcedureCompleteness.DECISION, authorities)
            val local = ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH, witnessAuthority)
            return ComponentExecutionContract(complete, local, local)
        }
    }
    fun capabilities(index: Int) = projections?.capabilities(index) ?: this.factors[index].executionCapabilities()
    fun completeCheck(index: Int): Boolean {
        val factor = this.factors[index]
        val selected = capabilities(index)
        if (projections?.hasCompleteFiniteCheck(index) == true ||
            selected.propagationCheck == AssignmentCheckCapability.EXACT) return true
        if (sourceCompletion && (ownership?.factorEncoded(index) == true || index in enforcingFactors)) return true
        if (factor.variables.reals.isNotEmpty()) {
            return selected.propagationCheck == AssignmentCheckCapability.SOURCE_CERTIFICATION && sourceCompletion
        }
        return false
    }
    fun scoreCheck(index: Int): Boolean = when (capabilities(index).assignmentCheck) {
        AssignmentCheckCapability.EXACT, AssignmentCheckCapability.REDUNDANT -> true
        AssignmentCheckCapability.SOURCE_CERTIFICATION -> if (this.factors[index].variables.reals.isNotEmpty()) {
            sourceCompletion
        } else completeCheck(index)
        AssignmentCheckCapability.UNSUPPORTED -> completeCheck(index)
    }

    fun refusal(cause: ExecutionDeclineCause, index: Int? = null): ComponentStrategySupport =
        unavailableStrategy(ExecutionDecline(cause, "finite", index))
    val unboundedFactor = factors.firstOrNull { index ->
        this.factors[index].intVars.any { column ->
            !intBounds.hasLower(column) || !intBounds.hasUpper(column) ||
                ownership?.intOwner(column) == IntVariableOwner.THEORY
        }
    }
    val incompleteProjection = integers.any { !intBounds.hasLower(it) || !intBounds.hasUpper(it) } ||
        unboundedFactor != null
    val unsupportedPropagation = factors.firstOrNull {
        capabilities(it).propagation == PropagationCapability.UNSUPPORTED
    }
    val missingCheck = factors.firstOrNull { !completeCheck(it) }
    val missingScoreCheck = factors.firstOrNull { !scoreCheck(it) }
    val complete = when {
        incompleteProjection -> refusal(ExecutionDeclineCause.FINITE_PROJECTION, unboundedFactor)
        unsupportedPropagation != null -> refusal(ExecutionDeclineCause.FINITE_PROJECTION, unsupportedPropagation)
        missingCheck != null -> refusal(ExecutionDeclineCause.SOURCE_COMPLETION, missingCheck)
        else -> ComponentStrategySupport(ProcedureCompleteness.DECISION, authorities)
    }
    val missingScore = factors.firstOrNull {
        capabilities(it).scoring == ScoringCapability.UNSUPPORTED
    }
    val unsupportedTimeline = factors.firstOrNull { index ->
        val factor = this.factors[index]
        factor is Cumulative && projections?.usesBuiltInScoring(index) != false && factor.intVars.any { column ->
            !intBounds.hasLower(column) || intBounds.lower(column) !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()
        }
    }
    val local = when {
        exactNeighborhood -> if (complete.runnable) {
            ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH, witnessAuthority)
        } else complete
        unsupportedPropagation != null -> refusal(ExecutionDeclineCause.FINITE_PROJECTION, unsupportedPropagation)
        missingScoreCheck != null -> refusal(ExecutionDeclineCause.SOURCE_COMPLETION, missingScoreCheck)
        missingScore != null -> refusal(ExecutionDeclineCause.HEURISTIC_PROJECTION, missingScore)
        unsupportedTimeline != null -> refusal(ExecutionDeclineCause.HEURISTIC_PROJECTION, unsupportedTimeline)
        else -> ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH, witnessAuthority)
    }
    val adaptive = if (complete.runnable) local else complete
    return ComponentExecutionContract(complete, local, adaptive)
}
