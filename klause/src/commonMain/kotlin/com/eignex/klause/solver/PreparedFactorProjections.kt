package com.eignex.klause.solver

import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RetainedFactors
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.BuiltInScoringProjectionProvider
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.ScoringProjection
import com.eignex.klause.lp.BuiltInRelaxationProjectionProvider
import com.eignex.klause.lp.LinearLpProjection
import com.eignex.klause.lp.RelaxationBuilder
import com.eignex.klause.lp.RelaxationProjection
import com.eignex.klause.lp.relaxation.LpPreparationCache
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.FactorProjectionPreparation
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.SelectedProjectionChecks
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderFailure
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.TheoryEncoding
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigInt

/**
 * Immutable source-associated mechanism selection. Factories are retained, never mutable workspaces;
 * each engine opens its own projections. Rewrites require a new binding; checked source deletions
 * can retain descriptors through their explicit factor mapping. LP template retention belongs to an
 * LP-owned preparation cache that compatible views inherit.
 */
class PreparedFactorProjections private constructor(
    /** Canonical model whose factor indices these selections describe. */
    val problem: Problem,
    /** Selectors retained for a later source rewrite. */
    val providers: FactorProjectionProviders,
    private val roles: Array<SelectedFactorRoles>,
    private val encoders: Map<EncodingTarget, Array<Encoder>> = providers.encodingTargets.associateWith { target ->
        Array(problem.numFactors) { providers.encoder.select(problem.factors[it], target) }
    },
    /** LP template retention, shared with the compatible views this selection was derived from. */
    internal val lpPreparation: LpPreparationCache = LpPreparationCache(),
) {
    internal constructor(
        problem: Problem,
        providers: FactorProjectionProviders,
        lpPreparation: LpPreparationCache = LpPreparationCache(),
    ) : this(problem, providers, problem.captureRoles(providers), lpPreparation = lpPreparation)

    /** Immutable whole-relation selection in this canonical source's factor namespace. */
    fun encoder(factorId: Int, target: EncodingTarget): Encoder = encoders.getValue(target)[factorId]

    internal fun capturedEncoder(factorId: Int, target: EncodingTarget): Encoder? =
        encoders[target]?.getOrNull(factorId)

    internal fun encoderForRequest(factorId: Int, target: EncodingTarget): Encoder? {
        val selected = capturedEncoder(factorId, target) ?: return null
        if (target != EncodingTarget.LINEAR || selected.enforcesSource || problem.numRealVars != 0) return selected
        val difference = capturedEncoder(factorId, EncodingTarget.DIFFERENCE)
            ?.takeIf { it.enforcesSource } ?: return selected
        return Encoder(difference.support) { factor, receiver ->
            difference.install(factor, object : TheoryEncoding by receiver {
                override val target: EncodingTarget get() = EncodingTarget.DIFFERENCE
            })
        }
    }

    internal fun requestEncoders(
        target: EncodingTarget,
        indices: List<Int>,
        fixedIntegers: Map<SourceIntId, BigInt> = emptyMap(),
        fixedBooleans: Map<SourceBoolId, Boolean> = emptyMap(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        completeFiniteConditions: Boolean = false,
        onFailure: (EncoderFailure) -> Unit = {},
        onDecline: (EncoderDecline) -> Unit = {},
    ): SelectedEncoderRequest? {
        require(target in encoders) { "consumer target was not captured for this source" }
        return SelectedEncoderRequest.prepare(this, target, indices, fixedIntegers, fixedBooleans,
            cancellation, completeFiniteConditions, onDecline, onFailure)
    }

    internal val nativePropagation: Boolean = roles.all { it.propagation?.builtIn == true }
    internal val builtInScoring: Boolean = roles.all { it.scoring?.builtIn == true }
    internal val builtInRelaxation: Boolean = providers.relaxation === BuiltInRelaxationProjectionProvider ||
        roles.indices.all(::usesBuiltInRelaxation)

    internal val originalChecks: SelectedProjectionChecks? = if (problem.factors.indices.any { id ->
            requiresOriginalCheck(id) && problem.factors[id].variables.reals.isEmpty() &&
                problem.factors[id] !is ObjectiveBoundFactor
        }) SelectedProjectionChecks(this) else null

    internal val requiresRealSourceCheck: Boolean = problem.factors.indices.any { id ->
        problem.factors[id].variables.reals.isNotEmpty() &&
            (capabilities(id).propagationCheck != AssignmentCheckCapability.EXACT || !usesBuiltInRelaxation(id))
    }

    /** Retain selection only for the identical canonical source; rewrites select against their own factors. */
    fun forProblem(problem: Problem): PreparedFactorProjections =
        if (this.problem === problem) this else providers.prepare(problem)

    internal fun forEngineView(view: Problem): PreparedFactorProjections = if (view === problem) this else if (
        view.numBoolVars == problem.numBoolVars && view.numIntVars == problem.numIntVars &&
        view.numRealVars == problem.numRealVars && view.numFactors == problem.numFactors &&
        view.factors.indices.all { view.factors[it] === problem.factors[it] }
    ) projected(view, IntArray(view.numFactors) { it }, null, lpPreparation.inheritedForIdenticalFactors())
    else PreparedFactorProjections(view, providers, lpPreparation = lpPreparation.inherited())

    internal fun projected(view: Problem, factorIndices: IntArray, remap: VarRemap? = null): PreparedFactorProjections =
        projected(view, factorIndices, remap, if (remap == null) lpPreparation.inherited() else LpPreparationCache())

    // Only forEngineView, after its ordered identity check, hands over the row layout token.
    private fun projected(
        view: Problem,
        factorIndices: IntArray,
        remap: VarRemap?,
        preparation: LpPreparationCache,
    ): PreparedFactorProjections {
        require(factorIndices.size == view.numFactors && factorIndices.all { it in problem.factors.indices }) {
            "projection factor mapping differs from its prepared source"
        }
        return PreparedFactorProjections(view, providers,
            Array(factorIndices.size) { roles[factorIndices[it]] },
            encoders.mapValues { (_, selected) ->
                Array(factorIndices.size) {
                    val encoder = selected[factorIndices[it]]
                    if (remap == null) encoder else encoder.remapped(remap)
                }
            },
            preparation)
    }

    internal fun retained(mapping: RetainedFactors): PreparedFactorProjections {
        requireSource(mapping.source)
        return projected(mapping.target, mapping.sourceIndices())
    }

    internal fun withAppendedFactors(view: Problem): PreparedFactorProjections {
        require(view.numFactors >= problem.numFactors &&
            problem.factors.indices.all { view.factors[it] === problem.factors[it] }) {
            "augmented factors must retain their prepared source prefix"
        }
        return PreparedFactorProjections(view, providers,
            roles + view.captureRoles(providers, problem.numFactors),
            encoders.mapValues { (target, selected) ->
                Array(view.numFactors) {
                    if (it < problem.numFactors) selected[it] else providers.encoder.select(view.factors[it], target)
                }
            })
    }

    internal fun appended(view: Problem): PreparedFactorProjections {
        require(view.numFactors == problem.numFactors + 1)
        val extra = view.factors.last()
        return PreparedFactorProjections(view, providers,
            roles + providers.captureRoles(extra),
            encoders.mapValues { (target, selected) -> selected + providers.encoder.select(extra, target) })
    }

    internal fun requireSource(problem: Problem) {
        require(this.problem === problem) { "projection selection belongs to a different canonical source" }
    }

    /** Inspect captured roles for a canonical factor; [encoder] reports arithmetic representation separately. */
    fun capabilities(factorId: Int): FactorExecutionCapabilities = roles[factorId].capabilities

    internal fun usesBuiltInPropagation(factorId: Int): Boolean = roles[factorId].propagation?.builtIn == true

    internal fun usesBuiltInScoring(factorId: Int): Boolean = roles[factorId].scoring?.builtIn == true

    internal fun replacedLast(view: Problem): PreparedFactorProjections {
        require(view.numFactors == problem.numFactors && view.numFactors > 0)
        val last = view.numFactors - 1
        val replaced = roles.copyOf()
        replaced[last] = providers.captureRoles(view.factors[last])
        return PreparedFactorProjections(view, providers,
            replaced, encoders.mapValues { (target, selected) ->
                Array(view.numFactors) {
                    if (it == last) providers.encoder.select(view.factors[it], target) else selected[it]
                }
            })
    }

    internal fun requiresOriginalScoringCheck(factorId: Int): Boolean = roles[factorId].scoring?.builtIn == false &&
        capabilities(factorId).assignmentCheck == AssignmentCheckCapability.SOURCE_CERTIFICATION &&
        problem.factors[factorId].variables.reals.isEmpty() && problem.factors[factorId] !is ObjectiveBoundFactor

    internal fun requiresOriginalCheck(factorId: Int): Boolean = roles[factorId].propagation?.builtIn == false &&
        capabilities(factorId).propagationCheck != AssignmentCheckCapability.EXACT

    internal fun forOriginalPointCheck(): PreparedFactorProjections? {
        if (roles.none { it.capabilities.propagation == PropagationCapability.UNSUPPORTED }) return this
        val checks = roles.copyOf()
        for (index in checks.indices) {
            if (capabilities(index).propagation != PropagationCapability.UNSUPPORTED) continue
            val original = BuiltInPropagationProjectionProvider.select(problem.factors[index])
            if (original?.assignmentCheck != AssignmentCheckCapability.EXACT) return null
            val selected = roles[index]
            checks[index] = SelectedFactorRoles(original, selected.scoring, selected.relaxation)
        }
        return PreparedFactorProjections(problem, providers, checks, encoders)
    }

    internal fun hasCompleteFiniteCheck(factorId: Int): Boolean =
        capabilities(factorId).propagationCheck == AssignmentCheckCapability.EXACT ||
            (requiresOriginalCheck(factorId) && problem.factors[factorId].variables.reals.isEmpty() &&
                problem.factors[factorId].defaultExecutionCapabilities().propagationCheck ==
                AssignmentCheckCapability.EXACT)

    internal fun propagator(factorId: Int, preparation: FactorProjectionPreparation?): Propagator =
        checkNotNull(roles[factorId].propagation) { "unsupported propagation route for factor $factorId" }
            .create(problem.factors[factorId], preparation)

    internal fun invariant(factorId: Int, domains: Array<IntDomain>?): Invariant =
        checkNotNull(roles[factorId].scoring) { "unsupported local-search route for factor $factorId" }
            .create(problem.factors[factorId], domains)

    internal fun usesBuiltInRelaxation(factorId: Int): Boolean = roles[factorId].relaxation?.builtIn == true ||
        (roles[factorId].relaxation == null &&
            problem.factors[factorId].defaultExecutionCapabilities().relaxation == RelaxationCapability.NONE)

    internal fun emitRelaxation(factorId: Int, builder: RelaxationBuilder, linear: LinearLpProjection?) {
        roles[factorId].relaxation?.emit(problem.factors[factorId], builder, linear)
    }
}

private class SelectedFactorRoles(
    val propagation: PropagationProjection?,
    val scoring: ScoringProjection?,
    val relaxation: RelaxationProjection?,
) {
    val capabilities = FactorExecutionCapabilities(
        propagation?.capability ?: PropagationCapability.UNSUPPORTED,
        propagation?.assignmentCheck ?: AssignmentCheckCapability.UNSUPPORTED,
        scoring?.assignmentCheck ?: AssignmentCheckCapability.UNSUPPORTED,
        scoring?.capability ?: ScoringCapability.UNSUPPORTED,
        relaxation?.capability ?: RelaxationCapability.NONE,
        propagation?.inertReason ?: scoring?.inertReason,
    )
}

private fun Problem.captureRoles(providers: FactorProjectionProviders, fromIndex: Int = 0): Array<SelectedFactorRoles> {
    val count = numFactors - fromIndex
    if (providers.usesBuiltInRoleProviders) {
        val selections = HashMap<FactorExecutionCapabilities, SelectedFactorRoles>()
        return Array(count) {
            val declared = factors[fromIndex + it].defaultExecutionCapabilities()
            selections.getOrPut(declared) {
                SelectedFactorRoles(
                    BuiltInPropagationProjectionProvider.select(declared),
                    BuiltInScoringProjectionProvider.select(declared),
                    BuiltInRelaxationProjectionProvider.select(declared),
                )
            }
        }
    }
    val propagation = Array(count) { providers.propagation.select(factors[fromIndex + it]) }
    val scoring = Array(count) { providers.scoring.select(factors[fromIndex + it]) }
    val relaxation = Array(count) { providers.relaxation.select(factors[fromIndex + it]) }
    return Array(count) { SelectedFactorRoles(propagation[it], scoring[it], relaxation[it]) }
}

private fun FactorProjectionProviders.captureRoles(factor: Factor): SelectedFactorRoles =
    SelectedFactorRoles(propagation.select(factor), scoring.select(factor), relaxation.select(factor))

internal fun Problem.selectedFactorProjections(): PreparedFactorProjections =
    (this as? BakedProblem)?.factorProjections ?: FactorProjectionProviders.Default.prepare(this)
