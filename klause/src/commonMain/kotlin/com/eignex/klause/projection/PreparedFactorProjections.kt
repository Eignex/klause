package com.eignex.klause.projection

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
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
import com.eignex.klause.theory.BuiltInEncoderProvider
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
class PreparedFactorProjections internal constructor(
    /** Canonical model whose factor indices these selections describe. */
    val problem: Problem,
    /** Selectors retained for a later source rewrite. */
    val providers: FactorProjectionProviders,
    private val propagation: ProjectionTable<PropagationProjection?> = problem.captureRole(
        providers.propagation === BuiltInPropagationProjectionProvider,
        providers.propagation::select,
    ),
    private val scoring: ProjectionTable<ScoringProjection?> = problem.captureRole(
        providers.scoring === BuiltInScoringProjectionProvider,
        providers.scoring::select,
    ),
    private val relaxation: ProjectionTable<RelaxationProjection?> = problem.captureRole(
        providers.relaxation === BuiltInRelaxationProjectionProvider,
        providers.relaxation::select,
    ),
    private val encoders: Map<EncodingTarget, ProjectionTable<Encoder>> =
        providers.encodingTargets.associateWith { target ->
            ProjectionTable.capture(problem.numFactors, providers.encoder === BuiltInEncoderProvider) {
                providers.encoder.select(problem.factors[it], target)
            }
        },
    // LP template retention, shared with the compatible views this selection was derived from.
    internal val lpPreparation: LpPreparationCache = LpPreparationCache(),
    private val uniformClauseModel: Boolean = false,
) {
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

    private val declarations = if (propagation.isUniform && scoring.isUniform && relaxation.isUniform) {
        ProjectionTable.uniform(problem.numFactors, providers.usesBuiltInRoleProviders, declaration(0))
    } else {
        ProjectionTable.capture(problem.numFactors, providers.usesBuiltInRoleProviders, ::declaration)
    }

    private fun declaration(id: Int) = describeRoles(propagation[id], scoring[id], relaxation[id])

    internal val supportsPropagation: Boolean = declarations.all { it.propagation != PropagationCapability.UNSUPPORTED }
    internal val uniformDeclarations: Boolean get() = declarations.isUniform
    internal val nativePropagation: Boolean = propagation.all { it?.builtIn == true }
    internal val allBuiltInClauses: Boolean =
        uniformClauseModel || (nativePropagation && problem.factors.all { it is Clause })
    internal val hasEncoderRequirements: Boolean = encoders.values.any { table ->
        !table.all { it.requiredBooleans.isEmpty() && it.requiredIntegers.isEmpty() }
    }
    internal val builtInScoring: Boolean = scoring.all { it?.builtIn == true }
    internal val uniformExactScoring: Boolean
        get() = builtInScoring && declarations.isUniform &&
            declarations.getOrNull(0)?.assignmentCheck == AssignmentCheckCapability.EXACT
    internal val builtInRelaxation: Boolean = providers.relaxation === BuiltInRelaxationProjectionProvider ||
        relaxation.indices.all(::usesBuiltInRelaxation)

    internal val originalChecks: SelectedProjectionChecks? = if (
        !nativePropagation && problem.factors.indices.any { id ->
            requiresOriginalCheck(id) && problem.factors[id].variables.reals.isEmpty() &&
                problem.factors[id] !is ObjectiveBoundFactor
        }
    ) SelectedProjectionChecks(this) else null

    internal val requiresRealSourceCheck: Boolean = problem.numRealVars != 0 && problem.factors.indices.any { id ->
        problem.factors[id].variables.reals.isNotEmpty() &&
            (declarations[id].propagationCheck != AssignmentCheckCapability.EXACT || !usesBuiltInRelaxation(id))
    }

    /** Retain selection only for the identical canonical source; rewrites select against their own factors. */
    fun forProblem(problem: Problem): PreparedFactorProjections =
        if (this.problem === problem) this else providers.prepare(problem)

    internal fun forEngineView(view: Problem): PreparedFactorProjections = when {
        view === problem -> this
        hasSameOrderedFactors(view) -> bindOrderedView(view, lpPreparation.inheritedForIdenticalFactors())
        else -> create(view, providers, lpPreparation = lpPreparation.inherited())
    }

    internal fun projectedOnSameFactors(view: Problem): PreparedFactorProjections {
        require(hasSameOrderedFactors(view)) { "projection must retain the prepared coordinates and factor order" }
        return bindOrderedView(view, lpPreparation.inherited())
    }

    // Array identity establishes order without a scan; separately owned arrays need reference checks
    // because a descriptor's factories must open against the corresponding factor in the view.
    private fun hasSameOrderedFactors(view: Problem): Boolean =
        view.numBoolVars == problem.numBoolVars && view.numIntVars == problem.numIntVars &&
            view.numRealVars == problem.numRealVars && view.numFactors == problem.numFactors &&
            (view.factors === problem.factors || view.factors.indices.all { view.factors[it] === problem.factors[it] })

    private fun bindOrderedView(view: Problem, preparation: LpPreparationCache): PreparedFactorProjections =
        PreparedFactorProjections(
            view, providers, propagation, scoring, relaxation, encoders, preparation, uniformClauseModel,
        )

    internal fun projected(
        view: Problem,
        factorIndices: IntArray,
        remap: VarRemap? = null,
    ): PreparedFactorProjections {
        require(factorIndices.size == view.numFactors && factorIndices.all { it in problem.factors.indices }) {
            "projection factor mapping differs from its prepared source"
        }
        return PreparedFactorProjections(view, providers,
            propagation.reselect(factorIndices.size) { propagation[factorIndices[it]] },
            scoring.reselect(factorIndices.size) { scoring[factorIndices[it]] },
            relaxation.reselect(factorIndices.size) { relaxation[factorIndices[it]] },
            encoders.mapValues { (_, selected) ->
                selected.reselect(factorIndices.size) {
                    val encoder = selected[factorIndices[it]]
                    if (remap == null) encoder else encoder.remapped(remap)
                }
            },
            if (remap == null) lpPreparation.inherited() else LpPreparationCache())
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
        return appendSelections(view)
    }

    internal fun appended(view: Problem): PreparedFactorProjections {
        require(view.numFactors == problem.numFactors + 1)
        return appendSelections(view)
    }

    private fun appendSelections(view: Problem): PreparedFactorProjections {
        if (uniformClauseModel &&
            providers.usesBuiltInRoleProviders &&
            providers.encoder === BuiltInEncoderProvider &&
            problem.numFactors > 0 &&
            (problem.numFactors until view.numFactors).all { view.factors[it] is Clause }
        ) {
            return uniformClauses(view, providers, LpPreparationCache())
        }
        return PreparedFactorProjections(
            view, providers,
            view.captureRole(
                providers.propagation === BuiltInPropagationProjectionProvider,
                providers.propagation::select, propagation,
            ),
            view.captureRole(
                providers.scoring === BuiltInScoringProjectionProvider,
                providers.scoring::select, scoring,
            ),
            view.captureRole(
                providers.relaxation === BuiltInRelaxationProjectionProvider,
                providers.relaxation::select, relaxation,
            ),
            encoders.mapValues { (target, selected) ->
                selected.reselect(view.numFactors) {
                    if (it < problem.numFactors) selected[it] else providers.encoder.select(view.factors[it], target)
                }
            },
        )
    }

    internal fun requireSource(problem: Problem) {
        require(this.problem === problem) { "projection selection belongs to a different canonical source" }
    }

    /** Inspect captured roles for a canonical factor; [encoder] reports arithmetic representation separately. */
    fun capabilities(factorId: Int): FactorExecutionCapabilities = declarations[factorId]

    internal fun usesBuiltInPropagation(factorId: Int): Boolean = propagation[factorId]?.builtIn == true

    internal fun usesBuiltInScoring(factorId: Int): Boolean = scoring[factorId]?.builtIn == true

    internal fun replacedLast(view: Problem): PreparedFactorProjections {
        require(view.numFactors == problem.numFactors && view.numFactors > 0)
        val last = view.numFactors - 1
        return PreparedFactorProjections(view, providers,
            propagation.reselect(view.numFactors) {
                if (it == last) providers.propagation.select(view.factors[it]) else propagation[it]
            },
            scoring.reselect(view.numFactors) {
                if (it == last) providers.scoring.select(view.factors[it]) else scoring[it]
            },
            relaxation.reselect(view.numFactors) {
                if (it == last) providers.relaxation.select(view.factors[it]) else relaxation[it]
            }, encoders.mapValues { (target, selected) ->
                selected.reselect(view.numFactors) {
                    if (it == last) providers.encoder.select(view.factors[it], target) else selected[it]
                }
            })
    }

    internal fun requiresOriginalScoringCheck(factorId: Int): Boolean = scoring[factorId]?.builtIn == false &&
        scoring[factorId]?.assignmentCheck == AssignmentCheckCapability.SOURCE_CERTIFICATION &&
        problem.factors[factorId].variables.reals.isEmpty() && problem.factors[factorId] !is ObjectiveBoundFactor

    internal fun requiresOriginalCheck(factorId: Int): Boolean = propagation[factorId]?.builtIn == false &&
        propagation[factorId]?.assignmentCheck != AssignmentCheckCapability.EXACT

    internal fun forOriginalPointCheck(): PreparedFactorProjections? {
        if (supportsPropagation) return this
        val checks = propagation.reselect(problem.numFactors) { index ->
            if (declarations[index].propagation != PropagationCapability.UNSUPPORTED) {
                propagation[index]
            } else {
                val original = BuiltInPropagationProjectionProvider.select(problem.factors[index])
                if (original?.assignmentCheck != AssignmentCheckCapability.EXACT) return null
                original
            }
        }
        return PreparedFactorProjections(problem, providers, checks, scoring, relaxation, encoders)
    }

    internal fun hasCompleteFiniteCheck(factorId: Int): Boolean =
        declarations[factorId].propagationCheck == AssignmentCheckCapability.EXACT ||
            (requiresOriginalCheck(factorId) && problem.factors[factorId].variables.reals.isEmpty() &&
                BuiltInPropagationProjectionProvider.select(problem.factors[factorId])?.assignmentCheck ==
                AssignmentCheckCapability.EXACT)

    internal fun propagator(factorId: Int, preparation: FactorProjectionPreparation?): Propagator =
        checkNotNull(propagation[factorId]) { "unsupported propagation route for factor $factorId" }
            .create(problem.factors[factorId], preparation)

    internal fun invariant(factorId: Int, domains: Array<IntDomain>?): Invariant =
        checkNotNull(scoring[factorId]) { "unsupported local-search route for factor $factorId" }
            .create(problem.factors[factorId], domains)

    internal fun usesBuiltInRelaxation(factorId: Int): Boolean = relaxation[factorId]?.builtIn == true ||
        (relaxation[factorId] == null &&
            BuiltInRelaxationProjectionProvider.select(problem.factors[factorId]) == null)

    internal fun emitRelaxation(factorId: Int, builder: RelaxationBuilder, linear: LinearLpProjection?) {
        relaxation[factorId]?.emit(problem.factors[factorId], builder, linear)
    }

    internal companion object {
        // Built-in providers select identical descriptors for every Clause; scanning once avoids
        // six full factor passes across large SAT/MaxSAT models.
        fun create(
            problem: Problem,
            providers: FactorProjectionProviders,
            lpPreparation: LpPreparationCache = LpPreparationCache(),
        ): PreparedFactorProjections {
            if (providers.usesBuiltInRoleProviders &&
                providers.encoder === BuiltInEncoderProvider &&
                problem.numFactors > 0 &&
                problem.factors.all { it is Clause }
            ) {
                return uniformClauses(problem, providers, lpPreparation)
            }
            return PreparedFactorProjections(problem, providers, lpPreparation = lpPreparation)
        }

        private fun uniformClauses(
            problem: Problem,
            providers: FactorProjectionProviders,
            lpPreparation: LpPreparationCache,
        ): PreparedFactorProjections {
            val sample = problem.factors[0]
            val count = problem.numFactors
            return PreparedFactorProjections(
                problem = problem,
                providers = providers,
                propagation = ProjectionTable.uniform(count, compact = true, providers.propagation.select(sample)),
                scoring = ProjectionTable.uniform(count, compact = true, providers.scoring.select(sample)),
                relaxation = ProjectionTable.uniform(count, compact = true, providers.relaxation.select(sample)),
                encoders = providers.encodingTargets.associateWith { target ->
                    ProjectionTable.uniform(count, compact = true, providers.encoder.select(sample, target))
                },
                lpPreparation = lpPreparation,
                uniformClauseModel = true,
            )
        }
    }
}

private inline fun <reified T> Problem.captureRole(
    builtIn: Boolean,
    selectFactor: (Factor) -> T?,
    prefix: ProjectionTable<T?>? = null,
): ProjectionTable<T?> = ProjectionTable.capture(numFactors, compact = builtIn) { index ->
    if (prefix != null && index < prefix.size) prefix[index] else selectFactor(factors[index])
}

internal fun Problem.selectedFactorProjections(): PreparedFactorProjections =
    (this as? BakedProblem)?.factorProjections ?: FactorProjectionProviders.Default.prepare(this)
