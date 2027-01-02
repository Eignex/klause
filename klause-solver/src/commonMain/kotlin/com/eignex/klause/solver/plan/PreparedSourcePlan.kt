package com.eignex.klause.solver.plan
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.allBuiltInClauses
import com.eignex.klause.propagation.supportsPropagation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.ExecutionStrategy
import com.eignex.klause.source.SourcePlanView
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderFailure
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.capturedEncoder
import com.eignex.klause.theory.conditionedLinearSupported
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.CompactIntList

/** Execution data selected from a source, before any mutable search state is allocated. */
enum class PreparedExecutionKind {
    /** Finite and linear components use the shared ownership decomposition. */
    FINITE_LINEAR,

    /** Finite candidates require exact polynomial completion. */
    POLYNOMIAL,

    /** Original open or wide integer polynomial coordinates remain theory-owned. */
    NONLINEAR_INTEGER,

    /** A required source component has no implemented execution adapter. */
    DECLINED,

    /** Original exact real functions retain their sound incomplete source service. */
    TRANSCENDENTAL,
}

/** Semantic responsibility of a component, independent of an engine name. */
enum class ComponentResponsibility {
    /** A finite projection enforces source factors. */
    FINITE,

    /** A shared Boolean component enforces source clauses. */
    BOOLEAN,

    /** Arithmetic completion supplies authoritative coordinates and source checks. */
    COMPLETION,

    /** Source coordinates have no implemented execution owner. */
    UNPLACED,
}

/** Immutable component description; [semantics] is extensible by model-facing theory adapters. */
class ExecutionComponentDescriptor internal constructor(
    /** Stable semantic identifier, rather than an engine or worker label. */
    val semantics: String,
    /** Responsibility that candidate construction must satisfy. */
    val responsibility: ComponentResponsibility,
    factorIndices: List<Int>,
    integerCoordinates: List<Int>,
    realCoordinates: List<Int>,
    booleanCoordinates: List<Int> = emptyList(),
    internal val execution: ComponentExecutionContract = unavailableContract(
        ExecutionDeclineCause.SOURCE_COMPLETION,
        semantics,
    ),
    participatingFactorIndices: List<Int> = factorIndices,
) {
    internal val ownedBooleans: CompactIntList = CompactIntList.snapshot(booleanCoordinates)
    internal val ownedFactors: CompactIntList = CompactIntList.snapshot(factorIndices)
    internal val participatingFactors: CompactIntList = if (participatingFactorIndices === factorIndices) {
        ownedFactors
    } else {
        CompactIntList.snapshot(participatingFactorIndices)
    }
    internal val ownedIntegers: CompactIntList = CompactIntList.snapshot(integerCoordinates)
    internal val ownedReals: CompactIntList = CompactIntList.snapshot(realCoordinates)

    /** Canonical Boolean coordinates owned by this component. */
    val booleanCoordinates: List<Int> get() = ownedBooleans

    /** Canonical source factor indices enforced by this component. */
    val factorIndices: List<Int> get() = ownedFactors

    /** Factors consumed by this participant; a factor can participate in several components. */
    val participatingFactorIndices: List<Int> get() = participatingFactors

    /** Canonical integer coordinates owned by this component. */
    val integerCoordinates: List<Int> get() = ownedIntegers

    /** Canonical continuous coordinates, including private completion auxiliaries. */
    val realCoordinates: List<Int> get() = ownedReals
}

/** Why preparation cannot construct the required source completion. */
enum class PreparedPlanDecline {
    /** The containing invocation interrupted required encoder construction. */
    RESOURCE,

    /** The polynomial-to-finite assembler cannot materialize open integer declarations. */
    OPEN_POLYNOMIAL_INTEGER,

    /** A source factor assigned to arithmetic has no complete polynomial encoding. */
    POLYNOMIAL_ENCODING,

    /** An open source column or factor has no complete owner. */
    UNOWNED_SOURCE_COMPONENT,

    /** A factor reading an open integer requires a finite domain and lacks a complete arithmetic encoding. */
    OPEN_FINITE_INTEGER,
}

/**
 * Immutable model-facing execution plan shared by complete and heuristic route construction.
 *
 * [originalSource] retains the source object by identity. Source arrays and factors remain borrowed
 * read-only under the model contract. [model] may contain proved bound narrowing and integral
 * backings; [workingCoordinate] retains their typed mapping. Arithmetic-owned values never
 * become guessed finite domains.
 */
class PreparedSourcePlan private constructor(
    private val preparation: PreparedSourceStructure,
    private val operation: PreparedOperationBinding,
    internal val finiteSourceMapping: SourceMapping? = null,
) {
    internal constructor(
        originalSource: Any,
        execution: PreparedExecution,
        components: List<ExecutionComponentDescriptor>,
        sourceBoolCount: Int,
        sourceIntCount: Int,
        sourceRealCount: Int,
        objective: LinearObjective? = null,
        maximize: Boolean = false,
        integerCoordinates: List<Int> = CompactIntList.range(sourceIntCount),
        realCoordinates: List<Int> = CompactIntList.range(sourceRealCount),
        operations: Set<ExecutionOperation> = sourceOperations,
        factorProjections: PreparedFactorProjections? = execution.componentPlan?.factorProjections
            ?: execution.model?.let { FactorProjectionProviders.default().prepare(it) },
    ) : this(
        PreparedSourceStructure(
            originalSource, execution, components, sourceBoolCount, sourceIntCount, sourceRealCount,
            integerCoordinates, realCoordinates, operations, factorProjections,
        ),
        PreparedOperationBinding(objective, maximize),
    )

    internal val execution: PreparedExecution get() = preparation.execution
    internal val sourceModel: Problem? get() = preparation.sourceModel
    internal val operationKinds: Set<ExecutionOperation> get() = preparation.operations

    /** Original neutral source object, including its declaration identities and representation. */
    val originalSource: Any get() = preparation.originalSource

    /** Canonical factor model, absent for a native source retaining its own representation. */
    val model: Problem? get() = execution.model

    /** Diagnostic category of the selected execution payload. */
    val kind: PreparedExecutionKind get() = execution.kind

    /** Finite/linear projection data, including a retained projection from declined preparation. */
    val componentPlan: ComponentPlan? get() = execution.componentPlan
    internal val polynomialModel: SharedPolynomialModel? get() = execution.polynomial?.completion

    /**
     * Boolean declarations in source order, excluding private auxiliaries. Samples and assumptions
     * use these ids. Each unpinned gap doubles the count when it belongs to the projection.
     */
    val sourceBoolCount: Int get() = sourceModel?.sourceLayout?.declared ?: canonicalBoolCount

    internal val canonicalBoolCount: Int get() = preparation.sourceBoolCount

    /** Original integer declarations. */
    val sourceIntCount: Int get() = preparation.sourceIntCount

    /** Original real declarations, excluding private auxiliaries. */
    val sourceRealCount: Int get() = preparation.sourceRealCount

    /** Source objective preserved across coordinate-identical bound preparation. */
    val objective: LinearObjective? get() = operation.objective

    /** Original rational linear objective, independent of a private working objective column. */
    val sourceLinearObjective: LinearSourceObjective?
        get() = when (val source = originalSource) {
            is LinearSourceProblem -> source.objective
            is QuadraticSourceProblem -> source.linearized.objective
            else -> null
        }

    internal val workingLinearObjective: LinearObjective?
        get() = operation.workingLinearObjective ?: operation.objective

    internal val sourceWeightedClauses: WeightedClauseSource? get() = operation.weightedClauses
    internal val weightedClauses: WeightedClauseSource?
        get() = sourceWeightedClauses.takeIf { workingLinearObjective == null }

    internal fun withWeightedClauses(
        source: WeightedClauseSource,
        workingObjective: LinearObjective? = null,
        sourceObjective: LinearObjective? = null,
    ): PreparedSourcePlan {
        require(sourceModel === source.problem) { "weighted clauses belong to another source" }
        require((sourceObjective == null) == (workingObjective == null)) {
            "a guarded weighted objective must retain its equivalent source objective"
        }
        return PreparedSourcePlan(
            preparation,
            PreparedOperationBinding(
                objective = sourceObjective, workingLinearObjective = workingObjective, weightedClauses = source,
            ),
            finiteSourceMapping,
        )
    }

    internal fun withWorkingLinearObjective(objective: LinearObjective?): PreparedSourcePlan = PreparedSourcePlan(
        preparation,
        PreparedOperationBinding(
            operation.objective,
            maximize,
            quadraticObjective,
            quadraticSense,
            objective,
            sourceWeightedClauses,
            operation.callerScored,
        ),
        finiteSourceMapping,
    )

    internal fun withCallerScore(): PreparedSourcePlan {
        require(!hasLinearSourceCoordinates && sourceWeightedClauses == null && operation.objective == null &&
            quadraticObjective == null) { "the source retains its own objective" }
        return PreparedSourcePlan(preparation, PreparedOperationBinding(callerScored = true), finiteSourceMapping)
    }

    internal fun retainingCallerScore(binding: PreparedSourcePlan): PreparedSourcePlan =
        if (binding.operation.callerScored) withCallerScore() else this

    internal fun withFiniteSourceMapping(mapping: SourceMapping?): PreparedSourcePlan =
        if (mapping == null) this else PreparedSourcePlan(preparation, operation, mapping)

    /** Direction of [objective]. */
    val maximize: Boolean get() = operation.maximize

    internal val planView: SourcePlanView by lazy {
        SourcePlanView(
            planIdentity = this,
            originalSource = originalSource,
            model = model,
            objective = objective,
            sourceLinearObjective = sourceLinearObjective,
            quadraticObjective = quadraticObjective,
            quadraticSense = quadraticSense,
            maximize = maximize,
            sourceBoolCount = sourceBoolCount,
            sourceIntCount = sourceIntCount,
            sourceRealCount = sourceRealCount,
        )
    }

    /** Explicit preparation cause carried by the selected execution payload. */
    val decline: PreparedPlanDecline? get() = execution.decline

    /** Exact quadratic source objective captured for this operation, or null. */
    val quadraticObjective: QuadraticObjectiveSpec? get() = operation.quadraticObjective

    /** Direction of [quadraticObjective]. */
    val quadraticSense: ObjectiveSense get() = operation.quadraticSense

    /** Immutable mechanism descriptors captured against [model], absent for a non-factor source. */
    val factorProjections: PreparedFactorProjections? get() = preparation.factorProjections
    internal val finiteFactorProjections: PreparedFactorProjections? get() = preparation.finiteFactorProjections

    /** Selected primary owner of a canonical [model] factor; operation admission determines whether it can run. */
    fun factorOwner(factorIndex: Int): ExecutionComponentDescriptor = preparation.factorOwner(factorIndex)

    /** Operation and strategy admission derived from this plan's installed component contracts. */
    val capabilities: ExecutionCapabilities = ExecutionCapabilities(
        preparation.components,
        preparation.operations,
        operation.supportedBy(preparation),
    )

    internal fun withLinearSource(
        source: LinearSourceProblem,
        integerCoordinates: List<Int>,
        realCoordinates: List<Int>,
        workingObjective: LinearObjective?,
        identity: SourceSemanticsOwner = source,
    ): PreparedSourcePlan = PreparedSourcePlan(
        PreparedSourceStructure(
            identity, preparation.execution, preparation.components, 0, integerCoordinates.size, realCoordinates.size,
            integerCoordinates, realCoordinates,
            preparation.operations, preparation.factorProjections, preparation.sourceModel,
        ),
        PreparedOperationBinding(
            maximize = source.objective?.sense == ObjectiveSense.MAXIMIZE,
            workingLinearObjective = workingObjective,
        ),
    )

    internal fun bindLinearSource(plan: PreparedSourcePlan): PreparedSourcePlan {
        val identity = originalSource as? SourceSemanticsOwner ?: return plan
        val source = when (identity) {
            is LinearSourceProblem -> identity
            is QuadraticSourceProblem -> identity.linearized
            else -> return plan
        }
        return plan.withLinearSource(
            source,
            preparation.integerCoordinates,
            preparation.realCoordinates,
            workingLinearObjective,
            identity,
        )
    }

    // The same preparation for a search that satisfies the source whatever its objective is.
    internal fun withoutObjective(): PreparedSourcePlan {
        require(!hasLinearSourceCoordinates && sourceWeightedClauses == null) {
            "the source retains its embedded original objective"
        }
        return PreparedSourcePlan(preparation, PreparedOperationBinding(), finiteSourceMapping)
    }

    private val hasLinearSourceCoordinates: Boolean
        get() = originalSource is LinearSourceProblem || originalSource is QuadraticSourceProblem

    /** Bind an immutable linear objective without reselecting source ownership. */
    fun withObjective(objective: LinearObjective, maximize: Boolean = false): PreparedSourcePlan {
        require(!hasLinearSourceCoordinates && sourceWeightedClauses == null) {
            "the source retains its embedded original objective"
        }
        return PreparedSourcePlan(preparation, PreparedOperationBinding(objective, maximize), finiteSourceMapping)
    }

    /** Bind an exact quadratic objective while preserving source coordinate mappings and completion. */
    fun withObjective(
        objective: QuadraticObjectiveSpec,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): PreparedSourcePlan = withObjective(objective, sense, null)

    internal fun withObjective(
        objective: QuadraticObjectiveSpec,
        sense: ObjectiveSense,
        workingLinearObjective: LinearObjective?,
    ): PreparedSourcePlan {
        require(!hasLinearSourceCoordinates && sourceWeightedClauses == null) {
            "the source retains its embedded original objective"
        }
        return PreparedSourcePlan(
            preparation,
            PreparedOperationBinding(
                quadraticObjective = objective,
                quadraticSense = sense,
                workingLinearObjective = workingLinearObjective,
            ),
        )
    }

    /** Independent component list whose values own their coordinate and factor lists. */
    val components: List<ExecutionComponentDescriptor> get() = preparation.components.toList()

    /**
     * Prepare the same ownership for exact linear coordinate windows and strict objective cutoffs.
     * Returns null when a required source factor has no such completion. The returned plan admits
     * registered source rows; each query's conditions and mutable session belong to its worker.
     */
    fun prepareConditionedLinearQuery(): PreparedSourcePlan? = prepareConditionedLinearQuery(ExecutionControl.Never)

    /** Prepare the conditioned linear adapter under the current containing construction controls. */
    fun prepareConditionedLinearQuery(cancellation: ExecutionControl): PreparedSourcePlan? {
        val selected = execution.finiteLinear ?: return null
        val ownership = selected.ownership.forLinearConditions(selected.model, cancellation = cancellation)
            ?: return null
        val original = sourceModel ?: return null
        return selected.model.preparedWithComponents(ownership, original, workingLinearObjective, maximize)
            .retainingLinearSource(this)
    }

    /** Whether this plan retains [source] as its original source object. */
    fun belongsTo(source: Any): Boolean = originalSource === source

    /** Original Boolean coordinate's canonical location, or -1 for an implicit free declaration. */
    fun booleanCoordinate(sourceId: Int): Int {
        require(sourceId in 0 until sourceBoolCount)
        return sourceModel?.sourceLayout?.column(sourceId)?.coerceAtLeast(-1) ?: sourceId
    }

    /**
     * Original integer coordinate's canonical location.
     * A Boolean backing requires [workingCoordinate] instead.
     */
    fun integerCoordinate(sourceId: Int): Int {
        require(sourceId in 0 until sourceIntCount)
        val reference = preparation.integerCoordinates[sourceId]
        if (!hasLinearSourceCoordinates) return reference
        require(Term.isInt(reference)) { "source integer has a Boolean backing; use workingCoordinate" }
        return Term.intVar(reference)
    }

    /**
     * Original real coordinate's canonical real location; lowering auxiliaries are excluded.
     * An integral backing requires [workingCoordinate] instead.
     */
    fun realCoordinate(sourceId: Int): Int {
        require(sourceId in 0 until sourceRealCount)
        val reference = preparation.realCoordinates[sourceId]
        if (!hasLinearSourceCoordinates) return reference
        require(Term.isReal(reference)) { "source real has an integer backing; use workingCoordinate" }
        return Term.realVar(reference)
    }

    /**
     * Typed canonical location of an original coordinate, including proved integral real backings.
     * An implicit free Boolean has no working coordinate. Check [booleanCoordinate] before looking it up.
     */
    fun workingCoordinate(source: SourceCoordinate): SourceCoordinate = when (source.kind) {
        SourceCoordinate.Kind.Boolean -> SourceCoordinate(source.kind, booleanCoordinate(source.id))

        SourceCoordinate.Kind.Integer -> {
            require(source.id in 0 until sourceIntCount)
            val reference = preparation.integerCoordinates[source.id]
            when {
                originalSource is NonlinearIntegerProblem -> SourceCoordinate(SourceCoordinate.Kind.Real, reference)
                !hasLinearSourceCoordinates -> SourceCoordinate(source.kind, reference)
                Term.isBool(reference) ->
                    SourceCoordinate(SourceCoordinate.Kind.Boolean, Lit.variable(Term.lit(reference)))
                else -> SourceCoordinate(source.kind, Term.intVar(reference))
            }
        }

        SourceCoordinate.Kind.Real -> {
            require(source.id in 0 until sourceRealCount)
            val reference = preparation.realCoordinates[source.id]
            if (!hasLinearSourceCoordinates) {
                SourceCoordinate(source.kind, reference)
            } else if (Term.isInt(reference)) {
                SourceCoordinate(SourceCoordinate.Kind.Integer, Term.intVar(reference))
            } else {
                SourceCoordinate(source.kind, Term.realVar(reference))
            }
        }
    }
}

/** Prepare source ownership and completion without running a solver or inventing finite bounds. */
fun Problem.prepareExecutionPlan(
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    preferFinite: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourcePlan = prepareExecutionPlan(this, objective, maximize, preferFinite, cancellation = cancellation)

/** Capture per-invocation factor mechanisms before selecting source ownership and admission. */
fun Problem.prepareExecutionPlan(
    providers: FactorProjectionProviders,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    preferFinite: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourcePlan = prepareExecutionPlan(
    this,
    objective,
    maximize,
    preferFinite,
    providers,
    cancellation = cancellation,
)

internal fun Problem.prepareExecutionPlan(
    original: Problem,
    objective: LinearObjective?,
    maximize: Boolean,
    preferFinite: Boolean,
    providers: FactorProjectionProviders = (this as? BakedProblem)?.projectionProviders
        ?: FactorProjectionProviders.default(),
    projections: PreparedFactorProjections = (this as? BakedProblem)?.factorProjections
        ?.takeIf { it.providers === providers } ?: providers.prepare(this),
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourcePlan {
    projections.requireSource(this)
    val needsPolynomial = requiresPolynomialCompletion(projections, preferFinite, cancellation)
    if (cancellation()) {
        return interruptedPreparationPlan(original, objective, maximize, projections)
    }
    if (needsPolynomial) {
        return preparePolynomialExecutionPlan(
            original = original,
            objective = objective,
            maximize = maximize,
            providers = providers,
            projections = projections,
            cancellation = cancellation,
        )
    }
    val ownership = componentPlan(projections, preferFinite, cancellation)
    if (cancellation() || ownership.encodingDecline == EncoderDecline.RESOURCE) {
        return interruptedPreparationPlan(original, objective, maximize, projections, ownership.encodingFailure)
    }
    return preparedWithComponents(ownership, original, objective, maximize)
}

private fun Problem.interruptedPreparationPlan(
    original: Problem,
    objective: LinearObjective?,
    maximize: Boolean,
    projections: PreparedFactorProjections,
    encodingFailure: EncoderFailure? = null,
): PreparedSourcePlan = PreparedSourcePlan(
    original, PreparedExecution.Declined(this, PreparedPlanDecline.RESOURCE),
    listOf(
        ExecutionComponentDescriptor(
            "interrupted-preparation",
            ComponentResponsibility.UNPLACED,
            CompactIntList.range(numFactors),
            CompactIntList.range(numIntVars),
            CompactIntList.range(numRealVars),
            CompactIntList.range(numBoolVars),
            unavailableContract(
                ExecutionDeclineCause.PREPARATION,
                "interrupted-preparation",
                PreparedPlanDecline.RESOURCE,
                encodingFailure,
            ),
        ),
    ),
    original.numBoolVars, original.numIntVars, original.numRealVars, objective, maximize,
    factorProjections = projections,
)

internal fun Problem.requiresPolynomialCompletion(
    projections: PreparedFactorProjections,
    preferFinite: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Boolean {
    var openInteger = false
    for (id in 0 until numIntVars) {
        if (cancellation.pollStop()) return false
        if (!intBounds.hasLower(id) || !intBounds.hasUpper(id)) {
            openInteger = true
            break
        }
    }
    if (!openInteger && numRealVars == 0 && projections.supportsPropagation) {
        cancellation.pollStop()
        return false
    }
    for (index in factors.indices) {
        if (cancellation.pollStop()) return false
        val factor = factors[index]
        val hasDiscretePropagation = factor.variables.reals.isEmpty() &&
            projections.capabilities(index).propagation != PropagationCapability.UNSUPPORTED
        if (hasDiscretePropagation && !openInteger) continue
        if (projections.capturedEncoder(index, EncodingTarget.LINEAR)?.enforcesSource != true &&
            !(openInteger && projections.conditionedLinearSupported(index)) &&
            (projections.capturedEncoder(index, EncodingTarget.POLYNOMIAL)?.enforcesSource == true ||
                (factor is RealFunction && semantics.effective.feasibilityTolerance?.isExact == false)) &&
            (!hasDiscretePropagation || factor.intVars.any { !intBounds.hasLower(it) || !intBounds.hasUpper(it) }) &&
            (!preferFinite || !finiteRealFactorSupported(index, projections))
        ) {
            return true
        }
    }
    return false
}

internal fun Problem.preparedWithComponents(
    ownership: ComponentPlan,
    original: Problem = this,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
): PreparedSourcePlan {
    ownership.requireSource(this)
    val allShared = !ownership.hasExplicitFactorOwners && ownership.factorProjections.allBuiltInClauses
    val finiteFactors = if (allShared) {
        CompactIntList.range(0)
    } else {
        CompactIntList.select(numFactors) { ownership.factorOwner(it) == FactorOwner.CP }
    }
    val sharedFactors = if (allShared) {
        CompactIntList.range(numFactors)
    } else {
        CompactIntList.select(numFactors) { ownership.factorOwner(it) == FactorOwner.SHARED }
    }
    val theoryFactors = if (!ownership.hasExplicitFactorOwners) {
        CompactIntList.range(0)
    } else {
        CompactIntList.select(numFactors) { ownership.factorOwner(it) == FactorOwner.THEORY }
    }
    val finiteIntegers = ownership.cpIntIndices
    val completion = when (ownership.theoryPipeline) {
        ProblemPipeline.EXACT_LRA -> checkedCompletionContract(ProcedureCompleteness.DECISION)

        ProblemPipeline.EXACT_LIRA -> checkedCompletionContract(ProcedureCompleteness.EXHAUSTIVE)

        ProblemPipeline.FINITE_CP -> if (finiteRealCompletionSupported(ownership.factorProjections)) {
            checkedCompletionContract(ProcedureCompleteness.DECISION)
        } else {
            unavailableContract(ExecutionDeclineCause.SOURCE_COMPLETION, "finite-real",
                factorIndex = factors.indices.firstOrNull {
                    !finiteRealFactorSupported(it, ownership.factorProjections)
                })
        }

        ProblemPipeline.UNSUPPORTED_OPEN ->
            unplacedArithmeticContract(ownership.factorProjections, ownership.encodingFailure)
    }
    val completionNeeded = ownership.hasTheoryComponent || numRealVars != 0
    val completeSource = !completionNeeded || completion.support(ExecutionStrategy.COMPLETE).runnable
    val combinedFiniteFactors: Iterable<Int> = when {
        finiteFactors.isEmpty() -> sharedFactors
        sharedFactors.isEmpty() -> finiteFactors
        else -> sequenceOf(finiteFactors, sharedFactors).flatten().asIterable()
    }
    val finite = finiteComponentContract(
        combinedFiniteFactors,
        finiteIntegers,
        ownership,
        completeSource,
        ownership.hasTheoryComponent && ownership.theoryPipeline != ProblemPipeline.UNSUPPORTED_OPEN,
        ownership.factorProjections,
    )
    val descriptors = listOf(
        ExecutionComponentDescriptor(
            "finite",
            ComponentResponsibility.FINITE,
            finiteFactors,
            finiteIntegers,
            emptyList(),
            execution = finite,
        ),
        ExecutionComponentDescriptor(
            "boolean",
            ComponentResponsibility.BOOLEAN,
            sharedFactors,
            emptyList(),
            emptyList(),
            CompactIntList.range(numBoolVars),
            checkedCompletionContract(ProcedureCompleteness.DECISION),
        ),
        ExecutionComponentDescriptor(
            "arithmetic",
            ComponentResponsibility.COMPLETION,
            theoryFactors,
            ownership.theoryIntIndices,
            CompactIntList.range(numRealVars),
            execution = completion,
            participatingFactorIndices = ownership.encodedFactorIndices,
        ),
    ).filter {
        it.responsibility == ComponentResponsibility.FINITE ||
            it.participatingFactorIndices.isNotEmpty() || it.booleanCoordinates.isNotEmpty() ||
            it.integerCoordinates.isNotEmpty() || it.realCoordinates.isNotEmpty()
    }
    return PreparedSourcePlan(
        original, PreparedExecution.FiniteLinear(this, ownership), descriptors,
        original.numBoolVars, original.numIntVars, original.numRealVars, objective, maximize,
        operations = if (ownership.hasTheoryComponent) sourceOperations else finiteOperations,
    )
}

internal fun Problem.preparePolynomialExecutionPlan(
    sourceFormula: PolynomialRealFormula? = null,
    original: Any = this,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    providers: FactorProjectionProviders = FactorProjectionProviders.default(),
    projections: PreparedFactorProjections = providers.prepare(this),
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourcePlan {
    projections.requireSource(this)
    val openInteger = (0 until numIntVars).any { !intBounds.hasLower(it) || !intBounds.hasUpper(it) }
    var encodingDecline: EncoderDecline? = null
    var encodingFailure: EncoderFailure? = null
    if (openInteger && sourceFormula == null && original is Problem) {
        val projection = integerPolynomialProjection(original, projections, cancellation,
            onFailure = { encodingFailure = it }) { encodingDecline = it }
        if (projection != null) {
            val plan = projection.prepareExecutionPlan()
            if (!cancellation()) return objective?.let { plan.withObjective(it, maximize) } ?: plan
            encodingDecline = EncoderDecline.RESOURCE
        }
    }
    val polynomial = if (openInteger) {
        null
    } else {
        SharedPolynomialModel.lower(this, sourceFormula, projections, cancellation,
            onFailure = { encodingFailure = it }) { encodingDecline = it }
    }
    val cause = when {
        cancellation() || encodingDecline == EncoderDecline.RESOURCE -> PreparedPlanDecline.RESOURCE
        openInteger -> PreparedPlanDecline.OPEN_POLYNOMIAL_INTEGER
        polynomial == null -> PreparedPlanDecline.POLYNOMIAL_ENCODING
        else -> null
    }
    val boundedIntegers = (0 until numIntVars).filter { intBounds.hasLower(it) && intBounds.hasUpper(it) }
    val bounded = boundedIntegers.toSet()
    val finiteFactors = polynomial?.finiteFactorIndices ?: if (cause == PreparedPlanDecline.RESOURCE) {
        emptyList()
    } else {
        factors.indices.filter { index ->
            factors[index].variables.reals.isEmpty() && factors[index].intVars.all { it in bounded } &&
                projections.capabilities(index).propagation != PropagationCapability.UNSUPPORTED
        }
    }
    val finiteIndices = finiteFactors.toSet()
    val ownership = if (polynomial != null || cause == PreparedPlanDecline.RESOURCE) {
        null
    } else {
        ComponentPlan(
            this,
            Array(numIntVars) { if (it in bounded) IntVariableOwner.CP else IntVariableOwner.THEORY },
            Array(numFactors) { if (it in finiteIndices) FactorOwner.CP else FactorOwner.THEORY },
            ProblemPipeline.UNSUPPORTED_OPEN,
            factorProjections = projections,
        )
    }
    val descriptors = listOf(
        ExecutionComponentDescriptor(
            "finite",
            ComponentResponsibility.FINITE,
            finiteFactors,
            boundedIntegers,
            emptyList(),
            CompactIntList.range(numBoolVars),
            finiteComponentContract(
                finiteFactors,
                boundedIntegers,
                ownership,
                polynomial != null,
                exactNeighborhood = false,
                projections = projections,
                enforcingFactors = polynomial?.encodingAttributions
                    ?.mapTo(HashSet()) { it.sourceFactorIndex }.orEmpty(),
            ),
        ),
        ExecutionComponentDescriptor(
            "polynomial-real",
            ComponentResponsibility.COMPLETION,
            if (finiteIndices.isEmpty()) CompactIntList.range(numFactors)
            else CompactIntList.select(numFactors) { it !in finiteIndices },
            emptyList(),
            CompactIntList.range(numRealVars),
            execution = if (polynomial != null) {
                checkedCompletionContract(ProcedureCompleteness.DECISION)
            } else {
                unavailableContract(ExecutionDeclineCause.PREPARATION, "polynomial-real", cause, encodingFailure)
            },
            participatingFactorIndices = polynomial?.encodingAttributions?.map { it.sourceFactorIndex }.orEmpty(),
        ),
    ) + if (openInteger) {
        listOf(
            ExecutionComponentDescriptor(
                "unplaced-polynomial-integer",
                ComponentResponsibility.UNPLACED,
                emptyList(),
                CompactIntList.select(numIntVars) { it !in bounded },
                emptyList(),
            ),
        )
    } else {
        emptyList()
    }
    val sourceBools = (original as? PolynomialRealProblem)?.sourceBoolCount
        ?: (original as? Problem)?.numBoolVars ?: numBoolVars
    val sourceReals = (original as? PolynomialRealProblem)?.sourceRealCount
        ?: (original as? Problem)?.numRealVars ?: numRealVars
    val execution = if (cause == null) {
        PreparedExecution.Polynomial(requireNotNull(polynomial))
    } else {
        PreparedExecution.Declined(
            this,
            cause,
            polynomial?.let { PreparedExecution.Polynomial(it) }
                ?: ownership?.let { PreparedExecution.FiniteLinear(this, it) },
        )
    }
    return PreparedSourcePlan(
        original, execution, descriptors, sourceBools, numIntVars, sourceReals,
        objective, maximize, factorProjections = projections,
    )
}

// Selects a polynomial plan over this view, observed by `budget` as source encoding.
internal fun Problem.observedPolynomialPlan(
    budget: PresolveBudget?,
    projections: PreparedFactorProjections,
    cancellation: ExecutionControl,
    original: Any = this,
): PreparedSourcePlan = budget.observePreparation(
    PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.SOURCE, this, cancellation,
) { token, observation ->
    preparePolynomialExecutionPlan(original = original, projections = projections, cancellation = token)
        .also { if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted() }
}

/** Preserve the original polynomial snapshot while preparing its finite and completion projections. */
fun PolynomialRealProblem.prepareExecutionPlan(): PreparedSourcePlan =
    prepareExecutionPlan(ProblemSettings(), ExecutionControl.Never)

internal fun PolynomialRealProblem.prepareExecutionPlan(
    settings: ProblemSettings,
    cancellation: ExecutionControl,
): PreparedSourcePlan = Problem(
    numBoolVars = totalBoolCount, numIntVars = 0, intDomains = emptyArray(), factors = emptyArray(),
    numRealVars = totalRealCount,
    realLower = DoubleArray(totalRealCount) { Double.NEGATIVE_INFINITY },
    realUpper = DoubleArray(totalRealCount) { Double.POSITIVE_INFINITY },
    settings = settings, semantics = semantics,
).preparePolynomialExecutionPlan(formula, original = this, cancellation = cancellation)

/** Preserve nonlinear integer source syntax and its exact declaration-to-numeric projection. */
fun NonlinearIntegerProblem.prepareExecutionPlan(): PreparedSourcePlan =
    requireNotNull(prepareExecutionPlan(ExecutionControl.Never))

internal fun NonlinearIntegerProblem.prepareExecutionPlan(
    cancellation: ExecutionControl,
): PreparedSourcePlan? {
    if (cancellation()) return null
    val isInteger = BooleanArray(numericCount)
    for (coordinate in integerCoordinates) {
        if (cancellation.pollStop()) return null
        if (coordinate in isInteger.indices) isInteger[coordinate] = true
    }
    val continuousCoordinates = CompactIntList.select(numericCount) { !isInteger[it] }
    if (cancellation()) return null
    return PreparedSourcePlan(
        this,
        PreparedExecution.NonlinearInteger(this),
        listOf(
            ExecutionComponentDescriptor(
                "polynomial-integer",
                ComponentResponsibility.COMPLETION,
                emptyList(),
                integerCoordinates,
                continuousCoordinates,
                CompactIntList.range(boolCount),
                nonlinearIntegerExecutionContract(),
            ),
        ),
        boolCount,
        integerCoordinates.size,
        realCoordinates.size,
        integerCoordinates = integerCoordinates,
        realCoordinates = realCoordinates,
    )
}

/** Prepare native finite relations beside exact, incomplete function completion. */
fun TranscendentalProblem.prepareExecutionPlan(
    providers: FactorProjectionProviders = FactorProjectionProviders.default(),
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourcePlan = factorModel?.let { prepareFactorCompletion(providers.prepare(it), cancellation) }
    ?: prepareTranscendentalExecutionPlan()

internal fun PreparedSourcePlan.retainingLinearSource(binding: PreparedSourcePlan): PreparedSourcePlan =
    binding.bindLinearSource(this)

internal fun PreparedSourcePlan.linearWorkingPlan(): PreparedSourcePlan {
    if (originalSource !is LinearSourceProblem && originalSource !is QuadraticSourceProblem) return this
    val source = requireNotNull(sourceModel)
    return PreparedSourcePlan(
        source, execution, components, source.numBoolVars, source.numIntVars, source.numRealVars,
        workingLinearObjective, maximize, operations = operationKinds,
        factorProjections = factorProjections,
    )
}

internal fun nonlinearIntegerExecutionContract(): ComponentExecutionContract = ComponentExecutionContract(
    ComponentStrategySupport(
        ProcedureCompleteness.WITNESS_SEARCH,
        setOf(ExecutionClaimAuthority.WITNESS, ExecutionClaimAuthority.REFUTATION),
    ),
    ComponentStrategySupport(ProcedureCompleteness.WITNESS_SEARCH, witnessAuthority),
    optimization = ComponentStrategySupport(
        ProcedureCompleteness.EXHAUSTIVE,
        setOf(
            ExecutionClaimAuthority.WITNESS,
            ExecutionClaimAuthority.REFUTATION,
            ExecutionClaimAuthority.OBJECTIVE_BOUND,
            ExecutionClaimAuthority.OPTIMALITY,
            ExecutionClaimAuthority.UNBOUNDEDNESS,
        ),
    ),
)
