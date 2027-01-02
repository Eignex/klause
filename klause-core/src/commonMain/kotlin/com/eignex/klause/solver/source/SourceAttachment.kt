package com.eignex.klause.solver.source

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.plan.SourceDefinitionReferences
import com.eignex.klause.util.ExecutionControl

/** Borrowed canonical source structure with owned invocation metadata. */
class SourceAttachment private constructor(
    private val factorSource: Problem?,
    @InternalKlauseApi
    val formula: AttachedSourceFormula?,
    definitionHints: List<DefinitionHint>,
    searchHints: SearchHints?,
    /** Immutable source storage and preparation policy captured by the caller. */
    val settings: ProblemSettings,
    @InternalKlauseApi
    val definitionReferences: SourceDefinitionReferences? = null,
    @InternalKlauseApi
    val witnessValidators: List<SourceWitnessValidator> = emptyList(),
    @InternalKlauseApi
    val weightedClauses: WeightedClauseSource? = null,
    @InternalKlauseApi
    val deferredSource: DeferredSource? = null,
    @InternalKlauseApi
    val solveArms: List<SourceSolveArm> = emptyList(),
) : SourceSemanticsOwner {
    /** Attach the canonical factor model and its neutral construction hints. */
    constructor(
        problem: Problem,
        definitionHints: List<DefinitionHint> = emptyList(),
        searchHints: SearchHints? = null,
    ) : this(problem, null, definitionHints, searchHints, problem.settings)

    /** Attach factor-backed integer orientations and Boolean folds for lazy heuristic construction. */
    constructor(
        problem: Problem,
        definedVars: IntArray,
        boolFolds: List<BoolFoldDefinition>,
        definitionHints: List<DefinitionHint> = emptyList(),
        searchHints: SearchHints? = null,
    ) : this(
        problem, null, definitionHints, searchHints, problem.settings,
        SourceDefinitionReferences(definedVars, boolFolds),
    )

    /** Attach a Boolean model whose objective is the cost of violated source clauses. */
    constructor(source: WeightedClauseSource) : this(
        source.problem, null, emptyList(), null, source.problem.settings, weightedClauses = source,
    )

    /** Attach original rational linear rows and their captured source-unit interpretation. */
    constructor(problem: LinearSourceProblem, settings: ProblemSettings) :
        this(null, AttachedSourceFormula.Linear(problem), emptyList(), null, settings)

    /** Attach a quadratic source for its numerical feasibility and objective policy. */
    constructor(problem: QuadraticSourceProblem, settings: ProblemSettings) :
        this(null, AttachedSourceFormula.Linear(problem.linearized, problem), emptyList(), null, settings) {
        require(problem.semantics.relaxesFeasibility) { "quadratic source attachment requires positive tolerance" }
    }

    /** Attach an exact real formula without materializing a finite source model. */
    constructor(problem: PolynomialRealProblem, settings: ProblemSettings) :
        this(null, AttachedSourceFormula.Polynomial(problem), emptyList(), null, settings)

    /** Attach an exact mixed polynomial formula, retaining unrestricted integer declarations. */
    constructor(problem: NonlinearIntegerProblem, settings: ProblemSettings) :
        this(null, AttachedSourceFormula.IntegerPolynomial(problem), emptyList(), null, settings)

    /** Attach exact real functions and their original domains and declarations. */
    constructor(problem: TranscendentalProblem, settings: ProblemSettings) :
        this(null, AttachedSourceFormula.Functions(problem), emptyList(), null, settings)

    @InternalKlauseApi
    constructor(session: SourceNativeSession, settings: ProblemSettings) :
        this(null, AttachedSourceFormula.Session(session), emptyList(), null, settings)

    /** Attach a parsed source whose lowering runs during budgeted source preparation. */
    constructor(
        source: DeferredSource,
        settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    ) : this(null, null, emptyList(), null, settings, deferredSource = source)

    @InternalKlauseApi
    val problem: Problem get() = requireNotNull(factorSource) { "source attachment contains a native formula" }

    @InternalKlauseApi
    val factorProblem: Problem? get() = factorSource
    private val definitions = definitionHints.toList()
    private val search = searchHints?.captured()

    /** Original source identity, borrowed read-only for every attached invocation. */
    val originalSource: SourceSemanticsOwner = factorSource ?: deferredSource ?: requireNotNull(formula).source

    /** Effective interpretation captured from the original source. */
    override val semantics: EffectiveSourceSemantics = originalSource.semantics

    /** Embedded source objective direction, when the formula or deferred source retains an objective. */
    val embeddedObjectiveSense: ObjectiveSense? = when {
        deferredSource != null -> deferredSource.embeddedObjectiveSense
        formula is AttachedSourceFormula.Linear -> formula.problem.objective?.sense
        formula is AttachedSourceFormula.Functions -> formula.problem.takeIf { it.hasObjective }?.objectiveSense
        formula is AttachedSourceFormula.Session -> formula.session.embeddedObjectiveSense
        else -> weightedClauses?.let { ObjectiveSense.MINIMIZE }
    }

    /** Source orientations; their payloads retain the source's borrowed-read-only lifetime. */
    val definitionHints: List<DefinitionHint> get() = definitions.toList()

    /** Independent branching-intent containers in original source coordinates. */
    val searchHints: SearchHints? get() = search?.captured()

    @InternalKlauseApi
    fun withWitnessValidator(validator: SourceWitnessValidator): SourceAttachment = SourceAttachment(
        factorSource, formula, definitions, search, settings, definitionReferences, witnessValidators + validator,
        weightedClauses, deferredSource, solveArms,
    )

    @InternalKlauseApi
    fun withSolveArms(arms: List<SourceSolveArm>): SourceAttachment = SourceAttachment(
        factorSource, formula, definitions, search, settings, definitionReferences, witnessValidators,
        weightedClauses, deferredSource, solveArms + arms,
    )

    @InternalKlauseApi
    fun withFactorProblem(
        certified: Problem,
        references: SourceDefinitionReferences? = definitionReferences,
        keepSolveArms: Boolean = true,
    ): SourceAttachment = SourceAttachment(
        certified,
        formula,
        definitions,
        search,
        settings,
        references,
        witnessValidators,
        weightedClauses?.let {
            if (it.problem === certified) it else WeightedClauseSource(
                certified, it.numOriginalBoolVars, it.softLiterals, it.softWeights, it.fixedCost,
                coalesced = it.coalesced,
            )
        },
        deferredSource,
        if (keepSolveArms) solveArms else emptyList(),
    )

    @InternalKlauseApi
    fun withFormula(updated: AttachedSourceFormula): SourceAttachment = SourceAttachment(
        factorSource, updated, definitions, search, settings, definitionReferences, witnessValidators,
        weightedClauses, deferredSource, emptyList(),
    )
}

private fun SearchHints.captured(): SearchHints = copy(
    tiers = tiers.map { group ->
        group.copy(boolVars = group.boolVars.copyOf(), intVars = group.intVars.copyOf())
    },
)

// An additional exact original-source check in retained source coordinates.
@InternalKlauseApi
fun interface SourceWitnessValidator {
    fun validate(assignment: OpenTheoryAssignment, cancellation: ExecutionControl): SourceEvidenceCheck
}
