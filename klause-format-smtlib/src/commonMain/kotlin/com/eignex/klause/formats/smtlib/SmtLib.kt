package com.eignex.klause.formats.smtlib

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.exactly
import com.eignex.klause.solver.open.NativeSessionAssignment
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

/** Parsed SMT-LIB commands awaiting budgeted lowering into a solver source. */
class SmtLibDocument internal constructor(
    private val commands: List<SExpr>,
    override val semantics: EffectiveSourceSemantics,
    override val embeddedObjectiveSense: ObjectiveSense?,
    private val incrementalCheck: SmtIncrementalCheck? = null,
) : DeferredSource {
    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome = prepareSmtDocument(
        commands, settings, cancellation, boundCancellation, semantics, incrementalCheck,
    )
}

/** An SMT-LIB source lowered into klause's representation and model reconstruction recipes. */
data class SmtLibProblem(
    /** Original engine-neutral source and its captured interpretation and settings. */
    val source: SourceAttachment,
    /** Original affine objective in [sense]; other objectives remain in [quadraticObjective] or [source]. */
    val objective: LinearObjectiveSpec?,
    /** Declared `Int` variable name to its retained source integer coordinate. */
    val intVarNames: Map<String, Int> = emptyMap(),
    /** Declared `Bool` variable name to its retained source Boolean coordinate. */
    val boolVarNames: Map<String, Int> = emptyMap(),
    /** Declared `Real` variable name to its retained source real coordinate. */
    val realVarNames: Map<String, Int> = emptyMap(),
    /** The objective's optimisation sense (minimise for satisfaction instances, which have none). */
    val sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    /** Original exact quadratic objective, without conversion to a finite cost. */
    val quadraticObjective: QuadraticObjectiveSpec? = null,
    /** Original declarations and their reconstruction recipes, excluding encoding auxiliaries. */
    val sourceBindings: List<SmtSourceBinding> = scalarSmtBindings(intVarNames, boolVarNames, realVarNames),
    /** Retained lexical source snapshot, independent of every lowered representation. */
    val originalSource: SmtSourceSnapshot? = null,
    internal val privateBindings: Map<String, SmtReconstruction> = emptyMap(),
    /** Checks of a candidate against the original source. */
    val sourceChecks: List<SmtSourceCheck> = emptyList(),
    internal val encodingIntVarNames: Map<String, Int> = intVarNames,
    internal val encodingBoolVarNames: Map<String, Int> = boolVarNames,
    internal val encodingRealVarNames: Map<String, Int> = realVarNames,
) : SourceSemanticsOwner {
    init {
        require(objective == null || quadraticObjective == null) { "SMT source has two objective bindings" }
    }

    override val semantics: EffectiveSourceSemantics get() = source.semantics

    /** Reconstruct original values from a checked assignment in retained source coordinates. */
    fun reconstructModel(
        boolean: (Int) -> Boolean,
        integer: (Int) -> String,
        real: (Int) -> String,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SmtSourceModel = reconstructSmtModel(this, boolean, integer, real, cancellation)

    /** Reconstruct a checked native assignment using its certified exact real representation. */
    fun reconstructModel(
        assignment: OpenTheoryAssignment,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SmtSourceModel = when (assignment) {
        is NativeSessionAssignment -> (assignment.payload as SmtSessionWitness).model
        is OpenTheoryAssignment.Sampled -> reconstructModel(assignment.sample, cancellation)
        else -> reconstructSmtModel(this, assignment::boolValue, assignment::intValue,
            { assignment.smtRealValue(it, cancellation) }, cancellation,
            { assignment.smtExactRealValue(it, cancellation) })
    }

    /** Reconstruct a checked sample, retaining arbitrary integers and exact real authority. */
    fun reconstructModel(sample: Sample, cancellation: ExecutionControl = ExecutionControl.Never): SmtSourceModel {
        val point = modelPoint(sample)
        return reconstructSmtModel(this, point::boolValue, { point.exactIntValue(it).toString() },
            { point.smtRealValue(it, cancellation) }, cancellation,
            { point.smtExactRealValue(it, cancellation) })
    }

    // A tolerance accepts the binary64 point itself, so that point is the model. Exact semantics never lack one.
    internal fun modelPoint(sample: Sample): Sample =
        if (semantics.relaxesFeasibility && sample.exactReals == null) sample.exactly() ?: sample else sample

    @InternalKlauseApi
    val model: Problem get() = source.problem

    internal constructor(
        model: Problem,
        objective: LinearObjectiveSpec?,
        intVarNames: Map<String, Int> = emptyMap(),
        boolVarNames: Map<String, Int> = emptyMap(),
        realVarNames: Map<String, Int> = emptyMap(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ) : this(SourceAttachment(model), objective, intVarNames, boolVarNames, realVarNames, sense)
}

/** Deadline-free SMT-LIB command parsing into an immutable [SmtLibDocument]. */
object SmtLib {
    /** Parse [text] into an immutable [SmtLibDocument] for the shared preparation pipeline. */
    fun parse(
        text: String,
        unboundedIntLo: Long = DEFAULT_UNBOUNDED_INT_LO,
        unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): SmtLibDocument = parse({ StringCharSource(text) }, unboundedIntLo, unboundedIntHi, semanticOverrides)

    /** Parse [source], closing it once when finished or on error. */
    fun parse(
        source: CharSource,
        unboundedIntLo: Long = DEFAULT_UNBOUNDED_INT_LO,
        unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): SmtLibDocument {
        var transferred = false
        return try {
            val semantics = resolveSmtLibSemantics(unboundedIntLo, unboundedIntHi, semanticOverrides)
            transferred = true
            val commands = readSmtCommands(source)
            SmtLibDocument(commands, semantics, embeddedSmtObjectiveSense(commands))
        } finally {
            if (!transferred) source.close()
        }
    }

    /** Open and parse one source once, closing it when finished or on error. */
    fun parse(
        openSource: () -> CharSource,
        unboundedIntLo: Long = DEFAULT_UNBOUNDED_INT_LO,
        unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): SmtLibDocument {
        val semantics = resolveSmtLibSemantics(unboundedIntLo, unboundedIntHi, semanticOverrides)
        val commands = readSmtCommands(openSource())
        return SmtLibDocument(commands, semantics, embeddedSmtObjectiveSense(commands))
    }

    internal fun parseCommands(
        commands: List<SExpr>,
        semanticOverrides: SemanticOverrides,
        incrementalCheck: SmtIncrementalCheck? = null,
    ): SmtLibDocument = SmtLibDocument(
        commands.toList(),
        resolveSmtLibSemantics(DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI, semanticOverrides),
        incrementalCheck?.objectiveSense ?: embeddedSmtObjectiveSense(commands),
        incrementalCheck,
    )
}
