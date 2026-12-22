package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipPreparedMetadata
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.DeferredSource
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.runtime.identityHash

internal class MpsSourceNumbers(
    variableBounds: List<Pair<MpsSourceNumber?, MpsSourceNumber?>>,
    constraintCoefficients: List<List<MpsSourceNumber>>,
    constraintBounds: List<Pair<MpsSourceNumber?, MpsSourceNumber?>>,
    objectiveCoefficients: List<MpsSourceNumber>,
    val objectiveConstant: MpsSourceNumber,
    explicitVariableRanges: List<Boolean> = List(variableBounds.size) { true },
    private val snapshot: MpsSourceSnapshot? = null,
) {
    val variableBounds = variableBounds.toList()
    val explicitVariableRanges = explicitVariableRanges.toList()
    val constraintCoefficients = constraintCoefficients.map { it.toList() }
    val constraintBounds = constraintBounds.toList()
    val objectiveCoefficients = objectiveCoefficients.toList()

    fun attachedTo(
        objective: MpsObjective,
        variables: List<MpsVar>,
        constraints: List<MpsConstraint>,
    ): MpsSourceNumbers = MpsSourceNumbers(
        variableBounds,
        constraintCoefficients,
        constraintBounds,
        objectiveCoefficients,
        objectiveConstant,
        explicitVariableRanges,
        MpsSourceSnapshot.capture(objective, variables, constraints),
    )

    // Keep authored decimals only when the retained entry still has its captured binary64 bits.
    fun reconciled(
        objective: MpsObjective,
        variables: List<MpsVar>,
        constraints: List<MpsConstraint>,
    ): MpsSourceNumbers {
        val before = snapshot
        if (before != null && before.matches(objective, variables, constraints)) return this
        val nextObjective = objective.coeffs.indices.map { entry ->
            if (before != null && objective === before.objective && entry < objectiveCoefficients.size &&
                objective.coeffs[entry].toRawBits() == before.objectiveCoefficientBits[entry]
            ) {
                objectiveCoefficients[entry]
            } else {
                MpsSourceNumber.ieee(objective.coeffs[entry])
            }
        }
        val nextConstant = if (before != null && objective === before.objective) {
            objectiveConstant
        } else {
            MpsSourceNumber.ieee(objective.constant)
        }
        val variableSourceIndices = variables.sourceIndicesIn(before?.variables)
        val rowSourceIndices = constraints.sourceIndicesIn(before?.constraints)
        val nextVariables = variables.mapIndexed { index, variable ->
            val sourceIndex = variableSourceIndices[index]
            if (sourceIndex >= 0) {
                variableBounds[sourceIndex]
            } else {
                variable.lower.toVariableLowerSource() to variable.upper.toVariableUpperSource()
            }
        }
        val nextCoefficients = constraints.mapIndexed { index, row ->
            val sourceIndex = rowSourceIndices[index]
            row.coeffs.indices.map { entry ->
                if (before != null && sourceIndex >= 0 && entry < constraintCoefficients[sourceIndex].size &&
                    row.coeffs[entry].toRawBits() == before.constraintCoefficientBits[sourceIndex][entry]
                ) {
                    constraintCoefficients[sourceIndex][entry]
                } else {
                    MpsSourceNumber.ieee(row.coeffs[entry])
                }
            }
        }
        val nextBounds = constraints.mapIndexed { index, row ->
            val sourceIndex = rowSourceIndices[index]
            if (sourceIndex >= 0) {
                constraintBounds[sourceIndex]
            } else {
                row.lower.toRowBoundSource() to row.upper.toRowBoundSource()
            }
        }
        val nextRanges = variables.indices.map { index ->
            val sourceIndex = variableSourceIndices[index]
            if (sourceIndex >= 0) explicitVariableRanges[sourceIndex] else true
        }
        return MpsSourceNumbers(nextVariables, nextCoefficients, nextBounds, nextObjective, nextConstant, nextRanges)
            .attachedTo(objective, variables, constraints)
    }
}

internal enum class MpsRangeOrigin { IMPLICIT, PARSED, LITERAL }

internal class MpsBinaryRanges(variables: List<MpsVar>, private val origins: List<MpsRangeOrigin>) {
    private val variables = variables.toList()

    operator fun get(index: Int): MpsRangeOrigin = origins[index]

    fun reconciled(variables: List<MpsVar>): MpsBinaryRanges {
        if (variables.size == this.variables.size && variables.indices.all { variables[it] === this.variables[it] }) {
            return this
        }
        val sources = variables.sourceIndicesIn(this.variables)
        return MpsBinaryRanges(variables, sources.map { origins.getOrElse(it) { MpsRangeOrigin.LITERAL } })
    }
}

internal class MpsSourceSnapshot(
    val objective: MpsObjective,
    val objectiveIndices: IntArray,
    val objectiveCoefficientBits: LongArray,
    val variables: List<MpsVar>,
    val constraints: List<MpsConstraint>,
    val constraintIndices: List<IntArray>,
    val constraintCoefficientBits: List<LongArray>,
) {
    fun matches(objective: MpsObjective, variables: List<MpsVar>, constraints: List<MpsConstraint>): Boolean {
        if (objective !== this.objective || !objective.indices.contentEquals(objectiveIndices) ||
            !objective.coeffs.rawBitsEqual(objectiveCoefficientBits)
        ) {
            return false
        }
        if (variables.size != this.variables.size || constraints.size != this.constraints.size) return false
        variables.forEachIndexed { index, variable ->
            if (variable !== this.variables[index]) return false
        }
        constraints.forEachIndexed { index, row ->
            if (row !== this.constraints[index] || !row.indices.contentEquals(constraintIndices[index]) ||
                !row.coeffs.rawBitsEqual(constraintCoefficientBits[index])
            ) return false
        }
        return true
    }

    companion object {
        fun capture(
            objective: MpsObjective,
            variables: List<MpsVar>,
            constraints: List<MpsConstraint>,
        ): MpsSourceSnapshot = MpsSourceSnapshot(
            objective,
            objective.indices.copyOf(),
            LongArray(objective.coeffs.size) { objective.coeffs[it].toRawBits() },
            variables.toList(),
            constraints.toList(),
            constraints.map { it.indices.copyOf() },
            constraints.map { row -> LongArray(row.coeffs.size) { row.coeffs[it].toRawBits() } },
        )
    }
}

// An entry retained by identity inherits its first source occurrence's provenance.
private fun <T : Any> List<T>.sourceIndicesIn(source: List<T>?): IntArray {
    if (source.isNullOrEmpty()) return IntArray(size) { -1 }
    val firstIndex = HashMap<MpsEntryIdentity, Int>(source.size)
    source.forEachIndexed { index, entry -> firstIndex.getOrPut(MpsEntryIdentity(entry)) { index } }
    val indices = IntArray(size)
    forEachIndexed { index, entry -> indices[index] = firstIndex[MpsEntryIdentity(entry)] ?: -1 }
    return indices
}

private class MpsEntryIdentity(private val entry: Any) {
    override fun equals(other: Any?): Boolean = other is MpsEntryIdentity && entry === other.entry
    override fun hashCode(): Int = identityHash(entry)
}

private fun DoubleArray.rawBitsEqual(bits: LongArray): Boolean =
    size == bits.size && indices.all { this[it].toRawBits() == bits[it] }

internal fun Double?.toVariableLowerSource(): MpsSourceNumber? = when (this) {
    null, Double.NEGATIVE_INFINITY -> null
    else -> MpsSourceNumber.ieee(this, literalBound = true)
}

internal fun Double?.toVariableUpperSource(): MpsSourceNumber? = when (this) {
    null, Double.POSITIVE_INFINITY -> null
    else -> MpsSourceNumber.ieee(this, literalBound = true)
}

internal fun Double?.toRowBoundSource(): MpsSourceNumber? = when {
    this == null || isInfinite() -> null
    else -> MpsSourceNumber.ieee(this)
}

/** A decision variable from an MPS source model. */
data class MpsVar(
    /** Source identifier. */
    val name: String,
    /** Whether the variable has integral values. */
    val integer: Boolean,
    /** Optional lower bound. */
    val lower: Double?,
    /** Optional upper bound. */
    val upper: Double?,
)

/** An MPS row indicator. */
data class MpsIndicator(
    /** Index of the controlling variable. */
    val column: Int,
    /** Whether the row is enabled when the variable equals one. */
    val whenOne: Boolean,
)

/** A two-sided sparse linear MPS row. */
data class MpsConstraint(
    /** Source row identifier. */
    val name: String,
    /** Variable index for each coefficient. */
    val indices: IntArray,
    /** Coefficients aligned with [indices]. */
    val coeffs: DoubleArray,
    /** Optional lower bound. */
    val lower: Double?,
    /** Optional upper bound. */
    val upper: Double?,
    /** Optional condition enabling this row. */
    val indicator: MpsIndicator? = null,
)

/** A sparse linear MPS objective. */
data class MpsObjective(
    /** Source row identifier. */
    val name: String,
    /** Variable index for each coefficient. */
    val indices: IntArray,
    /** Coefficients aligned with [indices]. */
    val coeffs: DoubleArray,
    /** Constant term. */
    val constant: Double,
)

/** A parsed MPS instance before lowering to a klause problem. */
@Suppress("UndocumentedPublicFunction")
class MpsModel internal constructor(
    /** Instance name. */
    val name: String,
    /** Objective direction. */
    val sense: ObjectiveSense,
    /** Parsed objective row. */
    val objective: MpsObjective,
    /** Decision variables in column order. */
    val variables: List<MpsVar>,
    /** Linear rows. */
    val constraints: List<MpsConstraint>,
    /** Declared source policy, resolved with caller overrides before lowering. */
    val declaredSemantics: SourceSemantics,
    private val parseOverrides: SemanticOverrides?,
) : DeferredSource {
    /** Create an MPS model with [declaredSemantics] and no caller overrides. */
    constructor(
        name: String,
        sense: ObjectiveSense,
        objective: MpsObjective,
        variables: List<MpsVar>,
        constraints: List<MpsConstraint>,
        declaredSemantics: SourceSemantics = mpsSemantics,
    ) : this(name, sense, objective, variables, constraints, declaredSemantics, null)

    init {
        require(declaredSemantics.format == SourceFormat.MPS) { "MPS requires MPS source semantics" }
        require(declaredSemantics.numericAuthority == NumericAuthority.DECIMAL_LITERALS ||
            declaredSemantics.numericAuthority == NumericAuthority.BINARY64_LITERALS
        ) { "MPS requires decimal or binary64 literal authority" }
        require(declaredSemantics.feasibilityTolerance != null) { "MPS requires an explicit feasibility tolerance" }
        require(declaredSemantics.undeclaredIntegers != null && declaredSemantics.undeclaredReals != null) {
            "MPS requires explicit undeclared range defaults"
        }
        require(declaredSemantics.floats == null && declaredSemantics.pinAbsentOptionalValues == null) {
            "MPS does not support float or optional-value policies"
        }
    }

    /** Effective interpretation captured for the full input. */
    override val semantics: EffectiveSourceSemantics =
        declaredSemantics.resolve(parseOverrides ?: SemanticOverrides())

    private var parsedSourceNumbers: MpsSourceNumbers? = null
    private var binaryRanges: MpsBinaryRanges? = null
    internal var extensions: MpsExtensions? = null
        private set

    internal var rawQuadratics: MpsRawQuadratics? = null
        private set

    /** Whether the source contains quadratic objective or row sections. */
    val isQuadratic: Boolean get() = rawQuadratics != null

    /** Whether the file carries a norm or general function that requires an analytic source. */
    val hasFunctionConstraints: Boolean
        get() = extensions?.functions?.isNotEmpty() == true || extensions?.expressions != null

    /** Embedded objective direction, or null for a satisfaction model with no objective row or expression. */
    override val embeddedObjectiveSense: ObjectiveSense?
        get() = if (objective.name.isEmpty() && objective.indices.isEmpty() &&
            extensions?.expressions?.objective == null
        ) null else sense

    /** Linear and nonlinear source row names in capture order. */
    val rowNames: List<String>
        get() = constraints.map { it.name } + extensions?.expressions?.rows.orEmpty().map { requireNotNull(it.name) }

    internal val captureOverrides: SemanticOverrides get() = parseOverrides ?: SemanticOverrides()

    internal fun resolveCapture(overrides: SemanticOverrides): EffectiveSourceSemantics =
        declaredSemantics.resolve(overrides).also { policy ->
            require(parseOverrides == null || policy.relaxesFeasibility == (parsedSourceNumbers == null)) {
                "MPS capture changes feasibility tolerance mode; reparse with the requested SemanticOverrides"
            }
        }

    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val sections = when (val resolved = rawQuadratics?.resolve(cancellation)) {
            null, MpsQuadraticResolution.Empty -> null
            MpsQuadraticResolution.Cancelled -> return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            is MpsQuadraticResolution.Resolved -> resolved.sections
        }
        return when {
            hasFunctionConstraints -> prepareFunctions(sections, settings, cancellation)
            sections != null -> prepareQuadratics(sections, settings, cancellation)
            else -> {
                val captured = captureLinearSource(semantics, cancellation)
                    ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
                DeferredSourceOutcome.Ready(
                    attachment = SourceAttachment(captured.source, settings),
                    metadata = MipPreparedMetadata(rowNames, droppedCoefficients = captured.droppedCoefficients),
                )
            }
        }
    }

    private fun prepareFunctions(
        sections: MpsQuadraticSections?,
        settings: ProblemSettings,
        cancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (semantics.relaxesFeasibility) {
            val captured = captureQuadraticSource(
                sections, semantics, cancellation,
                extensions?.functions.orEmpty(), extensions?.expressions,
            ) ?: return DeferredSourceOutcome.Declined(
                if (cancellation()) TerminationReason.Cancelled else TerminationReason.Unsupported,
            )
            return DeferredSourceOutcome.Ready(
                attachment = SourceAttachment(captured.source, settings),
                metadata = MipPreparedMetadata(rowNames, droppedCoefficients = captured.droppedCoefficients),
            )
        }
        val prepared = prepareFunctionSource(sections, settings, captureOverrides, cancellation)
            ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(prepared.source.problem, settings),
            metadata = MipPreparedMetadata(
                rowNames = rowNames,
                functionColumnNames = prepared.source.columnNames,
                droppedCoefficients = prepared.droppedCoefficients,
                analytic = true,
            ),
        )
    }

    private fun prepareQuadratics(
        sections: MpsQuadraticSections,
        settings: ProblemSettings,
        cancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (semantics.relaxesFeasibility) {
            val captured = captureQuadraticSource(sections, semantics, cancellation)
                ?: return DeferredSourceOutcome.Declined(
                    if (cancellation()) TerminationReason.Cancelled else TerminationReason.Unsupported,
                )
            return DeferredSourceOutcome.Ready(
                attachment = SourceAttachment(captured.source, settings),
                metadata = MipPreparedMetadata(rowNames, droppedCoefficients = captured.droppedCoefficients),
            )
        }
        val prepared = prepareExactQuadratics(sections, settings, captureOverrides, cancellation)
            ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(prepared.model),
            quadraticObjective = prepared.objective?.toQuadraticObjectiveSpec(),
            sense = embeddedObjectiveSense,
            metadata = MipPreparedMetadata(
                rowNames = rowNames,
                exactColumns = prepared.columns,
                droppedCoefficients = prepared.droppedCoefficients,
            ),
        )
    }

    internal fun sourceNumbers(): MpsSourceNumbers? {
        val current = parsedSourceNumbers?.reconciled(objective, variables, constraints)
        parsedSourceNumbers = current
        return current
    }

    internal fun sourceBinaryRanges(): MpsBinaryRanges? {
        val current = binaryRanges?.reconciled(variables)
        binaryRanges = current
        return current
    }

    internal fun withExtensions(extensions: MpsExtensions?): MpsModel = apply { this.extensions = extensions }
    internal fun withQuadratics(sections: MpsRawQuadratics?): MpsModel = apply { rawQuadratics = sections }

    internal fun withBinaryRanges(ranges: MpsBinaryRanges): MpsModel = apply { binaryRanges = ranges }

    internal fun withSourceNumbers(source: MpsSourceNumbers): MpsModel = apply {
        check(parsedSourceNumbers == null) { "MPS source authority is already attached" }
        require(source.variableBounds.size == variables.size)
        require(source.explicitVariableRanges.size == variables.size)
        require(source.constraintCoefficients.size == constraints.size)
        require(source.constraintBounds.size == constraints.size)
        require(source.objectiveCoefficients.size == objective.coeffs.size)
        parsedSourceNumbers = source.attachedTo(objective, variables, constraints)
    }

    fun copy(
        name: String = this.name,
        sense: ObjectiveSense = this.sense,
        objective: MpsObjective = this.objective,
        variables: List<MpsVar> = this.variables,
        constraints: List<MpsConstraint> = this.constraints,
        declaredSemantics: SourceSemantics = this.declaredSemantics,
    ): MpsModel {
        require(
            parseOverrides == null ||
                declaredSemantics.numericAuthority == this.declaredSemantics.numericAuthority,
        ) {
            "MPS copy cannot change parsed numeric authority; reparse with the requested SemanticOverrides"
        }
        val copy = MpsModel(name, sense, objective, variables, constraints, declaredSemantics, parseOverrides)
        sourceNumbers()?.reconciled(objective, variables, constraints)?.let(copy::withSourceNumbers)
        sourceBinaryRanges()?.reconciled(variables)?.let(copy::withBinaryRanges)
        copy.withExtensions(extensions).withQuadratics(rawQuadratics)
        return copy
    }

    operator fun component1(): String = name
    operator fun component2(): ObjectiveSense = sense
    operator fun component3(): MpsObjective = objective
    operator fun component4(): List<MpsVar> = variables
    operator fun component5(): List<MpsConstraint> = constraints

    override fun equals(other: Any?): Boolean = other is MpsModel &&
        name == other.name && sense == other.sense && objective == other.objective &&
        variables == other.variables && constraints == other.constraints &&
        declaredSemantics == other.declaredSemantics &&
        captureOverrides == other.captureOverrides && extensions == other.extensions &&
        rawQuadratics == other.rawQuadratics

    override fun hashCode(): Int {
        var result = name.hashCode()
        result = 31 * result + sense.hashCode()
        result = 31 * result + objective.hashCode()
        result = 31 * result + variables.hashCode()
        result = 31 * result + constraints.hashCode()
        result = 31 * result + declaredSemantics.hashCode()
        result = 31 * result + captureOverrides.hashCode()
        extensions?.let { result = 31 * result + it.hashCode() }
        rawQuadratics?.let { result = 31 * result + it.hashCode() }
        return result
    }

    override fun toString(): String =
        "MpsModel(name=$name, sense=$sense, objective=$objective, variables=$variables, constraints=$constraints)"
}
