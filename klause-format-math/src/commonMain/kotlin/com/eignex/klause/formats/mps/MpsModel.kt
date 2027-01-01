package com.eignex.klause.formats.mps

import com.eignex.klause.formats.prepare
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey

internal class MpsSourceNumbers(
    val variableBounds: List<Pair<MpsSourceNumber?, MpsSourceNumber?>>,
    val constraintCoefficients: List<List<MpsSourceNumber>>,
    val constraintBounds: List<Pair<MpsSourceNumber?, MpsSourceNumber?>>,
    val objectiveCoefficients: List<MpsSourceNumber>,
    val objectiveConstant: MpsSourceNumber,
    val explicitVariableRanges: List<Boolean>,
    private val objective: MpsObjective? = null,
    private val variables: List<MpsVar> = emptyList(),
    private val constraints: List<MpsConstraint> = emptyList(),
) {
    fun attachedTo(model: MpsModel): MpsSourceNumbers = MpsSourceNumbers(
        variableBounds, constraintCoefficients, constraintBounds, objectiveCoefficients, objectiveConstant,
        explicitVariableRanges, model.objective, model.variables.toList(), model.constraints.toList(),
    )

    // A coefficient inherits the written number at its position while its binary64 bits match, even if the
    // column index changes. The source number already carries the projection, including the sign of zero.
    fun reconciled(model: MpsModel): MpsSourceNumbers {
        val sameObjective = objective === model.objective
        if (sameObjective && model.objective.coeffs.matches(objectiveCoefficients) &&
            model.variables.sameEntries(variables) && model.constraints.size == constraints.size &&
            model.constraints.indices.all { i ->
                val row = model.constraints[i]
                row === constraints[i] && row.coeffs.matches(constraintCoefficients[i])
            }
        ) return this
        val variableIds = model.variables.sourceIndicesIn(variables)
        val rowIds = model.constraints.sourceIndicesIn(constraints)
        return MpsSourceNumbers(
            variableBounds = model.variables.mapIndexed { i, variable ->
                variableBounds.getOrElse(variableIds[i]) {
                    variable.lower.toVariableLowerSource() to variable.upper.toVariableUpperSource()
                }
            },
            constraintCoefficients = model.constraints.mapIndexed { i, row ->
                row.coeffs.retained(constraintCoefficients.getOrNull(rowIds[i]))
            },
            constraintBounds = model.constraints.mapIndexed { i, row ->
                constraintBounds.getOrElse(rowIds[i]) { row.lower.toRowBoundSource() to row.upper.toRowBoundSource() }
            },
            objectiveCoefficients = model.objective.coeffs.retained(objectiveCoefficients.takeIf { sameObjective }),
            objectiveConstant = if (sameObjective) {
                objectiveConstant
            } else {
                MpsSourceNumber.ieee(model.objective.constant)
            },
            explicitVariableRanges = variableIds.map { explicitVariableRanges.getOrElse(it) { true } },
        ).attachedTo(model)
    }

    private fun DoubleArray.matches(source: List<MpsSourceNumber>): Boolean =
        size == source.size && indices.all { this[it].toRawBits() == source[it].double.toRawBits() }

    private fun DoubleArray.retained(source: List<MpsSourceNumber>?) = mapIndexed { i, coefficient ->
        source?.getOrNull(i)?.takeIf { it.double.toRawBits() == coefficient.toRawBits() }
            ?: MpsSourceNumber.ieee(coefficient)
    }
}

internal enum class MpsRangeOrigin { IMPLICIT, PARSED, LITERAL }

internal class MpsBinaryRanges(variables: List<MpsVar>, private val origins: List<MpsRangeOrigin>) {
    private val variables = variables.toList()

    operator fun get(index: Int): MpsRangeOrigin = origins[index]

    fun reconciled(variables: List<MpsVar>): MpsBinaryRanges {
        if (variables.sameEntries(this.variables)) return this
        val sources = variables.sourceIndicesIn(this.variables)
        return MpsBinaryRanges(variables, sources.map { origins.getOrElse(it) { MpsRangeOrigin.LITERAL } })
    }
}

private fun List<MpsVar>.sameEntries(source: List<MpsVar>): Boolean =
    size == source.size && indices.all { this[it] === source[it] }

// An entry retained by identity inherits its first source occurrence's provenance.
private fun <T : Any> List<T>.sourceIndicesIn(source: List<T>): IntArray {
    if (source.isEmpty()) return IntArray(size) { -1 }
    val firstIndex = HashMap<IdentityKey, Int>(source.size)
    source.forEachIndexed { index, entry -> firstIndex.getOrPut(IdentityKey(entry)) { index } }
    val indices = IntArray(size)
    forEachIndexed { index, entry -> indices[index] = firstIndex[IdentityKey(entry)] ?: -1 }
    return indices
}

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
        // A copy may declare a tolerance that its parsed numbers cannot serve.
        if (!semantics.relaxesFeasibility && (hasFunctionConstraints || sections != null)) {
            resolveCapture(captureOverrides)
        }
        val quadratics = sections?.let {
            quadraticTerms(it, semantics, cancellation)
                ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        }
        return parsedMip(semantics, cancellation).prepare(semantics, quadratics, rowNames, settings, cancellation)
    }

    internal fun sourceNumbers(): MpsSourceNumbers? {
        val current = parsedSourceNumbers?.reconciled(this)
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
        parsedSourceNumbers = source.attachedTo(this)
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
        copy.parsedSourceNumbers = sourceNumbers()?.reconciled(copy)
        sourceBinaryRanges()?.reconciled(variables)?.let(copy::withBinaryRanges)
        copy.withExtensions(extensions).withQuadratics(rawQuadratics)
        return copy
    }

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
