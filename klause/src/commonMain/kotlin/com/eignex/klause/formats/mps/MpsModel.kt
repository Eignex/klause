package com.eignex.klause.formats.mps

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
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
class MpsModel(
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
    val semantics: SourceSemantics = mpsSemantics,
) {
    init {
        require(semantics.format == SourceFormat.MPS) { "MPS requires MPS source semantics" }
        require(semantics.numericAuthority == NumericAuthority.DECIMAL_LITERALS ||
            semantics.numericAuthority == NumericAuthority.BINARY64_LITERALS
        ) { "MPS requires decimal or binary64 literal authority" }
        require(semantics.feasibilityTolerance != null) { "MPS requires an explicit feasibility tolerance" }
        require(semantics.undeclaredIntegers != null && semantics.undeclaredReals != null) {
            "MPS requires explicit undeclared range defaults"
        }
        require(semantics.floats == null && semantics.pinAbsentOptionalValues == null) {
            "MPS does not support float or optional-value policies"
        }
    }

    private var parsedSourceNumbers: MpsSourceNumbers? = null
    private var binaryRanges: MpsBinaryRanges? = null
    private var parseOverrides: SemanticOverrides? = null
    internal var extensions: MpsExtensions? = null
        private set

    internal var quadratics: MpsQuadraticSections? = null
        private set

    /** Whether the source contains quadratic objective or row terms. */
    val isQuadratic: Boolean get() = quadratics != null

    /** Whether the file carries a norm or general function that requires an analytic source. */
    val hasFunctionConstraints: Boolean
        get() = extensions?.functions?.isNotEmpty() == true || extensions?.expressions != null

    /** Linear and nonlinear source row names in capture order. */
    val rowNames: List<String>
        get() = constraints.map { it.name } + extensions?.expressions?.rows.orEmpty().map { requireNotNull(it.name) }

    internal val captureOverrides: SemanticOverrides get() = parseOverrides ?: SemanticOverrides()

    internal fun resolveCapture(overrides: SemanticOverrides): EffectiveSourceSemantics =
        semantics.resolve(overrides).also { policy ->
            require(parseOverrides == null || policy.relaxesFeasibility == (parsedSourceNumbers == null)) {
                "MPS capture changes feasibility tolerance mode; reparse with the requested SemanticOverrides"
            }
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
    internal fun withQuadratics(sections: MpsQuadraticSections?): MpsModel = apply { quadratics = sections }

    internal fun withParseOverrides(overrides: SemanticOverrides): MpsModel = apply { parseOverrides = overrides }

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
        semantics: SourceSemantics = this.semantics,
    ): MpsModel {
        require(parseOverrides == null || semantics.numericAuthority == this.semantics.numericAuthority) {
            "MPS copy cannot change parsed numeric authority; reparse with the requested SemanticOverrides"
        }
        val copy = MpsModel(name, sense, objective, variables, constraints, semantics)
        sourceNumbers()?.reconciled(objective, variables, constraints)?.let(copy::withSourceNumbers)
        sourceBinaryRanges()?.reconciled(variables)?.let(copy::withBinaryRanges)
        parseOverrides?.let(copy::withParseOverrides)
        copy.withExtensions(extensions).withQuadratics(quadratics)
        return copy
    }

    operator fun component1(): String = name
    operator fun component2(): ObjectiveSense = sense
    operator fun component3(): MpsObjective = objective
    operator fun component4(): List<MpsVar> = variables
    operator fun component5(): List<MpsConstraint> = constraints

    override fun equals(other: Any?): Boolean = other is MpsModel &&
        name == other.name && sense == other.sense && objective == other.objective &&
        variables == other.variables && constraints == other.constraints && semantics == other.semantics &&
        captureOverrides == other.captureOverrides && extensions == other.extensions && quadratics == other.quadratics

    override fun hashCode(): Int {
        var result = name.hashCode()
        result = 31 * result + sense.hashCode()
        result = 31 * result + objective.hashCode()
        result = 31 * result + variables.hashCode()
        result = 31 * result + constraints.hashCode()
        result = 31 * result + semantics.hashCode()
        result = 31 * result + captureOverrides.hashCode()
        extensions?.let { result = 31 * result + it.hashCode() }
        quadratics?.let { result = 31 * result + it.hashCode() }
        return result
    }

    override fun toString(): String =
        "MpsModel(name=$name, sense=$sense, objective=$objective, variables=$variables, constraints=$constraints)"
}
