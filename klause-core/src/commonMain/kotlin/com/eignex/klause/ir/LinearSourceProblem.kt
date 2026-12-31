package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ToleranceRowScale

/** A numerical declaration with its original rational bounds and coordinate identity. */
data class LinearSourceVariable(
    /** Original declaration name. */
    val name: String,
    /** Whether every accepted coordinate must be integral. */
    val integer: Boolean,
    /** Original finite lower side, or null for an absent side. */
    val lower: SemanticRational? = null,
    /** Original finite upper side, or null for an absent side. */
    val upper: SemanticRational? = null,
)

/** One original-unit term, indexed in declaration order. */
data class LinearSourceTerm(
    /** Declaration-order column identity. */
    val column: Int,
    /** Exact source coefficient before normalization. */
    val coefficient: SemanticRational,
)

/** An implication enabled when an integer source coordinate equals zero or one. */
data class LinearSourceIndicator(
    /** Declaration-order integer column identity. */
    val column: Int,
    /** Whether one, rather than zero, enables the row. */
    val whenOne: Boolean,
)

/** Affine terms in source order, held as explicit rationals or as unboxed binary64 arrays. */
sealed class LinearSourceTerms(
    private var cachedTermValues: List<LinearSourceTerm>?,
    @InternalKlauseApi
    val doubleColumns: IntArray?,
    @InternalKlauseApi
    val doubleCoeffs: DoubleArray?,
) {
    init {
        require(doubleColumns?.size == doubleCoeffs?.size) { "columns and coefficients must have equal length" }
    }

    @InternalKlauseApi
    val hasDoubleTerms: Boolean get() = doubleColumns != null

    @InternalKlauseApi
    val termCount: Int get() = doubleColumns?.size ?: checkNotNull(cachedTermValues).size

    // Fixed per owner; concurrent readers materialize equal lists, so the last write wins harmlessly.
    @InternalKlauseApi
    val termValues: List<LinearSourceTerm>
        get() = cachedTermValues ?: List(checkNotNull(doubleColumns).size) { index ->
            LinearSourceTerm(doubleColumns[index], SemanticRational.fromDouble(checkNotNull(doubleCoeffs)[index]))
        }.also { cachedTermValues = it }

    /** Independent term container in original source order. */
    val terms: List<LinearSourceTerm> get() = termValues.toList()

    @InternalKlauseApi
    fun namesColumnsBelow(count: Int): Boolean =
        doubleColumns?.all { it in 0 until count } ?: termValues.all { it.column in 0 until count }
}

/** Original rational row sides; separate terms retain their source tolerance magnitudes. */
class LinearSourceRow private constructor(
    termValues: List<LinearSourceTerm>?,
    doubleColumns: IntArray?,
    doubleCoeffs: DoubleArray?,
    /** Original finite lower side, or null for an absent side. */
    val lower: SemanticRational? = null,
    /** Original finite upper side, or null for an absent side. */
    val upper: SemanticRational? = null,
    /** Optional integer implication guard. */
    val indicator: LinearSourceIndicator? = null,
) : LinearSourceTerms(termValues, doubleColumns, doubleCoeffs) {
    /** Construct a linear source row from explicit rational terms. */
    constructor(
        terms: List<LinearSourceTerm>,
        lower: SemanticRational? = null,
        upper: SemanticRational? = null,
        indicator: LinearSourceIndicator? = null,
    ) : this(terms.toList(), null, null, lower, upper, indicator)

    @InternalKlauseApi
    fun withSides(lower: SemanticRational?, upper: SemanticRational?): LinearSourceRow = LinearSourceRow(
        if (hasDoubleTerms) null else termValues, doubleColumns, doubleCoeffs, lower, upper, indicator,
    )

    @InternalKlauseApi
    companion object {
        // Takes ownership of fresh `columns` and finite `coeffs` arrays without boxing per nonzero.
        fun ofOwnedDoubles(
            columns: IntArray,
            coeffs: DoubleArray,
            lower: SemanticRational? = null,
            upper: SemanticRational? = null,
            indicator: LinearSourceIndicator? = null,
        ): LinearSourceRow = LinearSourceRow(null, columns, coeffs, lower, upper, indicator)
    }
}

/** Exact original affine objective, independent of a working scale or defining column. */
class LinearSourceObjective private constructor(
    termValues: List<LinearSourceTerm>?,
    doubleColumns: IntArray?,
    doubleCoeffs: DoubleArray?,
    /** Original constant term. */
    val constant: SemanticRational = SemanticRational.ZERO,
    /** Original source direction. */
    val sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
) : LinearSourceTerms(termValues, doubleColumns, doubleCoeffs) {
    /** Construct a linear source objective from explicit rational terms. */
    constructor(
        terms: List<LinearSourceTerm>,
        constant: SemanticRational = SemanticRational.ZERO,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ) : this(terms.toList(), null, null, constant, sense)

    @InternalKlauseApi
    companion object {
        // Takes ownership of fresh `columns` and finite `coeffs` arrays without boxing per nonzero.
        fun ofOwnedDoubles(
            columns: IntArray,
            coeffs: DoubleArray,
            constant: SemanticRational = SemanticRational.ZERO,
            sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
        ): LinearSourceObjective = LinearSourceObjective(null, columns, coeffs, constant, sense)
    }
}

/**
 * A retained linear source before denominator clearing, integer rounding or numerical projection.
 * Bounds are effective source declarations; [semantics] retains their captured interpretation.
 * Engine views may normalize these rows without changing their original tolerance or objective units.
 */
class LinearSourceProblem @InternalKlauseApi constructor(
    variables: List<LinearSourceVariable>,
    rows: List<LinearSourceRow>,
    /** Original affine objective, or null for satisfaction. */
    val objective: LinearSourceObjective?,
    /** Effective interpretation captured before constructing an engine view. */
    override val semantics: EffectiveSourceSemantics,
    binaryColumns: Set<Int>,
    extensions: List<LinearSourceExtension> = emptyList(),
) : SourceSemanticsOwner {
    /** Capture a source with ordinary integral and continuous declarations. */
    constructor(
        variables: List<LinearSourceVariable>,
        rows: List<LinearSourceRow>,
        objective: LinearSourceObjective? = null,
        semantics: EffectiveSourceSemantics = defaultIrSemantics,
    ) : this(variables, rows, objective, semantics, emptySet())

    @InternalKlauseApi
    val binaryColumns: Set<Int> = binaryColumns.toSet()

    @InternalKlauseApi
    val extensions: List<LinearSourceExtension> = extensions.toList()

    @InternalKlauseApi
    val variableValues: List<LinearSourceVariable> = variables.toList()

    @InternalKlauseApi
    val rowValues: List<LinearSourceRow> = rows.toList()

    init {
        val varCount = variableValues.size
        require(this.binaryColumns.all { it in 0 until varCount && variableValues[it].integer })
        val names = HashSet<String>(varCount)
        for (variable in variableValues) {
            require(names.add(variable.name)) { "linear source declaration names must be unique" }
        }
        for (row in rowValues) {
            require(row.namesColumnsBelow(varCount)) { "invalid linear source column" }
            row.indicator?.let {
                require(it.column in 0 until varCount && variableValues[it.column].integer) {
                    "linear source indicator must name an integer declaration"
                }
            }
        }
        require(objective?.namesColumnsBelow(varCount) != false) { "invalid linear source objective column" }
    }

    // Fixed per source, so acceptance, its widened envelope and every rendered record read one scale; null once
    // `control` stops it. Built on the first completed read, under that reader's budget; the scale holds only final
    // arrays, so a concurrent reader sees it whole or builds its own.
    @InternalKlauseApi
    fun toleranceRowScale(control: ExecutionControl): ToleranceRowScale? =
        builtToleranceRowScale ?: equilibratedRowScale(control)?.also { builtToleranceRowScale = it }

    private var builtToleranceRowScale: ToleranceRowScale? = null

    /** Independent declaration container in source order. */
    val variables: List<LinearSourceVariable> get() = variableValues.toList()

    /** Independent original-row container. */
    val rows: List<LinearSourceRow> get() = rowValues.toList()

    /** Original integer declaration names mapped to integer output identities. */
    val intVarNames: Map<String, Int> get() = variableValues.filter { it.integer }
        .mapIndexed { id, variable -> variable.name to id }.toMap()

    /** Original continuous declaration names mapped to real output identities. */
    val realVarNames: Map<String, Int> get() = variableValues.filterNot { it.integer }
        .mapIndexed { id, variable -> variable.name to id }.toMap()
}
