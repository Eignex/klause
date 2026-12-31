@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

@InternalKlauseApi
class ExactLpNumber private constructor(
    val value: BigFraction,
    val ieeeBits: Long?,
    private val integer: Long?,
) {
    val approximation: Double by lazy(LazyThreadSafetyMode.PUBLICATION) {
        ieeeBits?.let { Double.fromBits(it) } ?: value.toDouble()
    }

    // An integer LpModel has no binary64 provenance, so a value carrying IEEE input bits has no form there.
    fun integerModelLong(): Long? = if (ieeeBits == null) exactLong() else null

    fun exactLong(): Long? = integer

    override fun equals(other: Any?): Boolean =
        other is ExactLpNumber && value == other.value && ieeeBits == other.ieeeBits
    override fun hashCode(): Int = 31 * value.hashCode() + (ieeeBits?.hashCode() ?: 0)

    @InternalKlauseApi
    companion object {
        private val zero = ExactLpNumber(BigFraction.ZERO, null, 0L)
        private val one = ExactLpNumber(BigFraction.ONE, null, 1L)
        private val negativeOne = ExactLpNumber(BigFraction.MINUS_ONE, null, -1L)

        fun of(value: Long): ExactLpNumber = when (value) {
            0L -> zero
            1L -> one
            -1L -> negativeOne
            else -> ExactLpNumber(BigFraction.ofLong(value), null, value)
        }

        fun of(value: BigFraction): ExactLpNumber {
            val integer = value.toLongExactOrNull()
            return when (integer) {
                0L -> zero
                1L -> one
                -1L -> negativeOne
                else -> ExactLpNumber(value, null, integer)
            }
        }

        fun ofIeee(value: Double): ExactLpNumber {
            val exact = requireNotNull(BigFraction.ofDouble(value)) { "exact input must be finite" }
            return ExactLpNumber(exact, value.toRawBits(), exact.toLongExactOrNull())
        }
    }
}

@InternalKlauseApi
data class ExactLpPremise(val variable: Int, val upper: Boolean, val threshold: ExactLpNumber) {
    init {
        require(variable >= 0)
    }
}

@InternalKlauseApi
class ExactLpPremises(bounds: List<ExactLpPremise>, literals: List<Int> = emptyList()) {
    private val bounds = bounds.toList()
    private val literals = literals.toList()
    val size: Long get() = bounds.size.toLong() * 3 + literals.size
    val hasIeeeInput: Boolean get() = bounds.any { it.threshold.ieeeBits != null }

    fun boundEntries(): List<ExactLpPremise> = bounds.toList()
    fun literalEntries(): List<Int> = literals.toList()

    override fun equals(other: Any?): Boolean = other is ExactLpPremises &&
        bounds == other.bounds && literals == other.literals

    override fun hashCode(): Int = 31 * bounds.hashCode() + literals.hashCode()
}

@InternalKlauseApi
data class ExactLpSide(
    val number: ExactLpNumber,
    val strict: Boolean = false,
    val premises: ExactLpPremises? = null,
)

@InternalKlauseApi
data class ExactLpBounds(val lower: ExactLpSide? = null, val upper: ExactLpSide? = null) {
    val consistent: Boolean get() = lower == null || upper == null ||
        lower.number.value < upper.number.value ||
        (lower.number.value == upper.number.value && !lower.strict && !upper.strict)
    val fixed: Boolean get() = lower != null && upper != null && consistent &&
        lower.number.value == upper.number.value
}

@InternalKlauseApi
data class ExactLpColumn(
    val bounds: ExactLpBounds,
    val origin: ExactLpNumber = ExactLpNumber.of(0L),
    val integral: Boolean = true,
    val tag: Int = -1,
)

@InternalKlauseApi
data class ExactLpRow(
    val global: Boolean = true,
    val strict: Boolean = false,
    val premises: ExactLpPremises? = null,
)

@InternalKlauseApi
data class ExactLpEntry(val row: Int, val number: ExactLpNumber)

// Costs and k are in scaled minimized units; externalConstant is already in minimized source units.
// J_min = (c*z + k)/scale + externalConstant; J_source = sign(sense)*J_min.
@InternalKlauseApi
class ExactLpObjective(
    costs: List<ExactLpNumber>,
    val constant: ExactLpNumber = ExactLpNumber.of(0L),
    val scale: ExactLpNumber = ExactLpNumber.of(1L),
    val externalConstant: ExactLpNumber = ExactLpNumber.of(0L),
    val sense: Sense = Sense.MINIMIZE,
) {
    private val costs = costs.toList()
    val size: Int get() = costs.size

    init {
        require(scale.value.signum() > 0) { "objective scale must be positive" }
    }

    fun cost(column: Int): ExactLpNumber = costs[column]

    fun withCosts(values: List<ExactLpNumber>): ExactLpObjective =
        ExactLpObjective(values, constant, scale, externalConstant, sense)

    fun minimizedValue(point: List<BigFraction>): BigFraction {
        require(point.size == size)
        var value = constant.value
        for (j in point.indices) value += costs[j].value * point[j]
        return value * scale.value.reciprocal() + externalConstant.value
    }

    fun sourceValue(point: List<BigFraction>): BigFraction = minimizedValue(point) *
        BigFraction.ofLong(if (sense == Sense.MINIMIZE) 1L else -1L)

    fun withConstant(value: ExactLpNumber): ExactLpObjective = ExactLpObjective(
        costs,
        value,
        scale,
        externalConstant,
        sense,
    )

    override fun equals(other: Any?): Boolean = other is ExactLpObjective && costs == other.costs &&
        constant == other.constant && scale == other.scale && externalConstant == other.externalConstant &&
        sense == other.sense

    override fun hashCode(): Int = listOf(costs, constant, scale, externalConstant, sense).hashCode()
}

// Scalar revisions share the immutable matrix. Appending rows creates a new cache.
private class MatrixCache(matrix: List<List<ExactLpEntry>>) {
    val reconstruction = AtomicReference<List<List<Pair<Int, BigFraction>>>?>(null)
    val coefficientBits: Int by lazy {
        var widest = 1
        for (column in matrix) {
            for (entry in column) widest = maxOf(widest, entry.number.value.maxBitLength())
        }
        widest
    }
}

@InternalKlauseApi
class ExactLpModel private constructor(
    private val matrix: List<List<ExactLpEntry>>,
    private val rightHandSide: List<ExactLpNumber>,
    private val columns: List<ExactLpColumn>,
    private val rows: List<ExactLpRow>,
    val objective: ExactLpObjective,
    validateMatrix: Boolean,
    private val matrixCache: MatrixCache = MatrixCache(matrix),
    private val appendLineage: RowAppendToken? = RowAppendToken(null, 0),
) {
    constructor(
        matrix: List<List<ExactLpEntry>>,
        rhs: List<ExactLpNumber>,
        columns: List<ExactLpColumn>,
        rows: List<ExactLpRow>,
        objective: ExactLpObjective,
    ) : this(matrix.map { it.toList() }, rhs.toList(), columns.toList(), rows.toList(), objective, true)
    val n: Int get() = matrix.size
    val m: Int get() = rows.size
    val numVars: Int get() = columns.size
    val coefficientBits: Int get() = matrixCache.coefficientBits
    private var storageCache: LpLayoutStorage? = null
    val layoutStorage: LpLayoutStorage get() = storageCache ?: LpLayoutStorage.of(this).also { storageCache = it }
    val keySize: Long get() = layoutStorage.total

    init {
        require(n.toLong() + m == numVars.toLong() && rightHandSide.size == m && objective.size == numVars)
        if (validateMatrix) {
            for (column in this.matrix) {
                var previousRow = -1
                for (entry in column) {
                    require(entry.row > previousRow && entry.row < m)
                    previousRow = entry.row
                }
            }
            require((n until numVars).all { this.columns[it].origin.value.isZero }) { "slack origins must be zero" }
        }
    }

    fun column(j: Int): ExactLpColumn = columns[j]
    fun row(i: Int): ExactLpRow = rows[i]
    fun rhs(i: Int): ExactLpNumber = rightHandSide[i]
    fun entries(j: Int): List<ExactLpEntry> = matrix[j].toList()

    // Engine kernels read the owned immutable list; caller snapshots go through entries.
    fun columnEntries(j: Int): List<ExactLpEntry> = matrix[j]

    fun appendScopedRows(
        addedColumns: List<LpStructuralColumn>,
        addedRows: List<LpScopedRow>,
    ): ExactLpModel {
        val additions = arrayOfNulls<ArrayList<ExactLpEntry>>(n + addedColumns.size)
        for ((index, row) in addedRows.withIndex()) {
            require(row.logical.origin.value.isZero) { "slack origins must be zero" }
            val rowIndex = m + index
            val terms = row.terms
            for (term in 0 until terms.size) {
                val column = terms.columnAt(term)
                val entries = additions[column] ?: ArrayList<ExactLpEntry>().also { additions[column] = it }
                require(entries.lastOrNull()?.row != rowIndex) { "duplicate structural coefficient in appended row" }
                entries.add(ExactLpEntry(rowIndex, terms.coefficientAt(term)))
            }
        }
        val appendedMatrix = List(additions.size) { column ->
            val previous = matrix.getOrNull(column).orEmpty()
            additions[column]?.let { previous + it } ?: previous
        }
        return ExactLpModel(
            appendedMatrix,
            rightHandSide + addedRows.map { it.rhs },
            columns.subList(0, n) + addedColumns.map { it.column } +
                columns.subList(n, numVars) + addedRows.map { it.logical },
            rows + addedRows.map { it.metadata },
            objective.withCosts(
                List(n) { objective.cost(it) } + addedColumns.map { it.cost } +
                    List(m) { objective.cost(n + it) } + addedRows.map { it.cost },
            ),
            // Existing columns are validated and immutable, and new entries follow them in row order.
            validateMatrix = false,
            appendLineage = if (addedColumns.isEmpty() && addedRows.isNotEmpty() && appendLineage != null) {
                appendLineage.child()
            } else {
                RowAppendToken(null, 0)
            },
        )
    }

    fun reconstructionColumns(): List<List<Pair<Int, BigFraction>>>? = matrixCache.reconstruction.load()

    fun retainReconstructionColumns(columns: List<List<Pair<Int, BigFraction>>>) {
        matrixCache.reconstruction.compareAndSet(null, columns)
    }

    fun copy(
        rhs: List<ExactLpNumber> = this.rightHandSide,
        columns: List<ExactLpColumn> = this.columns,
        rows: List<ExactLpRow> = this.rows,
        objective: ExactLpObjective = this.objective,
    ): ExactLpModel {
        require(columns.size == numVars && columns.indices.all { columns[it].origin == this.columns[it].origin }) {
            "coordinate changes require recentered"
        }
        require(rhs.size == m)
        return ExactLpModel(
            matrix,
            if (rhs === rightHandSide) rightHandSide else rhs.toList(),
            if (columns === this.columns) this.columns else columns.toList(),
            if (rows === this.rows) this.rows else rows.toList(),
            objective,
            false,
            matrixCache,
        ).also { it.storageCache = if (rows === this.rows) layoutStorage else layoutStorage.withRows(rows) }
    }

    // For a caller that changed only bounds and integrality, so every invariant `copy` rechecks already holds. The
    // bound trail derives a state per search push this way; `copy`'s exact linear-time checks would cost every push.
    fun withBoundColumns(columns: List<ExactLpColumn>): ExactLpModel {
        require(columns.size == numVars)
        return ExactLpModel(
            matrix, rightHandSide, columns, rows, objective, false, matrixCache, appendLineage = null,
        ).also {
            it.storageCache = layoutStorage
        }
    }

    // Hiding logicals can clear strictness but leaves every coefficient and premise in place.
    internal fun withHiddenRows(
        columns: LpColumnArray<ExactLpColumn>,
        changed: IntArray,
        token: ExecutionControl,
    ): ExactLpModel {
        var metadata: LpColumnArray<ExactLpRow>? = null
        for (column in changed) {
            token.pollRowEdit()
            val index = column - n
            val row = rows[index]
            if (!row.strict) continue
            val current = metadata ?: LpColumnArray.build(m) {
                token.pollRowEdit()
                rows[it]
            }
            metadata = current.with(index, row.copy(strict = false))
        }
        return ExactLpModel(
            matrix, rightHandSide, columns, metadata ?: rows, objective, false, matrixCache, appendLineage = null,
        ).also { it.storageCache = storageCache }
    }

    fun withObjective(objective: ExactLpObjective): ExactLpModel {
        require(objective.size == numVars)
        return ExactLpModel(
            matrix, rightHandSide, columns, rows, objective, false, matrixCache, appendLineage,
        ).also {
            it.storageCache = layoutStorage
        }
    }

    fun sharesRegion(other: ExactLpModel): Boolean = matrix === other.matrix &&
        rightHandSide === other.rightHandSide && columns === other.columns && rows === other.rows

    fun isRowAppendDescendantOf(other: ExactLpModel): Boolean {
        val current = appendLineage ?: return false
        val ancestor = other.appendLineage ?: return false
        return current.isDescendantOf(ancestor)
    }

    fun recentered(origins: List<ExactLpNumber>): ExactLpModel {
        require(origins.size == n)
        if ((0 until n).all { origins[it] == columns[it].origin }) return copy()
        require(!hasIeeeInput() && origins.none { it.ieeeBits != null }) {
            "IEEE source recenter requires retained input history"
        }
        val rhs = rightHandSide.toMutableList()
        val columns = this.columns.toMutableList()
        var constant = objective.constant.value
        for (j in 0 until n) {
            val delta = origins[j].value - columns[j].origin.value
            if (!delta.isZero) {
                for (entry in matrix[j]) {
                    rhs[entry.row] = ExactLpNumber.of(rhs[entry.row].value - entry.number.value * delta)
                }
                constant += objective.cost(j).value * delta
            }
            columns[j] = columns[j].copy(bounds = columns[j].bounds.recentered(delta), origin = origins[j])
        }
        val nextObjective = if (constant == objective.constant.value) {
            objective
        } else {
            objective.withConstant(ExactLpNumber.of(constant))
        }
        return ExactLpModel(matrix, rhs.toList(), columns.toList(), rows, nextObjective, false, matrixCache).also {
            it.storageCache = layoutStorage
        }
    }

    private fun hasIeeeInput(): Boolean = matrix.any { entries -> entries.any { it.number.ieeeBits != null } } ||
        rightHandSide.any { it.ieeeBits != null } || columns.any { column ->
            column.origin.ieeeBits != null || listOfNotNull(column.bounds.lower, column.bounds.upper).any {
                it.number.ieeeBits != null || it.premises?.hasIeeeInput == true
            }
        } || rows.any { it.premises?.hasIeeeInput == true } ||
        (0 until objective.size).any { objective.cost(it).ieeeBits != null } ||
        listOf(objective.constant, objective.scale, objective.externalConstant).any { it.ieeeBits != null }

    // Full immutable value comparison includes raw input bits, provenance and objective units.
    fun sameAuthority(other: ExactLpModel): Boolean = matrix == other.matrix &&
        rightHandSide == other.rightHandSide && columns == other.columns && rows == other.rows &&
        objective == other.objective

    fun sameMatrix(other: ExactLpModel): Boolean = n == other.n && m == other.m &&
        matrix == other.matrix && rows == other.rows

    @InternalKlauseApi
    companion object {
        // Import owns every list, including the individual columns.
        fun fromOwnedStorage(
            matrix: List<List<ExactLpEntry>>,
            rhs: List<ExactLpNumber>,
            columns: List<ExactLpColumn>,
            rows: List<ExactLpRow>,
            objective: ExactLpObjective,
        ): ExactLpModel = ExactLpModel(matrix, rhs, columns, rows, objective, validateMatrix = true)
    }
}

@InternalKlauseApi
fun exactDouble(value: Double): BigFraction = checkNotNull(BigFraction.ofDouble(value))

private fun ExactLpBounds.recentered(delta: BigFraction): ExactLpBounds {
    if (delta.isZero) return this
    fun shift(side: ExactLpSide?): ExactLpSide? = side?.copy(number = ExactLpNumber.of(side.number.value - delta))
    return ExactLpBounds(shift(lower), shift(upper))
}
