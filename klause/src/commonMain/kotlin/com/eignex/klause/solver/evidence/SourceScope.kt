package com.eignex.klause.solver.evidence

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.util.numbers.BigFraction

/** Original source coordinate, independent of engine column numbering. */
data class SourceCoordinate(
    /** Source declaration namespace. */
    val kind: Kind,
    /** Zero-based index in that namespace. */
    val id: Int,
) {
    /** Source declaration namespace. */
    enum class Kind {
        /** Boolean declaration. */
        Boolean,

        /** Integer declaration. */
        Integer,

        /** Real declaration. */
        Real,
    }

    init {
        require(id >= 0)
    }
}

/** Declared semantics and revision identity of the original source. */
data class SourceRevision(
    /** Original-source revision identifier, such as its content hash. */
    val identity: String,
    /** Declared source semantics identifier. */
    val semantics: String,
) {
    init {
        require(identity.isNotBlank() && semantics.isNotBlank())
    }
}

/** Exact invocation or branch restrictions in original coordinates. */
class SourceCondition(
    bools: Map<Int, Boolean> = emptyMap(),
    lower: Map<SourceCoordinate, BigFraction> = emptyMap(),
    upper: Map<SourceCoordinate, BigFraction> = emptyMap(),
) {
    private var capturedIntegerRows: Set<SourceInequality> = emptySet()
    internal val integerRows: Set<SourceInequality> get() = capturedIntegerRows.toSet()
    private var capturedBools = bools.toMap()
    private var capturedLower = lower.toMap()
    private var capturedUpper = upper.toMap()

    // Branch construction shares owned snapshots and replaces only the changed restriction map.
    private constructor(
        ownedBools: Map<Int, Boolean>,
        ownedLower: Map<SourceCoordinate, BigFraction>,
        ownedUpper: Map<SourceCoordinate, BigFraction>,
        ownedRows: Set<SourceInequality>,
    ) : this() {
        capturedBools = ownedBools
        capturedLower = ownedLower
        capturedUpper = ownedUpper
        capturedIntegerRows = ownedRows
    }

    /** Boolean pins. */
    val bools: Map<Int, Boolean> get() = capturedBools.toMap()

    /** Inclusive numeric lower bounds, including exact pins. */
    val lower: Map<SourceCoordinate, BigFraction> get() = capturedLower.toMap()

    /** Inclusive numeric upper bounds, including exact pins. */
    val upper: Map<SourceCoordinate, BigFraction> get() = capturedUpper.toMap()

    internal val hasNumericBounds: Boolean get() = capturedLower.isNotEmpty() || capturedUpper.isNotEmpty()
    internal val coordinateRestrictionCount: Long get() =
        capturedBools.size.toLong() + capturedLower.size + capturedUpper.size
    internal val integerRowStorageEntries: Long get() = capturedIntegerRows.sumOf { it.supportSize.toLong() + 1L }

    internal fun copy(bools: Map<Int, Boolean> = capturedBools,
        lower: Map<SourceCoordinate, BigFraction> = capturedLower,
        upper: Map<SourceCoordinate, BigFraction> = capturedUpper): SourceCondition =
        SourceCondition(bools, lower, upper).withRows(capturedIntegerRows)

    internal fun boundValue(coordinate: SourceCoordinate, upper: Boolean): BigFraction? =
        if (upper) capturedUpper[coordinate] else capturedLower[coordinate]

    internal inline fun forEachNumericBound(visit: (SourceCoordinate, BigFraction, Boolean) -> Unit) {
        for ((coordinate, value) in capturedLower) visit(coordinate, value, false)
        for ((coordinate, value) in capturedUpper) visit(coordinate, value, true)
    }

    internal fun booleanValue(id: Int): Boolean? = capturedBools[id]

    internal fun usesDeclaredCoordinates(contains: (SourceCoordinate) -> Boolean): Boolean =
        capturedBools.keys.all { contains(SourceCoordinate(SourceCoordinate.Kind.Boolean, it)) } &&
            capturedLower.keys.all(contains) && capturedUpper.keys.all(contains)

    init {
        require(capturedBools.keys.all { it >= 0 })
        require(capturedLower.keys.none { it.kind == SourceCoordinate.Kind.Boolean } &&
            capturedUpper.keys.none { it.kind == SourceCoordinate.Kind.Boolean })
    }

    internal fun implies(other: SourceCondition): Boolean =
        impliesBooleanAndRows(other) &&
            (capturedLower === other.capturedLower ||
                other.capturedLower.all { (id, value) -> capturedLower[id]?.let { it >= value } == true }) &&
            (capturedUpper === other.capturedUpper ||
                other.capturedUpper.all { (id, value) -> capturedUpper[id]?.let { it <= value } == true })

    internal fun impliesBooleanAndRows(other: SourceCondition): Boolean =
        (capturedBools === other.capturedBools ||
            other.capturedBools.all { (id, value) -> capturedBools[id] == value }) &&
            (capturedIntegerRows === other.capturedIntegerRows ||
                capturedIntegerRows.containsAll(other.capturedIntegerRows))

    internal fun sameBooleanPins(other: SourceCondition): Boolean = capturedBools == other.capturedBools

    internal fun hasIntegerRow(row: SourceInequality): Boolean = row in capturedIntegerRows

    internal fun pin(id: Int, value: Boolean): SourceCondition {
        require(id >= 0)
        return SourceCondition(capturedBools + (id to value), capturedLower, capturedUpper, capturedIntegerRows)
    }

    internal fun bound(id: SourceCoordinate, value: BigFraction, upper: Boolean): SourceCondition {
        require(id.kind != SourceCoordinate.Kind.Boolean)
        return if (upper) SourceCondition(capturedBools, capturedLower, capturedUpper + (id to
            (capturedUpper[id]?.let { if (it < value) it else value } ?: value)), capturedIntegerRows)
        else SourceCondition(capturedBools, capturedLower + (id to
            (capturedLower[id]?.let { if (it > value) it else value } ?: value)), capturedUpper, capturedIntegerRows)
    }

    internal fun integerBound(row: SourceInequality): SourceCondition =
        SourceCondition(capturedBools, capturedLower, capturedUpper, capturedIntegerRows + row)

    private fun withRows(rows: Set<SourceInequality>): SourceCondition = apply { capturedIntegerRows = rows }

    override fun equals(other: Any?): Boolean = other is SourceCondition &&
        capturedBools == other.capturedBools && capturedLower == other.capturedLower &&
        capturedUpper == other.capturedUpper && capturedIntegerRows == other.capturedIntegerRows

    override fun hashCode(): Int =
        31 * (31 * (31 * capturedBools.hashCode() + capturedLower.hashCode()) + capturedUpper.hashCode()) +
            capturedIntegerRows.hashCode()
}

/** Source objective identity and invocation direction. */
data class SourceObjective(
    /** Original source objective identifier. */
    val identity: String,
    /** Invocation optimization direction. */
    val sense: ObjectiveSense,
) {
    init {
        require(identity.isNotBlank())
    }
}

/** Complete scope required for every retained source claim. */
data class SourceScope(
    /** Original source revision and declared semantics. */
    val revision: SourceRevision,
    /** Exact invocation restrictions in original coordinates. */
    val condition: SourceCondition = SourceCondition(),
    /** Original source objective and invocation direction, when optimizing. */
    val objective: SourceObjective? = null,
)
