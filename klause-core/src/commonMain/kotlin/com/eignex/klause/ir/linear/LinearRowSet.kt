package com.eignex.klause.ir.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearOp

@InternalKlauseApi
sealed interface LinearRowSet<T : Any> {
    @InternalKlauseApi
    data class Interval<T : Any>(
        val lower: T?,
        val upper: T?,
        val lowerStrict: Boolean = false,
        val upperStrict: Boolean = false,
    ) : LinearRowSet<T>

    @InternalKlauseApi
    data class Excluded<T : Any>(val point: T) : LinearRowSet<T>

    @InternalKlauseApi
    companion object {
        fun <T : Any> comparison(relation: LinearOp, bound: T, strict: Boolean): LinearRowSet<T> = when (relation) {
            LinearOp.LE -> Interval(null, bound, upperStrict = strict)
            LinearOp.GE -> Interval(bound, null, lowerStrict = strict)
            LinearOp.EQ -> Interval(bound, bound)
            LinearOp.NE -> Excluded(bound)
        }
    }
}

@InternalKlauseApi
val LinearRowSet<*>.singleRelation: LinearOp
    get() = when (this) {
        is LinearRowSet.Excluded -> LinearOp.NE
        is LinearRowSet.Interval -> when {
            lower == null -> LinearOp.LE
            upper == null -> LinearOp.GE
            else -> {
                check(lower === upper || lower == upper) { "a ranged interval has no single comparison" }
                LinearOp.EQ
            }
        }
    }

@InternalKlauseApi
val <T : Any> LinearRowSet<T>.singleBound: T
    get() = when (this) {
        is LinearRowSet.Excluded -> point
        is LinearRowSet.Interval -> upper ?: checkNotNull(lower)
    }

@InternalKlauseApi
val LinearRowSet<*>.singleStrict: Boolean
    get() = this is LinearRowSet.Interval && (lowerStrict || upperStrict)

// Whether stating the set takes two rows.
@InternalKlauseApi
val LinearRowSet<*>.isRange: Boolean
    get() = this is LinearRowSet.Interval && lower != null && upper != null &&
        (lower != upper || lowerStrict || upperStrict)

@InternalKlauseApi
inline fun <T : Any, R : Any> LinearRowSet<T>.mapBounds(transform: (T) -> R): LinearRowSet<R> = when (this) {
    is LinearRowSet.Excluded -> LinearRowSet.Excluded(transform(point))
    is LinearRowSet.Interval ->
        LinearRowSet.Interval(lower?.let(transform), upper?.let(transform), lowerStrict, upperStrict)
}
