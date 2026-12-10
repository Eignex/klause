package com.eignex.klause.ir

internal sealed interface LinearRowSet<T : Any> {
    data class Interval<T : Any>(
        val lower: T?,
        val upper: T?,
        val lowerStrict: Boolean = false,
        val upperStrict: Boolean = false,
    ) : LinearRowSet<T>

    data class Excluded<T : Any>(val point: T) : LinearRowSet<T>

    companion object {
        fun <T : Any> comparison(relation: LinearOp, bound: T, strict: Boolean): LinearRowSet<T> = when (relation) {
            LinearOp.LE -> Interval(null, bound, upperStrict = strict)
            LinearOp.GE -> Interval(bound, null, lowerStrict = strict)
            LinearOp.EQ -> Interval(bound, bound)
            LinearOp.NE -> Excluded(bound)
        }
    }
}
