package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
data class CutInterval(val lower: BigFraction?, val upper: BigFraction?) {
    fun contains(other: CutInterval): Boolean =
        (lower == null || (other.lower != null && lower <= other.lower)) &&
            (upper == null || (other.upper != null && upper >= other.upper))

    fun intersect(other: CutInterval): CutInterval = CutInterval(
        if (lower == null || (other.lower != null && other.lower > lower)) other.lower else lower,
        if (upper == null || (other.upper != null && other.upper < upper)) other.upper else upper,
    )

    @InternalKlauseApi
    companion object {
        fun of(relation: Relation, bound: BigFraction): CutInterval = when (relation) {
            Relation.GE -> CutInterval(bound, null)
            Relation.LE -> CutInterval(null, bound)
            Relation.EQ -> CutInterval(bound, bound)
        }
    }
}

@InternalKlauseApi
class CutVector<T>(val terms: List<Pair<T, BigFraction>>) {
    private val hash = terms.hashCode()

    override fun hashCode(): Int = hash

    override fun equals(other: Any?): Boolean =
        this === other || (other is CutVector<*> && hash == other.hash && terms == other.terms)
}

@InternalKlauseApi
data class CutRowKey<T>(val vector: CutVector<T>, val interval: CutInterval) {
    fun normalized(): CutRowKey<T> {
        val first = vector.terms.firstOrNull()?.second ?: return this
        if (first == BigFraction.ONE) return this
        val multiplier = first.reciprocal()
        val terms = vector.terms.map { (coordinate, coefficient) -> coordinate to coefficient * multiplier }
        val lower = interval.lower?.times(multiplier)
        val upper = interval.upper?.times(multiplier)
        return CutRowKey(CutVector(terms), if (first.signum() < 0) CutInterval(upper, lower) else {
            CutInterval(lower, upper)
        })
    }
}
