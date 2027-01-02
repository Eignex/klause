package com.eignex.klause.factor.bool.internals

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.areStrictlyIncreasing
import com.eignex.klause.factor.coalesceLinearTerms
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.constsOf
import com.eignex.klause.ir.structural.KeySink
import kotlin.concurrent.Volatile

@InternalKlauseApi
class CountedLiterals private constructor(
    val distinct: IntArray,
    val weights: LongConstList,
    val count: Int,
) {
    @Volatile
    private var expanded: IntArray? = null

    fun withMultiplicity(): IntArray {
        if (count == distinct.size) return distinct
        expanded?.let { return it }
        val result = IntArray(count)
        var start = 0
        for (index in distinct.indices) {
            val end = start + weights.at(index).toInt()
            result.fill(distinct[index], start, end)
            start = end
        }
        expanded = result
        return result
    }

    fun remap(mapping: VarRemap): CountedLiterals {
        val mapped = mapping.lits(distinct)
        if (count == distinct.size) return take(mapped)
        val coalesced = coalesceLinearTerms(mapped, weights.toLongArray())
        return CountedLiterals(coalesced.vars, constsOf(coalesced.coeffs), count)
    }

    fun emitKey(sink: KeySink) {
        sink.int(count)
        sink.int(distinct.size)
        for (index in distinct.indices) {
            sink.int(distinct[index])
            sink.long(weights.at(index))
        }
    }

    @InternalKlauseApi
    companion object {
        fun of(literals: IntArray): CountedLiterals = take(literals.copyOf())

        fun ofWeighted(literals: IntArray, weights: LongArray, count: Int): CountedLiterals {
            require(literals.size == weights.size) { "literals and weights size mismatch" }
            require(count >= 0) { "literal count must be non-negative: $count" }
            if (literals.areStrictlyIncreasing()) {
                return if (count == literals.size) {
                    unweighted(literals.copyOf())
                } else {
                    CountedLiterals(literals.copyOf(), constsOf(weights.copyOf()), count)
                }
            }
            val coalesced = coalesceLinearTerms(literals, weights)
            return if (count == coalesced.vars.size) {
                unweighted(coalesced.vars)
            } else {
                CountedLiterals(coalesced.vars, constsOf(coalesced.coeffs), count)
            }
        }

        private fun take(literals: IntArray): CountedLiterals {
            if (literals.areStrictlyIncreasing()) return unweighted(literals)
            literals.sort()
            var firstRepeat = 1
            while (firstRepeat < literals.size && literals[firstRepeat - 1] != literals[firstRepeat]) firstRepeat++
            if (firstRepeat == literals.size) return unweighted(literals)

            var size = firstRepeat
            val counts = IntArray(literals.size) { 1 }
            for (index in firstRepeat until literals.size) {
                if (literals[size - 1] == literals[index]) {
                    counts[size - 1]++
                } else {
                    literals[size++] = literals[index]
                }
            }
            return CountedLiterals(literals.copyOf(size), constsOf(counts.copyOf(size)), literals.size)
        }

        private fun unweighted(literals: IntArray): CountedLiterals =
            CountedLiterals(literals, UnitConsts(literals.size), literals.size)
    }
}
