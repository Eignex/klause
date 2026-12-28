package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal class DivModSupports(relation: DivMod, state: PropagationState, availableCells: Int) {
    private val dividend = relation.dividend
    private val divisor = relation.divisor
    private val sourceDividend = state.intDomains[dividend]
    private val sourceDivisor = divisor?.let { state.intDomains[it] }
    private val roles = relation.intVars
    private val variables = roles.distinct().toIntArray()
    private val columns = IntArray(roles.size) { variables.indexOf(roles[it]) }
    private val supports = Array(variables.size) { LongHashSet() }
    private val minima = LongArray(variables.size)
    private val maxima = LongArray(variables.size)
    val storageCells: Int = 64 + sourceDividend.span().size * (sourceDivisor?.span()?.size ?: 1) * roles.size
    val retained: Boolean = storageCells <= availableCells
    private val dividendIndices = if (retained) MutableLongIntMap() else null
    private val dividendOffsets: IntArray
    private val tuples: LongArray

    init {
        val dividends = sourceDividend.span()
        val divisors = sourceDivisor?.span()
        val constant = relation.constantDivisor
        val constantWord = constant?.takeIf { it.fitsLong() }?.toLongExact()
        val rows = LongArrayList()
        dividendOffsets = if (retained) IntArray(dividends.size + 1) else IntArray(0)
        fun addTuple(av: Long, bv: Long?) {
            val wordDivisor = bv ?: constantWord
            val outputs = if (wordDivisor != null) relation.wordOutputs(av, wordDivisor) else {
                val exact = relation.outputs(bigIntOf(av), checkNotNull(constant)) ?: return
                if (!exact.first.fitsLong() || !exact.second.fitsLong()) return
                exact.first.toLongExact() to exact.second.toLongExact()
            } ?: return
            val values = if (divisor == null) longArrayOf(av, outputs.first, outputs.second)
            else longArrayOf(av, checkNotNull(bv), outputs.first, outputs.second)
            if (roles.indices.any { role ->
                    (0 until role).any { previous ->
                        roles[previous] == roles[role] && values[previous] != values[role]
                    }
                }) return
            for (value in values) rows.add(value)
        }
        var index = 0
        dividends.forEach { av ->
            if (retained) {
                checkNotNull(dividendIndices).put(av, index)
                dividendOffsets[index++] = rows.size
            }
            if (divisors == null) addTuple(av, null) else divisors.forEachValue { bv -> addTuple(av, bv) }
        }
        if (retained) dividendOffsets[dividends.size] = rows.size
        tuples = rows.toLongArray()
    }

    // Output domains never constrain construction: their restored values must recover all supports.
    // Operand coverage is rechecked because this advisory payload survives undo without a snapshot.
    fun covers(state: PropagationState): Boolean =
        covers(sourceDividend, state.intDomains[dividend]) &&
            (divisor == null || covers(checkNotNull(sourceDivisor), state.intDomains[divisor]))

    private fun covers(source: IntDomain, current: IntDomain): Boolean {
        if (source === current) return true
        if (current.min < source.min || current.max > source.max) return false
        if (source.holeCount == 0L) return true
        current.span().forEachValue { if (it !in source) return false }
        return true
    }

    fun filter(state: PropagationState, priorReason: IntArray?, limit: Int): Boolean {
        for (values in supports) values.clear()
        minima.fill(Long.MAX_VALUE)
        maxima.fill(Long.MIN_VALUE)
        val indices = dividendIndices
        if (indices == null) {
            collectSupports(state, 0, tuples.size, firstRole = 0)
        } else {
            state.intDomains[dividend].span().forEachValue { value ->
                val index = indices.getOrDefault(value, -1)
                check(index >= 0)
                collectSupports(state, dividendOffsets[index], dividendOffsets[index + 1], firstRole = 1)
            }
        }
        var reason = priorReason
        var prepared = priorReason != null
        for (column in variables.indices) {
            val values = supports[column]
            if (values.isEmpty()) return false
            val variable = variables[column]
            // Supports are a subset of the live domain, so equal counts prove there is no edit.
            if (state.intDomains[variable].spanOrNull(limit.toLong())?.size == values.size) continue
            if (!prepared) {
                reason = collectHoleAndBoundAntecedents(state, roles)
                prepared = true
            }
            if (!state.tightenIntMin(variable, minima[column], reason) ||
                !state.tightenIntMax(variable, maxima[column], reason)) return false
            val domain = state.intDomains[variable].spanOrNull(limit.toLong()) ?: continue
            if (domain.size == values.size) continue
            domain.forEachValue { value ->
                if (value !in values && !state.excludeIntValue(variable, value, reason)) return false
            }
        }
        return true
    }

    private fun collectSupports(state: PropagationState, start: Int, end: Int, firstRole: Int) {
        var row = start
        while (row < end) {
            var live = true
            for (role in firstRole until roles.size) {
                if (tuples[row + role] !in state.intDomains[roles[role]]) {
                    live = false
                    break
                }
            }
            if (live) {
                for (role in roles.indices) {
                    val value = tuples[row + role]
                    val column = columns[role]
                    supports[column].add(value)
                    if (value < minima[column]) minima[column] = value
                    if (value > maxima[column]) maxima[column] = value
                }
            }
            row += roles.size
        }
    }
}
