package com.eignex.klause.localsearch.factor.scheduling

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.ENVELOPE_DISCOVERY_CAP
import com.eignex.klause.factor.scheduling.ENVELOPE_TARGET_CAP
import com.eignex.klause.factor.scheduling.ENVELOPE_TERM_CAP
import com.eignex.klause.factor.scheduling.ENVELOPE_VISIT_CAP
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.solution.Move
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal class EnvelopeCompletion(
    private val state: LocalSearchState,
    private val sink: MoveSink,
    private val factorId: Int,
) {
    private var remainingTerms = ENVELOPE_TERM_CAP
    private var remainingVisits = ENVELOPE_VISIT_CAP

    fun complete(geometry: List<Move.IntSet>): List<Move.IntSet> {
        val targets = IntArray(ENVELOPE_TARGET_CAP)
        var count = 0
        var visits = 0
        for (part in geometry) {
            for (id in state.projection.intOccurrences[part.varId]) {
                if (visits++ == ENVELOPE_DISCOVERY_CAP || count == ENVELOPE_TARGET_CAP || !visit()) break
                val row = state.problem.factors[id] as? Linear ?: continue
                if (!row.isPlainIntegerRow || row.op != LinearOp.LE) continue
                val constants = row.integerConstants ?: continue
                if (!spend(row.vars.size)) return geometry
                for (i in row.vars.indices) {
                    val v = row.vars[i]
                    if (constants.coeff(i) != -1L || !sink.allowsInt(v)) continue
                    if (state.projection.intOccurrences[v].binarySearchInt(factorId) >= 0) continue
                    if ((0 until count).any { targets[it] == v }) continue
                    targets[count++] = v
                    if (count == ENVELOPE_TARGET_CAP) break
                }
            }
            if (count == ENVELOPE_TARGET_CAP || visits >= ENVELOPE_DISCOVERY_CAP) break
        }
        val parts = ArrayList(geometry)
        for (i in 0 until count) {
            val v = targets[i]
            val target = lowerTarget(v, parts) ?: continue
            if (target < state.assignment.intValue(v)) parts.add(Move.IntSet(v, target))
        }
        return if (parts.size == geometry.size) geometry else parts
    }

    private fun lowerTarget(v: Int, parts: List<Move.IntSet>): Long? {
        var lower = bigIntOf(state.rootDomains[v].min)
        var found = false
        for (id in state.projection.intOccurrences[v]) {
            if (!visit()) return null
            val row = state.problem.factors[id] as? Linear ?: continue
            if (!row.isPlainIntegerRow || row.op != LinearOp.LE) continue
            val constants = row.integerConstants ?: return null
            if (!spend(row.vars.size)) return null
            val index = row.vars.indexOf(v)
            val coefficient = constants.coeff(index)
            if (coefficient >= 0L) continue
            if (coefficient != -1L) return null
            val required = requiredLower(row, index, parts) ?: return null
            if (required > lower) lower = required
            found = true
        }
        if (!found || lower > bigIntOf(state.assignment.intValue(v))) return null
        return state.rootDomains[v].ceilingOrNull(lower.toLongExact())
    }

    private fun requiredLower(row: Linear, outputIndex: Int, parts: List<Move.IntSet>): BigInt? {
        val constants = checkNotNull(row.integerConstants)
        try {
            var sum = 0L
            for (i in row.vars.indices) {
                if (i == outputIndex) continue
                sum = addExact(sum, mulExact(constants.coeff(i), value(row.vars[i], parts)))
            }
            return bigIntOf(subExact(sum, constants.bound))
        } catch (_: CheckedLongOverflowException) {
            if (!spend(row.vars.size)) return null
            var sum = BIG_ZERO
            for (i in row.vars.indices) {
                if (i == outputIndex) continue
                sum += bigIntOf(constants.coeff(i)) * bigIntOf(value(row.vars[i], parts))
            }
            return sum - bigIntOf(constants.bound)
        }
    }

    private fun value(v: Int, parts: List<Move.IntSet>): Long =
        parts.firstOrNull { it.varId == v }?.newValue ?: state.assignment.intValue(v)

    private fun spend(terms: Int): Boolean {
        if (terms > remainingTerms) return false
        remainingTerms -= terms
        return true
    }

    private fun visit(): Boolean {
        if (remainingVisits == 0) return false
        remainingVisits--
        return true
    }
}
