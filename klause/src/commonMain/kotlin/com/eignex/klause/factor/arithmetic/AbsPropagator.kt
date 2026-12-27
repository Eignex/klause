package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.klause.propagation.antecedentsAcrossHoles
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs

internal class AbsPropagator(private val operand: Int, private val result: Int) : Propagator {
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]

    @Suppress("ReturnCount", "CyclomaticComplexMethod")
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        if (operand == result) {
            if (!state.tightenIntMin(operand, 0L)) {
                return fail(state, null, boundLit(state, operand, upper = true))
            }
            return true
        }
        if (!state.tightenIntMin(result, 0L)) {
            return fail(state, null, boundLit(state, result, upper = true))
        }
        val rMax = state.intDomains[result].max
        val opDom = state.intDomains[operand]
        if (-rMax > opDom.min || rMax < opDom.max) {
            val rMaxAnt = boundReason(state, result, upper = true)
            if (-rMax > opDom.min && !state.tightenIntMin(operand, -rMax, rMaxAnt)) {
                return fail(state, rMaxAnt, boundLit(state, operand, upper = true))
            }
            if (rMax < state.intDomains[operand].max && !state.tightenIntMax(operand, rMax, rMaxAnt)) {
                return fail(state, rMaxAnt, boundLit(state, operand, upper = false))
            }
        }
        val input = state.intDomains[operand]
        val closestPositive = input.ceilingOrNull(0L)
        val closestNegative = input.floorOrNull(0L)
        val lower = minOf(closestPositive ?: Long.MAX_VALUE, closestNegative?.let { -it } ?: Long.MAX_VALUE)
        if (lower > state.intDomains[result].min) {
            val lowerAnt = lowerBoundReason(state, input, lower)
            if (!state.tightenIntMin(result, lower, lowerAnt)) {
                return fail(state, lowerAnt, boundLit(state, result, upper = true))
            }
        }
        val upper = maxOf(abs(input.min), abs(input.max))
        if (upper < state.intDomains[result].max) {
            val upperAnt = upperBoundReason(state, input, upper)
            if (!state.tightenIntMax(result, upper, upperAnt)) {
                return fail(state, upperAnt, boundLit(state, result, upper = false))
            }
        }
        val output = state.intDomains[result]
        if (input.min >= 0L && output.min > input.min) {
            val ant = signReverseReason(state, input, output, nonNegative = true)
            if (!state.tightenIntMin(operand, output.min, ant)) {
                return fail(state, ant, boundLit(state, operand, upper = true))
            }
        }
        if (input.max <= 0L && -output.min < input.max) {
            val ant = signReverseReason(state, input, output, nonNegative = false)
            if (!state.tightenIntMax(operand, -output.min, ant)) {
                return fail(state, ant, boundLit(state, operand, upper = false))
            }
        }
        return filterDomainValues(state)
    }

    @Suppress("ReturnCount")
    private fun filterDomainValues(state: PropagationState): Boolean {
        val inputs = state.intDomains[operand].spanOrNull(ABS_FILTER_LIMIT)
        if (inputs != null) {
            for (i in 0 until inputs.size) {
                val value = inputs.valueAt(i)
                if (abs(value) !in state.intDomains[result]) {
                    val ant = operandExclusionReason(state, abs(value))
                    if (!state.excludeIntValue(operand, value, ant)) {
                        return fail(state, ant, state.composeIntVarAtomAntecedents(operand))
                    }
                }
            }
        }
        val outputs = state.intDomains[result].spanOrNull(ABS_FILTER_LIMIT)
        if (outputs != null) {
            for (i in 0 until outputs.size) {
                val value = outputs.valueAt(i)
                val domain = state.intDomains[operand]
                if (value !in domain && -value !in domain) {
                    val ant = resultExclusionReason(state, value)
                    if (!state.excludeIntValue(result, value, ant)) {
                        return fail(state, ant, state.composeIntVarAtomAntecedents(result))
                    }
                }
            }
        }
        return true
    }

    private fun lowerBoundReason(state: PropagationState, input: IntDomain, lower: Long): IntArray? = when {
        input.min >= lower -> boundReason(state, operand, upper = false)
        input.max <= -lower -> boundReason(state, operand, upper = true)
        else -> state.antecedentsAcrossHoles(operand, -(lower - 1L)..(lower - 1L), null)
    }

    private fun upperBoundReason(state: PropagationState, input: IntDomain, upper: Long): IntArray? {
        val root = state.rootDomains[operand]
        val loLit = if (root.min < -upper) Lit.make(state.atomVarGe(operand, input.min), false) else Lit.NONE
        val hiLit = if (root.max > upper) Lit.make(state.atomVarLe(operand, input.max), false) else Lit.NONE
        return pairOrNull(loLit, hiLit)
    }

    private fun signReverseReason(
        state: PropagationState,
        input: IntDomain,
        output: IntDomain,
        nonNegative: Boolean,
    ): IntArray? {
        val opRoot = state.rootDomains[operand]
        val opLit = if (nonNegative) {
            if (opRoot.min < 0L) Lit.make(state.atomVarGe(operand, input.min), false) else Lit.NONE
        } else {
            if (opRoot.max > 0L) Lit.make(state.atomVarLe(operand, input.max), false) else Lit.NONE
        }
        val resLit = if (output.min > state.rootDomains[result].min) {
            Lit.make(state.atomVarGe(result, output.min), false)
        } else {
            Lit.NONE
        }
        return pairOrNull(opLit, resLit)
    }

    // Non-null empty array for root-entailed exclusions so edge carves still chain the variable's prior bound.
    private fun operandExclusionReason(state: PropagationState, magnitude: Long): IntArray {
        val lit = state.absenceLiteral(result, magnitude)
        return if (lit == Lit.NONE) emptyIntArray() else intArrayOf(lit)
    }

    private fun resultExclusionReason(state: PropagationState, value: Long): IntArray {
        val pos = state.absenceLiteral(operand, value)
        val neg = if (value == 0L) Lit.NONE else state.absenceLiteral(operand, -value)
        return when {
            pos != Lit.NONE && neg != Lit.NONE && pos != neg -> intArrayOf(pos, neg)
            pos != Lit.NONE -> intArrayOf(pos)
            neg != Lit.NONE -> intArrayOf(neg)
            else -> emptyIntArray()
        }
    }

    private fun boundLit(state: PropagationState, v: Int, upper: Boolean): Int {
        val d = state.intDomains[v]
        val root = state.rootDomains[v]
        return when {
            upper && d.max < root.max -> Lit.make(state.atomVarLe(v, d.max), false)
            !upper && d.min > root.min -> Lit.make(state.atomVarGe(v, d.min), false)
            else -> Lit.NONE
        }
    }

    private fun boundReason(state: PropagationState, v: Int, upper: Boolean): IntArray? {
        val lit = boundLit(state, v, upper)
        return if (lit == Lit.NONE) null else intArrayOf(lit)
    }

    private fun pairOrNull(first: Int, second: Int): IntArray? = when {
        first != Lit.NONE && second != Lit.NONE -> intArrayOf(first, second)
        first != Lit.NONE -> intArrayOf(first)
        second != Lit.NONE -> intArrayOf(second)
        else -> null
    }

    private fun fail(state: PropagationState, premises: IntArray?, extraLit: Int): Boolean {
        state.propagatorFailures[this] = when {
            extraLit == Lit.NONE -> premises ?: emptyIntArray()
            premises == null || premises.isEmpty() -> intArrayOf(extraLit)
            premises.contains(extraLit) -> premises
            else -> premises + extraLit
        }
        return false
    }

    private fun fail(state: PropagationState, premises: IntArray?, extra: IntArray?): Boolean {
        state.propagatorFailures[this] = when {
            extra == null || extra.isEmpty() -> premises ?: emptyIntArray()
            premises == null || premises.isEmpty() -> extra
            else -> {
                val out = IntArrayList(premises.size + extra.size)
                for (lit in premises) out.add(lit)
                for (lit in extra) if (!out.contains(lit)) out.add(lit)
                out.toIntArray()
            }
        }
        return false
    }
}
