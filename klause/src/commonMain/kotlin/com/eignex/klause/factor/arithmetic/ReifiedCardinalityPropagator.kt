package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.factor.bool.internals.pbFalseFormAntecedents
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.arrays.binarySearchInt

internal class ReifiedCardinalityPropagator(
    private val auxBoolVar: Int,
    private val literals: IntArray,
    private val min: Int,
    private val max: Int,
    val boolVars: IntArray,
    val intVars: IntArray,
) : Propagator {

    internal fun wakesOnBoolPin(state: PropagationState, variable: Int): Boolean {
        if (max != literals.size || variable == auxBoolVar) return true
        state.work++
        if (state.boolValues[auxBoolVar] != false) return true
        // A false guard on a lower bound requires an at-most count. Only a true term can tighten it.
        state.work++
        val value = state.boolValues[variable] ?: return true
        state.work++
        return literals.binarySearchInt(Lit.make(variable, value)) >= 0
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val auxVal = state.boolValues[auxBoolVar]
        val auxLit = auxVal?.let { Lit.make(auxBoolVar, !it) } ?: Lit.NONE
        if (auxVal == true) {
            var trueCount = 0
            var falseCount = 0
            for (lit in literals) {
                val b = state.boolValues[Lit.variable(lit)] ?: continue
                if (Lit.evaluate(lit, b)) trueCount++ else falseCount++
            }
            val reason = when {
                trueCount > max -> directionalCardReason(state, auxLit, citeTrue = true, limit = max + 1)
                literals.size - falseCount < min ->
                    directionalCardReason(state, auxLit, citeTrue = false, limit = literals.size - min + 1)
                else -> null
            }
            if (reason != null) return reason
        }
        return pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = auxLit)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        var trueCount = 0
        var falseCount = 0
        for (lit in literals) {
            val v = Lit.variable(lit)
            val b = state.boolValues[v] ?: continue
            if (Lit.evaluate(lit, b)) trueCount++ else falseCount++
        }
        val unassigned = literals.size - trueCount - falseCount
        val minPossible = trueCount
        val maxPossible = trueCount + unassigned

        val definitelyIn = minPossible >= min && maxPossible <= max
        val definitelyOut = maxPossible < min || minPossible > max
        return state.reifiedAuxTail(
            auxBoolVar,
            alwaysHolds = definitelyIn,
            neverHolds = definitelyOut,
            pinAntecedent = { pbFalseFormAntecedents(state, literals, excludeVar = auxBoolVar, extraLit = Lit.NONE) },
            propagateTrue = { a ->
                if (trueCount == max && unassigned > 0) {
                    val ant = if (state.needsBoolPinAntecedents) {
                        directionalCardReason(state, a, citeTrue = true, limit = max)
                    } else null
                    for (lit in literals) {
                        val v = Lit.variable(lit)
                        if (state.boolValues[v] != null) continue
                        if (!state.pinBool(v, !Lit.isPositive(lit), ant)) return@reifiedAuxTail false
                    }
                } else if (trueCount + unassigned == min && unassigned > 0) {
                    val ant = if (state.needsBoolPinAntecedents) {
                        directionalCardReason(state, a, citeTrue = false, limit = falseCount)
                    } else null
                    for (lit in literals) {
                        val v = Lit.variable(lit)
                        if (state.boolValues[v] != null) continue
                        if (!state.pinBool(v, Lit.isPositive(lit), ant)) return@reifiedAuxTail false
                    }
                }
                true
            },
            propagateFalse = { a ->
                if (unassigned == 0) return@reifiedAuxTail true
                val downBranchFeasible = trueCount < min
                val upBranchFeasible = trueCount + unassigned > max
                when {
                    !downBranchFeasible && upBranchFeasible -> {
                        val need = max - trueCount + 1
                        if (need == unassigned) {
                            val ant = pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = a)
                            for (lit in literals) {
                                val v = Lit.variable(lit)
                                if (state.boolValues[v] != null) continue
                                if (!state.pinBool(v, Lit.isPositive(lit), ant)) return@reifiedAuxTail false
                            }
                        }
                    }

                    !upBranchFeasible && downBranchFeasible -> {
                        val cap = min - trueCount - 1
                        if (cap == 0) {
                            val ant = if (max == literals.size) {
                                falseLowerBoundReason(state, a, trueCount)
                            } else pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = a)
                            for (lit in literals) {
                                val v = Lit.variable(lit)
                                if (state.boolValues[v] != null) continue
                                if (!state.pinBool(v, !Lit.isPositive(lit), ant)) return@reifiedAuxTail false
                            }
                        }
                    }
                }
                true
            },
        )
    }

    private fun falseLowerBoundReason(state: PropagationState, auxAntecedent: Int, trueCount: Int): IntArray? {
        if (!state.needsBoolPinAntecedents) return null
        if (trueCount == 0) return intArrayOf(auxAntecedent)

        // The guard rules out reaching min. Equal literals are adjacent, and one premise covers all their occurrences.
        val reason = state.pbAntecedentBuf
        reason.clear()
        reason.add(auxAntecedent)
        var previous = Lit.NONE
        var remaining = trueCount
        for (lit in literals) {
            val variable = Lit.variable(lit)
            val value = state.boolValues[variable] ?: continue
            if (!Lit.evaluate(lit, value)) continue
            if (lit != previous && variable != auxBoolVar) reason.add(Lit.negate(lit))
            previous = lit
            if (--remaining == 0) break
        }
        return reason.toIntArray()
    }

    private fun directionalCardReason(
        state: PropagationState,
        auxAntecedent: Int,
        citeTrue: Boolean,
        limit: Int,
    ): IntArray? {
        val seen = state.pbAntecedentSeen
        val buf = state.pbAntecedentBuf
        seen.clear()
        buf.clear()
        if (auxAntecedent != Lit.NONE) buf.add(auxAntecedent)
        val extraVar = if (auxAntecedent != Lit.NONE) Lit.variable(auxAntecedent) else -1
        var cited = 0
        for (lit in literals) {
            val v = Lit.variable(lit)
            val b = state.boolValues[v] ?: continue
            if (Lit.evaluate(lit, b) != citeTrue) continue
            if (v != extraVar && seen.add(v)) buf.add(Lit.make(v, !b))
            if (++cited >= limit) break
        }
        return if (buf.isEmpty()) null else buf.toIntArray()
    }
}
