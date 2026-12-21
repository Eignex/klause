package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.factor.bool.internals.pbFalseFormAntecedents
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.arrays.binarySearchInt

internal class ReifiedCardinalityPropagator(
    private val auxBoolVar: Int,
    private val distinct: IntArray,
    private val weights: LongConstList,
    private val count: Int,
    private val min: Int,
    private val max: Int,
    val boolVars: IntArray,
    val intVars: IntArray,
) : Propagator {

    internal fun wakesOnBoolPin(state: PropagationState, variable: Int): Boolean {
        if (max != count || variable == auxBoolVar) return true
        state.work++
        if (state.boolValues[auxBoolVar] != false) return true
        // A false guard on a lower bound requires an at-most count. Only a true term can tighten it.
        state.work++
        val value = state.boolValues[variable] ?: return true
        state.work++
        return distinct.binarySearchInt(Lit.make(variable, value)) >= 0
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val auxVal = state.boolValues[auxBoolVar]
        val auxLit = auxVal?.let { Lit.make(auxBoolVar, !it) } ?: Lit.NONE
        if (auxVal == true) {
            var trueCount = 0L
            var falseCount = 0L
            for (i in distinct.indices) {
                val lit = distinct[i]
                val b = state.boolValues[Lit.variable(lit)] ?: continue
                val w = weights.at(i)
                if (Lit.evaluate(lit, b)) trueCount += w else falseCount += w
            }
            val reason = when {
                trueCount > max.toLong() -> directionalCardReason(state, auxLit, citeTrue = true, limit =
                    max.toLong() + 1L)
                count.toLong() - falseCount < min.toLong() ->
                    directionalCardReason(state, auxLit, citeTrue = false, limit = count.toLong() - min.toLong() + 1L)
                else -> null
            }
            if (reason != null) return reason
        }
        return pbFalseFormAntecedents(state, distinct, excludeVar = -1, extraLit = auxLit)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        var trueCount = 0L
        var falseCount = 0L
        for (i in distinct.indices) {
            val lit = distinct[i]
            val v = Lit.variable(lit)
            val b = state.boolValues[v] ?: continue
            val w = weights.at(i)
            if (Lit.evaluate(lit, b)) trueCount += w else falseCount += w
        }
        val unassigned = count.toLong() - trueCount - falseCount
        val minPossible = trueCount
        val maxPossible = trueCount + unassigned

        val definitelyIn = minPossible >= min.toLong() && maxPossible <= max.toLong()
        val definitelyOut = maxPossible < min.toLong() || minPossible > max.toLong()
        return state.reifiedAuxTail(
            auxBoolVar,
            alwaysHolds = definitelyIn,
            neverHolds = definitelyOut,
            pinAntecedent = { pbFalseFormAntecedents(state, distinct, excludeVar = auxBoolVar, extraLit = Lit.NONE) },
            propagateTrue = { a -> propagateWhenTrue(state, a, trueCount, falseCount, unassigned, maxPossible) },
            propagateFalse = { a -> propagateWhenFalse(state, a, trueCount, unassigned) },
        )
    }

    private fun propagateWhenTrue(
        state: PropagationState,
        auxAntecedent: Int,
        trueCount: Long,
        falseCount: Long,
        unassigned: Long,
        maxPossible: Long,
    ): Boolean {
        if (unassigned == 0L) return true
        val upperSlack = max.toLong() - trueCount
        val lowerSlack = maxPossible - min.toLong()
        if (upperSlack == 0L) {
            val ant = if (state.booleanReasons.storesAntecedents) {
                directionalCardReason(state, auxAntecedent, citeTrue = true, limit = max.toLong())
            } else null
            return pinAllUnassigned(state, pinTrue = false, ant)
        }
        if (lowerSlack == 0L) {
            val ant = if (state.booleanReasons.storesAntecedents) {
                directionalCardReason(state, auxAntecedent, citeTrue = false, limit = falseCount)
            } else null
            return pinAllUnassigned(state, pinTrue = true, ant)
        }
        if (distinct.size == count) return true
        return propagateWeightedWhenTrue(state, auxAntecedent, upperSlack, lowerSlack)
    }

    private fun propagateWeightedWhenTrue(
        state: PropagationState,
        auxAntecedent: Int,
        upperSlack: Long,
        lowerSlack: Long,
    ): Boolean {
        for (i in distinct.indices) {
            val lit = distinct[i]
            val v = Lit.variable(lit)
            if (state.boolValues[v] != null) continue
            val w = weights.at(i)
            if (w > upperSlack) {
                val ant = if (state.booleanReasons.storesAntecedents) {
                    directionalCardReason(state, auxAntecedent, citeTrue = true, limit = max.toLong() - w + 1L)
                } else null
                if (!state.pinBool(v, !Lit.isPositive(lit), ant)) return false
            } else if (w > lowerSlack) {
                val ant = if (state.booleanReasons.storesAntecedents) {
                    directionalCardReason(
                        state, auxAntecedent, citeTrue = false, limit = count.toLong() - min.toLong() - w + 1L,
                    )
                } else null
                if (!state.pinBool(v, Lit.isPositive(lit), ant)) return false
            }
        }
        return true
    }

    private fun propagateWhenFalse(
        state: PropagationState,
        auxAntecedent: Int,
        trueCount: Long,
        unassigned: Long,
    ): Boolean {
        if (unassigned == 0L) return true
        val downBranchFeasible = trueCount < min.toLong()
        val upBranchFeasible = trueCount + unassigned > max.toLong()
        return when {
            !downBranchFeasible && upBranchFeasible ->
                propagateFalseUpper(state, auxAntecedent, trueCount, unassigned)
            !upBranchFeasible && downBranchFeasible ->
                propagateFalseLower(state, auxAntecedent, trueCount)
            else -> true
        }
    }

    private fun propagateFalseUpper(
        state: PropagationState,
        auxAntecedent: Int,
        trueCount: Long,
        unassigned: Long,
    ): Boolean {
        val need = max.toLong() - trueCount + 1L
        if (need == unassigned) {
            val ant = pbFalseFormAntecedents(state, distinct, excludeVar = -1, extraLit = auxAntecedent)
            return pinAllUnassigned(state, pinTrue = true, ant)
        }
        if (distinct.size == count) return true
        var sharedAnt: IntArray? = null
        var computedAnt = false
        for (i in distinct.indices) {
            val lit = distinct[i]
            val v = Lit.variable(lit)
            if (state.boolValues[v] != null) continue
            if (unassigned - weights.at(i) < need) {
                if (!computedAnt) {
                    sharedAnt = pbFalseFormAntecedents(state, distinct, excludeVar = -1, extraLit = auxAntecedent)
                    computedAnt = true
                }
                if (!state.pinBool(v, Lit.isPositive(lit), sharedAnt)) return false
            }
        }
        return true
    }

    private fun propagateFalseLower(
        state: PropagationState,
        auxAntecedent: Int,
        trueCount: Long,
    ): Boolean {
        val cap = min.toLong() - trueCount - 1L
        if (cap == 0L) {
            val ant = if (max == count) {
                falseLowerBoundReason(state, auxAntecedent, trueCount)
            } else pbFalseFormAntecedents(state, distinct, excludeVar = -1, extraLit = auxAntecedent)
            return pinAllUnassigned(state, pinTrue = false, ant)
        }
        if (distinct.size == count) return true
        for (i in distinct.indices) {
            val lit = distinct[i]
            val v = Lit.variable(lit)
            if (state.boolValues[v] != null) continue
            val w = weights.at(i)
            if (w > cap) {
                val ant = if (max == count) {
                    falseLowerBoundReason(state, auxAntecedent, min.toLong() - w)
                } else pbFalseFormAntecedents(state, distinct, excludeVar = -1, extraLit = auxAntecedent)
                if (!state.pinBool(v, !Lit.isPositive(lit), ant)) return false
            }
        }
        return true
    }

    private fun pinAllUnassigned(state: PropagationState, pinTrue: Boolean, ant: IntArray?): Boolean {
        for (lit in distinct) {
            val v = Lit.variable(lit)
            if (state.boolValues[v] != null) continue
            val value = if (pinTrue) Lit.isPositive(lit) else !Lit.isPositive(lit)
            if (!state.pinBool(v, value, ant)) return false
        }
        return true
    }

    private fun falseLowerBoundReason(state: PropagationState, auxAntecedent: Int, requiredWeight: Long): IntArray? {
        if (!state.booleanReasons.storesAntecedents) return null
        if (requiredWeight <= 0L) return intArrayOf(auxAntecedent)

        val reason = state.pbAntecedentBuf
        reason.clear()
        reason.add(auxAntecedent)
        var remaining = requiredWeight
        for (i in distinct.indices) {
            val lit = distinct[i]
            val variable = Lit.variable(lit)
            val value = state.boolValues[variable] ?: continue
            if (!Lit.evaluate(lit, value)) continue
            if (variable != auxBoolVar) reason.add(Lit.negate(lit))
            remaining -= weights.at(i)
            if (remaining <= 0L) break
        }
        return reason.toIntArray()
    }

    private fun directionalCardReason(
        state: PropagationState,
        auxAntecedent: Int,
        citeTrue: Boolean,
        limit: Long,
    ): IntArray? {
        val seen = state.pbAntecedentSeen
        val buf = state.pbAntecedentBuf
        seen.clear()
        buf.clear()
        if (auxAntecedent != Lit.NONE) buf.add(auxAntecedent)
        if (limit <= 0L) return if (buf.isEmpty()) null else buf.toIntArray()
        val extraVar = if (auxAntecedent != Lit.NONE) Lit.variable(auxAntecedent) else -1
        var cited = 0L
        for (i in distinct.indices) {
            val lit = distinct[i]
            val v = Lit.variable(lit)
            val b = state.boolValues[v] ?: continue
            if (Lit.evaluate(lit, b) != citeTrue) continue
            if (v != extraVar && seen.add(v)) buf.add(Lit.make(v, !b))
            cited += weights.at(i)
            if (cited >= limit) break
        }
        return if (buf.isEmpty()) null else buf.toIntArray()
    }
}
