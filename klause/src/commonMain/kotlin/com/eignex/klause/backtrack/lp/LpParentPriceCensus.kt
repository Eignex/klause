package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl

internal class LpParentPriceCensus(private val emit: (String) -> Unit) {
    private class Certificates(
        val relaxation: LpRelaxation,
        val primary: FloatDeductionCertificate,
        val half: FloatDeductionCertificate?,
    )

    private class Decision(val variable: VarRef, val first: SearchDecision, val up: Boolean, val sign: Int?)
    private class Observation(val sign: Int, val visit: Long, val box: Long)

    private var reference: LpRelaxation? = null
    private var current: Certificates? = null
    private var decision: Decision? = null
    private var cutoff = Double.NaN
    private var visit = 0L
    private val previous = HashMap<VarRef, Observation>()

    fun beginNode(bound: Double) {
        if (bound != cutoff) clear()
        cutoff = bound
        visit++
        retirePoint()
    }

    fun retirePoint() {
        current = null
        decision = null
    }

    fun clear() {
        reference = null
        previous.clear()
        retirePoint()
    }

    fun record(relaxation: LpRelaxation, primary: FloatDeductionCertificate, half: FloatDeductionCertificate?) {
        if (!cutoff.isFinite() || relaxation.model.exactState == null || !primary.belongsTo(relaxation.model)) return
        if (reference?.let { !sameScope(it, relaxation) } == true) clear()
        reference = relaxation
        current = Certificates(relaxation, primary, half?.takeIf { it.belongsTo(relaxation.model) })
        report("PARENT")
    }

    fun observe(variable: VarRef, value: Double, alternatives: List<SearchDecision>, owns: (LpModel) -> Boolean) {
        decision = null
        val parent = current ?: return
        val model = parent.relaxation.model
        if (alternatives.size != 2 || value !in TOLERANCE..(1.0 - TOLERANCE) || !owns(model)) return
        val first = alternatives[0]
        val up = side(variable, first) ?: return
        if (side(variable, alternatives[1]) != !up) return
        val columns = if (variable is VarRef.Bool) parent.relaxation.boolColOf else parent.relaxation.intColOf
        val column = columns.getOrElse(variable.varId) { -1 }
        if (!isUnitColumn(model, column)) return
        val primary = parent.primary.reducedCostSign(column)
        val half = parent.half?.reducedCostSign(column)
        val sign = primary.takeIf { it != 0 && it == half }
        report("ELIGIBLE_SPLIT")
        val disposition = when {
            primary == 0 -> "PRIMARY_ZERO"
            half == null -> "HALF_UNAVAILABLE"
            half == 0 -> "HALF_ZERO"
            half != primary -> "DISAGREE"
            else -> "AGREE"
        }
        report(disposition)
        decision = Decision(variable, first, up, sign)
    }

    fun commit(charged: SearchDecision, cancelled: ExecutionControl, owns: (LpModel) -> Boolean) {
        val observed = decision ?: return
        decision = null
        val model = current?.relaxation?.model ?: return
        if (observed.first !== charged || cancelled() || !owns(model)) return
        report("ORDINARY_CHARGED")
        val sign = observed.sign
        if (sign == null) {
            previous.remove(observed.variable)
            return
        }
        report("AGREED_CHARGED")
        val box = boxFingerprint(model)
        val earlier = previous[observed.variable]
        if (earlier != null && (earlier.visit == visit || earlier.box == box)) {
            if (earlier.sign != sign) previous.remove(observed.variable)
            return
        }
        previous[observed.variable] = Observation(sign, visit, box)
        if (earlier == null || earlier.sign != sign || visit - earlier.visit > MAX_AGE) return
        report("STABLE_CHARGED")
        val preferUp = sign < 0
        if (observed.up == preferUp) return
        report("OPPOSITE_CHARGED")
        val variable = observed.variable
        val key = if (variable is VarRef.Bool) "B" else "I"
        val side = if (preferUp) "UP" else "DOWN"
        report("OPPOSITE_$key${variable.varId}_0_$side")
    }

    private fun sameScope(old: LpRelaxation, next: LpRelaxation): Boolean {
        val a = old.model.exactState ?: return false
        val b = next.model.exactState ?: return false
        return a.baseModel === b.baseModel && a.rows === b.rows &&
            a.objectiveRevision == b.objectiveRevision && old.objectiveConstant == next.objectiveConstant &&
            old.colVarId.contentEquals(next.colVarId) && old.colIsBool.contentEquals(next.colIsBool)
    }

    private fun side(variable: VarRef, decision: SearchDecision): Boolean? = when (decision) {
        is SearchDecision.IntAtMost -> false.takeIf { variable == VarRef.IntVar(decision.variable) && decision.upper == 0L }
        is SearchDecision.IntAtLeast -> true.takeIf { variable == VarRef.IntVar(decision.variable) && decision.lower == 1L }
        is SearchDecision.Bool -> (decision.literal and 1 == 0).takeIf { variable == VarRef.Bool(decision.literal ushr 1) }
        else -> null
    }

    private fun isUnitColumn(model: LpModel, column: Int): Boolean {
        if (column !in 0 until model.n || !model.hasFiniteLower(column) || !model.hasFiniteUpper(column) ||
            model.probeClampedLo[column] || model.probeClampedHi[column]
        ) return false
        val shift = model.loShiftD(column)
        return shift + model.lowerD(column) == 0.0 && shift + model.upperD(column) == 1.0
    }

    // A collision can only withhold evidence. Restoring a box does not create another observation.
    private fun boxFingerprint(model: LpModel): Long {
        var hash = 0L
        for (i in 0 until model.n) {
            val shift = model.loShiftD(i)
            val lower = if (model.hasFiniteLower(i)) boundBits(shift + model.lowerD(i)) else Long.MIN_VALUE
            val upper = if (model.hasFiniteUpper(i)) boundBits(shift + model.upperD(i)) else Long.MAX_VALUE
            hash = (hash.rotateLeft(21) xor lower) * HASH_PRIME
            hash = (hash.rotateLeft(21) xor upper) * HASH_PRIME
        }
        return hash
    }

    private fun boundBits(value: Double): Long = if (value == 0.0) 0L else value.toBits()

    private fun report(event: String) = emit("FINITE_PARENT_PRICE_CENSUS_$event")

    private companion object {
        const val TOLERANCE = 1e-6
        const val MAX_AGE = 256L
        const val HASH_PRIME = 1099511628211L
    }
}
