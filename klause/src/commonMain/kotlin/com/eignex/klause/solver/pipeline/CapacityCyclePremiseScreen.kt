package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class CapacityCyclePremiseScreen private constructor(
    private val anchor: Sample,
    private val rows: List<SourceInequality>,
    private val incidents: Map<SourceCoordinate, List<Incident>>,
    private val arithmetic: CapacityClosureArithmetic,
    private val control: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private data class Incident(val row: Int, val coefficient: BigFraction)
    private val exact = requireNotNull(anchor.exactReals)
    private val slack = arrayOfNulls<BigFraction>(rows.size)

    fun rejects(integers: Map<Int, Int>, reals: Map<Int, BigFraction>, objective: SourceCoordinate,
        objectiveDelta: BigFraction): Boolean {
        arithmetic.reserve(192L)
        val drifts = linkedMapOf<Int, BigFraction>()
        fun add(coordinate: SourceCoordinate, delta: BigFraction) {
            for ((row, coefficient) in incidents[coordinate].orEmpty()) {
                if (control()) return
                control.charge(4L)
                val value = arithmetic.multiply(coefficient, delta)
                if (row !in drifts) arithmetic.reserve(96L)
                drifts[row] = arithmetic.add(drifts[row] ?: BigFraction.ZERO, value)
            }
        }
        for ((id, delta) in integers) {
            add(SourceCoordinate(SourceCoordinate.Kind.Integer, id), BigFraction.ofLong(delta.toLong()))
        }
        for ((id, delta) in reals) add(SourceCoordinate(SourceCoordinate.Kind.Real, id), delta)
        add(objective, objectiveDelta)
        for ((index, drift) in drifts) {
            if (control()) return false
            if (drift.signum() <= 0) continue
            val row = rows[index]
            val retained = slack[index] ?: checkedSlack(row)?.also {
                slack[index] = it
                observe("CycleSlackRows", 1L)
            } ?: return false
            val comparison = arithmetic.compare(drift, retained)
            if (comparison > 0 || (comparison == 0 && row.strict)) return true
        }
        return false
    }

    private fun checkedSlack(row: SourceInequality): BigFraction? {
        var activity = BigFraction.ZERO
        val completed = row.forEachCoefficient { coordinate, coefficient ->
            if (control()) return@forEachCoefficient false
            control.charge(2L)
            val value = when (coordinate.kind) {
                SourceCoordinate.Kind.Real -> exact[coordinate.id]
                SourceCoordinate.Kind.Integer -> BigFraction.of(anchor.exactIntValue(coordinate.id), BIG_ONE)
                SourceCoordinate.Kind.Boolean -> if (anchor.boolValue(coordinate.id)) BigFraction.ONE
                else BigFraction.ZERO
            }
            activity = arithmetic.add(activity, arithmetic.multiply(value, coefficient))
            true
        }
        return if (completed) arithmetic.subtract(row.rhs, activity) else null
    }

    companion object {
        fun capture(source: SourceProofContext, anchor: Sample, arithmetic: CapacityClosureArithmetic,
            control: ExecutionControl, observe: (String, Long) -> Unit): CapacityCyclePremiseScreen? {
            if (anchor.exactReals == null) return null
            arithmetic.reserve(256L + 24L * source.premiseCount)
            val rows = mutableListOf<SourceInequality>()
            val incidents = linkedMapOf<SourceCoordinate, MutableList<Incident>>()
            val complete = source.allPremises { _, premise ->
                if (control()) return@allPremises false
                control.charge(4L)
                if (premise.guardCount != 0 || premise.integerPinCount != 0) return@allPremises true
                val row = rows.size
                rows += premise.inequality
                premise.inequality.forEachCoefficient { key, coefficient ->
                    control.charge(4L)
                    arithmetic.reserve(64L)
                    incidents.getOrPut(key, ::mutableListOf).add(Incident(row, coefficient))
                    !control()
                }
            }
            if (!complete || control()) return null
            observe("CycleIndexedRows", rows.size.toLong())
            return CapacityCyclePremiseScreen(anchor, rows, incidents, arithmetic, control, observe)
        }
    }
}
