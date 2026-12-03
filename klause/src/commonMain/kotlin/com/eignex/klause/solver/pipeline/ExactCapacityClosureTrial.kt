package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class ExactCapacityClosureTrial(
    private val source: SourceProofContext,
    private val funding: SourceLpFunding,
    private val control: ExecutionControl,
    private val checkWorking: (Sample, ExecutionControl) -> BigFraction?,
    private val checkOriginal: (Sample, BigFraction, ExecutionControl) -> Boolean,
    private val observe: (String, Long) -> Unit,
) {
    data class Proof(val centerValue: BigFraction, val point: Sample, val value: BigFraction, val column: Int)

    fun search(offered: Sample, cutoff: BigFraction, onCenterChecked: () -> Unit): Proof? {
        val exact = represent(offered) ?: return null
        val center = checkedCenter(exact) ?: return null
        val anchor = center.first
        val centerValue = center.second
        if (!checkOriginal(anchor, centerValue, control) || control()) {
            observe("CenterOriginalRejected", 1L)
            return null
        }
        observe("CentersChecked", 1L)
        onCenterChecked()
        var proof: Proof? = null
        tryUnloadedCapacityClosure(source, anchor, funding, control, observe) { candidate, column ->
            val value = checkWorking(candidate, control)
            if (value == null || value >= centerValue || value >= cutoff || control()) {
                observe("CandidateWorkingDeclined", 1L)
                return@tryUnloadedCapacityClosure false
            }
            if (!checkOriginal(candidate, value, control) || control()) {
                observe("CandidateOriginalRejected", 1L)
                return@tryUnloadedCapacityClosure false
            }
            observe("CandidatesChecked", 1L)
            proof = Proof(centerValue, candidate, value, column)
            true
        }
        return proof
    }

    private fun checkedCenter(exact: Sample): Pair<Sample, BigFraction>? {
        checkWorking(exact, control)?.let { return exact to it }
        val projected = projectCapacityCenterBounds(source, exact, funding, control, observe) ?: exact
        if (projected !== exact) checkWorking(projected, control)?.let { return projected to it }
        val repaired = repairCapacityCenterEqualities(source, projected, funding, control, observe)
        val value = repaired?.let { checkWorking(it, control) }
        if (value == null) {
            observe("CenterWorkingDeclined", 1L)
            return null
        }
        return requireNotNull(repaired) to value
    }

    private fun represent(sample: Sample): Sample? {
        if (sample.exactReals != null) return sample
        val size = sample.numRealVars
        if (sample.algebraicReals != null || sample.symbolicReals != null || control() ||
            !funding.reserveAllocation(256L + 512L * size)
        ) return null
        val values = ArrayList<BigFraction>(size)
        for (coordinate in 0 until size) {
            if (control()) return null
            control.charge(48L)
            values += BigFraction.ofDouble(sample.approximateRealValue(coordinate)) ?: return null
        }
        return sample.copy(exactReals = values)
    }
}
