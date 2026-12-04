package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class ExactCapacityClosureSearch(
    private val source: SourceProofContext,
    private val funding: SourceLpFunding,
    private val control: ExecutionControl,
    private val arithmetic: CapacityClosureArithmetic,
    private val checkWorking: (Sample, ExecutionControl) -> BigFraction?,
    private val checkMove: (Sample, Sample, ExecutionControl) -> BigFraction?,
    private val checkOriginal: (Sample, BigFraction, ExecutionControl) -> Boolean,
    private val observe: (String, Long) -> Unit,
) {
    data class Proof(val point: Sample, val value: BigFraction)

    fun checkDetachedRecourse(candidate: Sample, cutoff: BigFraction, allowRepair: Boolean): Proof? {
        val exact = represent(candidate) ?: return null
        val (point, value) = if (allowRepair) checkedCenter(exact) ?: return null
        else exact to (checkWorking(exact, control) ?: return null)
        observe("DetachedWorkingChecked", 1L)
        if (arithmetic.compare(value, cutoff) >= 0 || control()) return null
        if (!checkOriginal(point, value, control) || control()) {
            observe("DetachedOriginalRejected", 1L)
            return null
        }
        return Proof(point, value)
    }

    fun search(offered: Sample, cutoff: BigFraction, support: UnloadedCapacityClosures,
        onCenterUsed: () -> Unit,
    ): Proof? {
        val exact = represent(offered) ?: return null
        val center = checkedCenter(exact) ?: return null
        val anchor = center.first
        val centerValue = center.second
        if (!checkOriginal(anchor, centerValue, control) || control()) {
            observe("CenterOriginalRejected", 1L)
            return null
        }
        observe("CentersChecked", 1L)
        var proof: Proof? = null
        var usedCenter = false
        support.tryFrom(anchor, funding, control, arithmetic, observe) { candidate ->
            if (!usedCenter) {
                onCenterUsed()
                usedCenter = true
            }
            val value = checkMove(anchor, candidate, control)
            if (value == null || arithmetic.compare(value, centerValue) >= 0 ||
                arithmetic.compare(value, cutoff) >= 0 || control()
            ) {
                observe("CandidateWorkingDeclined", 1L)
                return@tryFrom false
            }
            if (!checkOriginal(candidate, value, control) || control()) {
                observe("CandidateOriginalRejected", 1L)
                return@tryFrom false
            }
            observe("CandidatesChecked", 1L)
            proof = Proof(candidate, value)
            true
        }
        return proof
    }

    private fun checkedCenter(exact: Sample): Pair<Sample, BigFraction>? {
        checkWorking(exact, control)?.let { return exact to it }
        val projected = projectCapacityCenterBounds(source, exact, funding, control, arithmetic, observe) ?: exact
        if (projected !== exact) checkWorking(projected, control)?.let { return projected to it }
        val borrowed = try {
            repairCapacityCenterEqualities(source, projected, funding, control, arithmetic, observe,
                borrowPairs = true)
        } catch (_: CapacityClosureArithmeticUnavailable) {
            null
        }
        val borrowedValue = borrowed?.let { checkWorking(it, control) }
        if (borrowed != null && borrowedValue != null) {
            observe("BorrowedCenterChecked", 1L)
            return borrowed to borrowedValue
        }
        observe("BorrowedCenterFallback", 1L)
        if (control()) return null
        val repaired = repairCapacityCenterEqualities(source, projected, funding, control, arithmetic, observe)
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
        val approx = DoubleArray(size)
        for (coordinate in 0 until size) {
            if (control()) return null
            control.charge(48L)
            val value = sample.approximateRealValue(coordinate)
            values += BigFraction.ofDouble(value) ?: return null
            approx[coordinate] = if (value == 0.0) 0.0 else value
        }
        return sample.copy(reals = approx, exactReals = values)
    }
}
