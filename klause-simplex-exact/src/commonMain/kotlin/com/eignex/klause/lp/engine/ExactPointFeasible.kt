package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.lcm

@InternalKlauseApi
fun exactPointWitness(
    model: LpModel,
    primal: DoubleArray,
    observer: LpCertificationObserver? = null,
    scans: LpScanCount = LpScanCount(model),
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): ExactLpWitness? {
    val point = if (primal.size == model.n && primal.all { it.isFinite() } && model.finiteExactInput()) {
        val direct = primal.map { checkNotNull(BigFraction.ofDouble(it)) }
        scans.scan(exactBits(direct))
        checkedLpWitness(model, direct) ?: run {
            var common = BIG_ONE
            val limit = bigIntOf(tuning.reconstructionMaxDenominator)
            val candidate = primal.map { value ->
                val part = reconstructRational(
                    value,
                    maxDenominator = tuning.reconstructionMaxDenominator,
                    maxTerms = tuning.reconstructionMaxTerms,
                ) ?: return@run null
                val denominator = bigIntOf(part.denominator)
                common = common.lcm(denominator)
                if (common > limit) return@run null
                part.fraction()
            }
            scans.scan(exactBits(candidate))
            checkedLpWitness(model, candidate)
        }
    } else {
        null
    }
    observer?.observe(LpCertifier.EXACT_POINT, point != null, scans.cost())
    return point
}
