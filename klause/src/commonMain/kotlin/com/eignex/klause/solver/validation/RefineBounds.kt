package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval

// Encloses a value with twice the series terms per round until `decided` accepts the interval. The last interval,
// `fallback` before there is one, when the terms or the arithmetic run out, and null when stopped. A round whose
// `enclose` has no bounds yet is skipped.
internal inline fun refineBounds(
    stop: ExecutionControl,
    initialTerms: Int,
    fallback: RationalInterval? = null,
    decided: (RationalInterval) -> Boolean,
    enclose: (TranscendentalArithmetic, Int) -> RationalEnclosure?,
): RationalInterval? {
    val arithmetic = TranscendentalArithmetic(stop)
    var last = fallback
    return try {
        var terms = initialTerms
        while (terms <= ExactRealArithmetic.MAX_ENCLOSURE_TERMS) {
            val enclosed = enclose(arithmetic, terms)
            if (enclosed != null) {
                val interval = RationalInterval(enclosed.lower, enclosed.upper)
                last = interval
                if (decided(interval)) return interval
            }
            terms *= 2
        }
        last
    } catch (_: TranscendentalInterrupted) {
        null
    } catch (_: TranscendentalResourceLimit) {
        last
    }
}
