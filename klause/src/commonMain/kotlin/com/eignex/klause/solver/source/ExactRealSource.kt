package com.eignex.klause.solver.source

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.RealDomainInvalid
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.ir.*
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.util.ExecutionControl

internal fun certifyExactRealEqualities(
    problem: Problem,
    stop: ExecutionControl,
): ExactRealCertificationOutcome {
    var hasUncertified = false
    for (factor in problem.factors) {
        if (factor is ExactRealEquality && !factor.value.certified) {
            hasUncertified = true
            break
        }
    }
    if (!hasUncertified) return ExactRealCertificationOutcome.Certified(problem)
    if (stop()) return ExactRealCertificationOutcome.Declined(exactRealStopReason(stop))
    val arithmetic = ExactRealArithmetic(
        TranscendentalArithmetic(stop),
        AlgebraicArithmetic(PolynomialArithmetic(stop)),
    )
    return try {
        val certifiedFactors = Array<Factor>(problem.factors.size) { index ->
            val factor = problem.factors[index]
            if (factor is ExactRealEquality && !factor.value.certified) {
                ExactRealEquality(factor.id, arithmetic.certify(factor.value))
            } else factor
        }
        ExactRealCertificationOutcome.Certified(problem.withFactors(certifiedFactors))
    } catch (_: RealDomainInvalid) {
        ExactRealCertificationOutcome.InvalidDomain
    } catch (_: RealCertificationUnavailable) {
        ExactRealCertificationOutcome.Declined(
            if (stop()) exactRealStopReason(stop) else TerminationReason.Unsupported,
            "exact real function domain could not be certified",
        )
    } catch (_: PolynomialInterrupted) {
        ExactRealCertificationOutcome.Declined(exactRealStopReason(stop))
    } catch (_: TranscendentalInterrupted) {
        ExactRealCertificationOutcome.Declined(exactRealStopReason(stop))
    } catch (_: PolynomialResourceLimit) {
        ExactRealCertificationOutcome.Declined(
            TerminationReason.RepresentationDeclined,
            "exact real polynomial representation limit exceeded",
        )
    } catch (_: TranscendentalResourceLimit) {
        ExactRealCertificationOutcome.Declined(
            TerminationReason.RepresentationDeclined,
            "exact real analytic representation limit exceeded",
        )
    }
}

private fun exactRealStopReason(stop: ExecutionControl): TerminationReason {
    val deadline = stop.deadline()
    return if (deadline != null && deadline.hasPassedNow()) TerminationReason.Timeout else TerminationReason.Cancelled
}

internal fun prepareExactRealSource(request: SourceSetupRequest,
    stop: ExecutionControl): SourceProblemRoute {
    if (request.operation != ExecutionOperation.SATISFY && request.operation != ExecutionOperation.OPTIMIZE) {
        return request.declined(TerminationReason.Unsupported)
    }
    val source = request.source.problem
    val functions = source.exactRealProblem(TranscendentalFormula.Constant(true)).withFactors(source)
    return prepareNativeSource(request, AttachedSourceFormula.Functions(functions), stop)
}

private fun Problem.exactRealProblem(formula: TranscendentalFormula) = TranscendentalProblem(
    formula,
    (0 until numIntVars).associate { "ints.$it" to it },
    (0 until numRealVars).associate { "reals.$it" to (numIntVars + it) },
    (0 until numBoolVars).associate { "bools.$it" to it },
    semantics = semantics,
)
