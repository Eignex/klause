package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.util.numeric.lowerBoundDouble

@InternalKlauseApi
interface LpCertificationObserver : LpSolveObserver {
    fun observeBasisVerification(metrics: ExactBasisMetrics) {}
    fun observeContinuation(metrics: ExactContinuationMetrics) {}
}

// Certifiers compute and report their own observations whatever the policy accepts.
@InternalKlauseApi
fun interface LpCertificationPolicy {
    fun accepts(certifier: LpCertifier, successful: Boolean): Boolean
}

@InternalKlauseApi
object ProductionLpCertificationPolicy : LpCertificationPolicy {
    override fun accepts(certifier: LpCertifier, successful: Boolean): Boolean = successful
}

@InternalKlauseApi
fun <T : Any> LpCertificationPolicy.acceptNullable(certifier: LpCertifier, candidate: T?): T? {
    val successful = candidate != null
    val accepted = accepts(certifier, successful)
    return if (successful && accepted) candidate else null
}

@InternalKlauseApi
fun LpCertificationPolicy.acceptBoolean(certifier: LpCertifier, candidate: Boolean): Boolean {
    val accepted = accepts(certifier, candidate)
    return candidate && accepted
}

@InternalKlauseApi
fun certifiedTightObjectiveLowerBound(
    model: LpModel,
    y: DoubleArray,
    observer: LpCertificationObserver?,
    policy: LpCertificationPolicy,
): Double? = policy.tighterLowerBound(model, y, observer) { observation ->
    model.exactObjectiveLowerBoundCeil(y, observation)?.let(::lowerBoundAsDouble)
}

@InternalKlauseApi
fun certifiedTightObjectiveLowerBound(
    model: LpModel,
    y: DoubleArray,
    certificate: IntegerCertificate?,
    observer: LpCertificationObserver?,
    policy: LpCertificationPolicy,
): Double? = policy.tighterLowerBound(model, y, observer) { observation ->
    certificate?.takeIf { it.belongsTo(model, observation) && model.hasIntegralObjective() }
        ?.objectiveBoundCeil(0L)?.let(::lowerBoundAsDouble)
}

@InternalKlauseApi
fun certifiedTightObjectiveLowerBound(
    model: LpModel,
    y: DoubleArray,
    certificate: LpDeductionCertificate?,
    observer: LpCertificationObserver?,
    policy: LpCertificationPolicy,
): Double? = policy.tighterLowerBound(model, y, observer) { observation ->
    certificate?.takeIf { it.belongsTo(model, observation) }?.let {
        if (model.hasIntegralObjective()) {
            it.objectiveBoundCeil(0L)?.let(::lowerBoundAsDouble)
        } else {
            it.exactObjectiveBound().lowerBoundDouble()
        }
    }
}

// The two bounds may lose different information, so neither replaces the other.
private inline fun LpCertificationPolicy.tighterLowerBound(
    model: LpModel,
    y: DoubleArray,
    observer: LpCertificationObserver?,
    exactBound: (LpCertificationObserver?) -> Double?,
): Double? = observeLpClaim(LpClaim.BOUND, observer) { observation ->
    val safe = acceptNullable(LpCertifier.SAFE_OBJECTIVE, safeObjectiveLowerBound(model, y, observation))
    val exact = acceptNullable(LpCertifier.INTEGER, exactBound(observation))
    when {
        safe == null -> exact
        exact == null -> safe
        else -> maxOf(safe, exact)
    }
}

@InternalKlauseApi
fun LpModel.certifiedTightVariableBound(
    result: FloatLpResult,
    maximize: Boolean,
    observer: LpCertificationObserver?,
    policy: LpCertificationPolicy,
): Long? {
    return observeLpClaim(LpClaim.BOUND, observer) { observation ->
        val safe = policy.acceptNullable(
            LpCertifier.SAFE_OBJECTIVE,
            safeVariableBound(result, maximize, observation),
        )
        val exact = policy.acceptNullable(
            LpCertifier.INTEGER,
            exactVariableBound(result, maximize, observation),
        )
        return@observeLpClaim when {
            safe == null -> exact
            exact == null -> safe
            maximize -> minOf(safe, exact)
            else -> maxOf(safe, exact)
        }
    }
}
