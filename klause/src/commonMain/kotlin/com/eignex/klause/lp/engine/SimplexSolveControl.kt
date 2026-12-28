package com.eignex.klause.lp.engine

import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.pollStop

internal class SimplexSolveControl(
    private val iterationLimit: Int,
    private val workLimit: Long,
    token: ExecutionControl,
    private val restartLimit: Int = 0,
) {
    val work = LpWork()
    var floatAllowance: LpFloatAllowance? = null
    var retainFundingStop = false
    var stopToken = token
        set(value) {
            field = value
            stopAccounting = value.accounting
            stopAdmission = value.admission
        }
    private var stopAccounting: WorkMeter? = token.accounting
    private var stopAdmission: ArithmeticWorkSource? = token.admission
    private var chargedOps = 0L
    private var pricingPollOps = 0L

    val cancellation: ExecutionControl = cancelledWhen({ stopToken.deadline() },
        { stopToken.workScheduled },
        { stopToken.stopPolling }) {
        chargeWork()
        stopToken()
    }

    val maxIterations: Long
        get() {
            val configured = floatAllowance?.iterations ?: iterationLimit
            return if (configured > 0) configured.toLong() else Long.MAX_VALUE
        }

    val maxRestarts: Int
        get() {
            val configured = floatAllowance?.restarts ?: restartLimit
            return if (configured > 0) configured else Int.MAX_VALUE
        }

    val effectiveWorkLimit: Long get() = floatAllowance?.work ?: workLimit

    fun chargeWork() {
        val ops = work.ops
        if (ops > chargedOps) stopAccounting?.charge(ops - chargedOps)
        chargedOps = ops
    }

    fun resetWork() {
        chargeWork()
        work.reset()
        chargedOps = 0L
        pricingPollOps = 0L
    }

    fun pricingResourceStopped(): Boolean {
        chargeWork()
        val ops = work.ops
        val units = (ops - pricingPollOps).coerceIn(1L, Int.MAX_VALUE.toLong()).toInt()
        pricingPollOps = ops
        return stopAdmission?.exhausted == true || stopToken.pollStop(units) || workExhausted()
    }

    fun workExhausted(): Boolean = effectiveWorkLimit > 0L && work.ops >= effectiveWorkLimit

    fun iterationsRemain(progress: SolveProgress): Boolean = retainFundingStop || progress.iterations < maxIterations

    fun restartsExhausted(progress: SolveProgress): Boolean = progress.restarts >= maxRestarts
}

// Recovery may replace factors or headings, but it remains part of one logical solve. Keeping these
// counters in one carrier prevents a restart from buying a fresh termination or anti-cycling budget.
internal class SolveProgress(
    var dualIterations: Int = 0,
    var primalIterations: Int = 0,
    var primalDegenerate: Int = 0,
    var dualStallPressure: Int = 0,
    var dualEpochSteps: Long = 0L,
    var dualEscalations: Int = 0,
    var restarts: Int = 0,
    var dualNumericalRecoveryTried: Boolean = false,
    var optimalResidualRecoveryTried: Boolean = false,
    var dualCarriedPricingUsed: Boolean = false,
    var primalBlandActive: Boolean = false,
) {
    val iterations: Long get() = dualIterations.toLong() + primalIterations
}
