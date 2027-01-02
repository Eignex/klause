package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.solver.theory.PolynomialTheoryResource
import com.eignex.klause.solver.theory.PolynomialTheoryStats
import com.eignex.klause.theory.qfnra.PolynomialTheoryInvocation
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex

internal class PolynomialInvocationScope(
    private val service: PolynomialTheoryService,
    private val params: PolynomialTheoryParams,
    concurrent: Boolean = true,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    private val native = QuadraticNativeScope(params, concurrent)
    private val lock = Mutex()
    private var decline: PolynomialTheoryResource? = null
    val resource: PolynomialTheoryResource? get() = lock.withLock { decline }
    val stats: PolynomialTheoryStats get() = native.polynomialStats
    val stopped: Boolean get() = native.stopped
    val cancellation: ExecutionControl get() = native.polynomial

    fun workerCancellation(slot: PortfolioWorkerSlot): ExecutionControl =
        native.worker(slot.index, params.maximumWork?.let(slot::nativeAllowance)).polynomial or slot.cancellation

    fun worker(slot: PortfolioWorkerSlot): PolynomialTheoryInvocation {
        val limit = params.maximumWork?.let(slot::nativeAllowance)
        val scope = native.worker(slot.index, limit)
        val stop = scope.polynomial or slot.cancellation
        val invocation = service.invocation(QfNraParams(
            stop, maximumWork = null,
            polynomialLimits = params.polynomialLimits,
            bnbTuning = tuning.bnb,
            lpEngineTuning = tuning.lpEngine,
        ))
        slot.own(AutoCloseable {
            scope.observe(invocation.stats)
            invocation.lastUnknown?.resource?.let { limited ->
                scope.decline(limited)
                lock.withLock { if (decline == null) decline = scope.resource }
            }
            invocation.close()
        })
        return invocation
    }
}
