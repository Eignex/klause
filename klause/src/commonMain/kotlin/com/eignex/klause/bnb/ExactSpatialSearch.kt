package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing

// A region owns both the frontier slot and the relaxation. One node per turn leaves
// room for algebraic completion even when the relaxation cannot decide the region.
internal class ExactSpatialSearch private constructor(
    val adapter: SpatialBnbAdapter,
    private val worker: BnbEngine,
    private val stop: ExecutionControl,
) : AutoCloseable {
    fun advance(): BnbTerminal? = worker.runSlice(stop, Long.MAX_VALUE, 1L)

    override fun close() = runAll(worker::close, adapter::close)

    companion object {
        @Suppress("TooGenericExceptionCaught") // Preserve the opening failure if releasing the relaxation also fails.
        fun open(
            graph: SpatialExpressionGraph,
            config: SpatialBnbConfig,
            witnessChecker: SpatialWitnessChecker,
            arithmetic: TranscendentalArithmetic,
            stop: ExecutionControl,
        ): ExactSpatialSearch? {
            require(!config.numericalMode && config.satisfactionOnly)
            val adapter = SpatialBnbAdapter.open(
                graph, config, witnessChecker, exactArithmetic = arithmetic, stop = stop,
            ) ?: return null
            return try {
                val worker = BnbEngine(
                    adapter,
                    BnbConfig(
                        integralityTolerance = config.integralityTolerance,
                        boundPruningTolerance = 0.0,
                        tuning = config.tuning,
                    ),
                )
                ExactSpatialSearch(adapter, worker, stop)
            } catch (failure: Throwable) {
                failure.suppressing(adapter::close)
                throw failure
            }
        }
    }
}
