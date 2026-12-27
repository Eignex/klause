package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.SpatialBnbAdapter
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.util.numbers.BigFraction

internal sealed interface PolynomialLpStep {
    data object Pending : PolynomialLpStep
    data object Unavailable : PolynomialLpStep
    data object Refuted : PolynomialLpStep
    class Proposal(val point: List<BigFraction>) : PolynomialLpStep
}

/** Cooperative exact spatial B&B pruner over [BnbEngine] + exact [SpatialBnbAdapter]. */
@Suppress("LongParameterList")
internal class PolynomialLpPruning(
    private val atoms: List<PolynomialAtom>,
    private val variables: Int,
    private val arithmetic: PolynomialArithmetic,
    private val work: QfNraWork,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    private val integerColumns: Set<Int> = emptySet(),
) : AutoCloseable {
    private var adapter: SpatialBnbAdapter? = null
    private var engine: BnbEngine? = null
    private var pendingProposal: List<BigFraction>? = null
    private var initialized = false
    private var closed = false
    private var lastQueries = 0L
    private var lastRefinements = 0L
    private var lastRefutations = 0L

    fun advance(allowance: Long): PolynomialLpStep = work.envelope(allowance, ::advanceAdmitted) ?: unavailable()

    fun centeredWitness(
        accepted: QfNraAssignment,
        allowance: Long,
        witnessCheck: (List<BigFraction>) -> QfNraAssignment?,
    ): QfNraAssignment {
        val current = adapter
        return try {
            work.envelope(allowance) {
                val centered = current?.currentExactMidpoint(variables)
                    ?: pendingProposal
                    ?: return@envelope accepted
                witnessCheck(centered) ?: accepted
            } ?: accepted
        } finally {
            close()
        }
    }

    @Suppress("ReturnCount")
    private fun advanceAdmitted(): PolynomialLpStep {
        check(!closed)
        if (!initialized) {
            initialized = true
            when (val built = buildExactPolynomialGraph(
                atoms, variables, arithmetic, integerColumns = integerColumns,
            )) {
                is ExactPolynomialGraphBuild.Infeasible -> {
                    work.envelopeRefutations++
                    close()
                    return PolynomialLpStep.Refuted
                }
                ExactPolynomialGraphBuild.Unsupported -> return unavailable()
                is ExactPolynomialGraphBuild.Ready -> {
                    val checker = SpatialWitnessChecker { _, exactPoint, _ ->
                        if (exactPoint != null && pendingProposal == null) {
                            pendingProposal = exactPoint.subList(0, variables)
                        }
                        SpatialWitnessOutcome.Rejected
                    }
                    val opened = SpatialBnbAdapter.open(
                        graph = built.graph,
                        config = SpatialBnbConfig(
                            numericalMode = false,
                            satisfactionOnly = true,
                            tuning = bnbTuning,
                            lpEngineTuning = lpEngineTuning,
                        ),
                        witnessChecker = checker,
                        solveContext = LpSolveContext.Production.copy(tuning = lpEngineTuning),
                        exactArithmetic = TranscendentalArithmetic(work),
                        stop = work,
                    ) ?: run {
                        if (work()) arithmetic.checkpoint()
                        return unavailable()
                    }
                    adapter = opened
                    engine = BnbEngine(opened, BnbConfig(boundPruningTolerance = 0.0, tuning = bnbTuning))
                }
            }
        }
        val currentAdapter = adapter ?: return unavailable()
        val currentEngine = engine ?: return unavailable()
        pendingProposal = null
        val terminal = currentEngine.runSlice(work, Long.MAX_VALUE, 1L)
        syncStats(currentAdapter)
        if (work()) arithmetic.checkpoint()
        if (terminal == BnbTerminal.Infeasible) {
            if (lastRefutations == 0L) {
                work.envelopeRefutations++
                lastRefutations = 1L
            }
            close()
            return PolynomialLpStep.Refuted
        }
        pendingProposal?.let { return PolynomialLpStep.Proposal(it) }
        return when (terminal) {
            null -> PolynomialLpStep.Pending
            else -> unavailable()
        }
    }

    private fun syncStats(current: SpatialBnbAdapter) {
        val qDelta = current.lpQueries - lastQueries
        if (qDelta > 0L) {
            work.envelopeQueries += qDelta
            lastQueries = current.lpQueries
        }
        val refCuts = current.tangentCutsAdded + current.initialEstimatorCutsAdded + current.fbbtConflicts
        val rDelta = refCuts - lastRefinements
        if (rDelta > 0L) {
            work.envelopeRefinements += rDelta
            lastRefinements = refCuts
        }
        val refTotal = current.lpRefutations + current.fbbtConflicts
        val fDelta = refTotal - lastRefutations
        if (fDelta > 0L) {
            work.envelopeRefutations += fDelta
            lastRefutations = refTotal
        }
    }

    private fun unavailable(): PolynomialLpStep {
        close()
        return PolynomialLpStep.Unavailable
    }

    override fun close() {
        adapter?.close()
        adapter = null
        engine = null
        closed = true
    }
}
