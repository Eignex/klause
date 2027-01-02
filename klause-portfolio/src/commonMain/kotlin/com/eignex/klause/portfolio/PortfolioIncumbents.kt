package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.numeric.ceilingDouble
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class PortfolioIncumbents<V>(
    val valueOf: (MinimizeResult.WithSample) -> V?,
    val improves: (V, V) -> Boolean,
    val approximateValue: (V) -> Double,
    val gain: (V, V) -> Double,
    private val upperBound: (V) -> Double = approximateValue,
) {
    val exchange = IncumbentExchange<Sample, V>(improves)

    fun isImproving(value: V): Boolean = exchange.current()?.let { improves(value, it.objective) } ?: true

    // Finite worker cutoffs and public results use doubles; neither projection orders the exchange.
    fun bound(): Double = bound(exchange.current())

    fun bound(snapshot: VerifiedIncumbent<Sample, V>?): Double =
        snapshot?.let { upperBound(it.objective) } ?: Double.POSITIVE_INFINITY

    fun projected(
        snapshot: VerifiedIncumbent<Sample, V>? = exchange.current(),
    ): VerifiedIncumbent<Sample, Double>? = snapshot?.let {
        VerifiedIncumbent(it.assignment, approximateValue(it.objective), it.version)
    }

    @InternalKlauseApi
    companion object {
        fun exact(objective: LinearObjective): PortfolioIncumbents<BigFraction> = exact(objective::evaluateExact)

        fun exact(evaluate: (Sample) -> BigFraction?): PortfolioIncumbents<BigFraction> = PortfolioIncumbents(
            valueOf = { evaluate(it.sample) },
            improves = { candidate, standing -> candidate < standing },
            approximateValue = { it.toDouble() },
            gain = { standing, candidate -> (standing - candidate).toDouble() },
            upperBound = { it.ceilingDouble() },
        )

        fun floating(): PortfolioIncumbents<Double> = PortfolioIncumbents(
            valueOf = { it.objective.takeIf(Double::isFinite) },
            improves = { candidate, standing -> candidate < standing },
            approximateValue = { it },
            gain = { standing, candidate -> standing - candidate },
        )
    }
}
