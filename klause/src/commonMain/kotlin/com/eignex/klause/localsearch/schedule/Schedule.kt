package com.eignex.klause.localsearch.schedule

/** Temperature schedule for simulated annealing. Stateful; never share one across concurrent searches. */
interface Schedule : AdaptivePolicy {
    /** Current temperature; always strictly positive. */
    val temperature: Double

    /** Advance one annealing step. */
    fun step()
}

/** Temperature state that starts at [initialTemperature] and never falls below [minTemperature]. */
abstract class AbstractSchedule(protected val initialTemperature: Double, protected val minTemperature: Double) :
    Schedule {
    init {
        require(initialTemperature > 0.0) {
            "initialTemperature must be positive, got $initialTemperature"
        }
        require(minTemperature > 0.0) { "minTemperature must be positive, got $minTemperature" }
        require(minTemperature <= initialTemperature) {
            "minTemperature ($minTemperature) must be ≤ initialTemperature ($initialTemperature)"
        }
    }

    final override var temperature: Double = initialTemperature
        protected set

    /** Set the temperature, raised to [minTemperature] when below it. */
    protected fun updateTemperature(value: Double) {
        temperature = value.coerceAtLeast(minTemperature)
    }

    override fun observe(round: RoundLog) = Unit

    override fun reset() {
        temperature = initialTemperature
    }
}

/**
 * Geometric cooling: every [step] multiplies the temperature by [coolingRate] (in `(0, 1]`),
 * floored at the schedule's minimum. With `coolingRate == 1.0` the temperature is constant.
 */
class Geometric(initialTemperature: Double = 1.0, val coolingRate: Double = 0.999, minTemperature: Double = 1e-3) :
    AbstractSchedule(initialTemperature, minTemperature) {
    init {
        require(coolingRate in 0.0..1.0) { "coolingRate must be in (0, 1], got $coolingRate" }
    }

    override fun step() {
        updateTemperature(temperature * coolingRate)
    }
}
