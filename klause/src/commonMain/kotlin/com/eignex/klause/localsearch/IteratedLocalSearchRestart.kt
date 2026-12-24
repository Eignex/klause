package com.eignex.klause.localsearch

import com.eignex.klause.solution.Sample
import kotlin.random.Random

/**
 * Iterated Local Search restart policy: restarts from a random member of a population of feasible anchors plus a
 * random perturbation, or fully at random while the population is empty. Lourenço, Martin and Stützle, "Iterated
 * Local Search", Handbook of Metaheuristics (2003), https://doi.org/10.1007/0-306-48056-5_11.
 *
 *  - [populationSize]: incumbents tracked; an accepted anchor replaces the worst.
 *  - [acceptance]: decides whether a feasible candidate joins, compared against the worst member.
 *  - [adaptivePerturbation]: raises [perturbationStrength] after [adaptiveStallThreshold] consecutive rejections,
 *    up to [maxPerturbationStrength], and lowers it on acceptance.
 */
class IteratedLocalSearchRestart(
    /** Steps without improvement before a restart. */
    val maxFlipsBeforeRestart: Int = 1_000,
    /** Initial perturbation strength. */
    val initialPerturbationStrength: Int = 5,
    val acceptance: AcceptanceCriterion = AcceptanceCriterion.Improving,
    val adaptivePerturbation: Boolean = true,
    val adaptiveStallThreshold: Int = 3,
    val maxPerturbationStrength: Int = 50,
    val populationSize: Int = 1,
    /** Probability per restart of building the anchor by crossover of two members; needs `populationSize >= 2`. */
    val crossoverRate: Double = 0.0,
    /** Kick applied from a feasible anchor. */
    val perturbationKind: PerturbationKind = PerturbationKind.Uniform,
) : RestartPolicy {

    init {
        require(populationSize >= 1) { "populationSize must be ≥ 1, got $populationSize" }
        require(crossoverRate in 0.0..1.0) { "crossoverRate must be in [0, 1], got $crossoverRate" }
    }

    // Ascending objective, index 0 best.
    private val population: MutableList<Incumbent> = ArrayList(populationSize)
    var perturbationStrength: Int = initialPerturbationStrength
        private set
    private var stallCount: Int = 0

    /** Read-only view of the population. */
    val incumbents: List<Incumbent> get() = population

    /** A feasible population anchor and its objective, without an optimality claim. */
    data class Incumbent(
        /** The incumbent assignment. */
        val sample: Sample,
        /** Its objective value. */
        val objective: Double,
    )

    override fun shouldRestart(stepsSinceLastRestart: Int): Boolean = stepsSinceLastRestart >= maxFlipsBeforeRestart

    /** Drops incumbents and adaptation state so a reused policy never indexes a stale sample against another
     *  problem. */
    override fun reset() {
        population.clear()
        stallCount = 0
        perturbationStrength = initialPerturbationStrength
    }

    override fun onLocalOptimum(state: LocalSearchState, sample: Sample, objective: Double) =
        retainAnchor(sample, objective)

    override fun onFeasibleStall(state: LocalSearchState, sample: Sample, objective: Double) =
        retainAnchor(sample, objective)

    private fun retainAnchor(sample: Sample, objective: Double) {
        val worstObjective = if (population.size < populationSize) {
            Double.POSITIVE_INFINITY
        } else {
            population.last().objective
        }
        if (population.isEmpty() || acceptance.accept(objective, worstObjective)) {
            insertSortedByObjective(Incumbent(sample, objective))
            while (population.size > populationSize) population.removeAt(population.size - 1)
            stallCount = 0
            if (adaptivePerturbation && perturbationStrength > initialPerturbationStrength) {
                perturbationStrength = (perturbationStrength - 1).coerceAtLeast(1)
            }
        } else {
            stallCount++
            if (adaptivePerturbation && stallCount >= adaptiveStallThreshold) {
                perturbationStrength = (perturbationStrength + 1).coerceAtMost(maxPerturbationStrength)
                stallCount = 0
            }
        }
    }

    override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
        // Crossover itself diversifies, so it skips perturbation.
        if (population.size >= 2 && state.rng.nextDouble() < crossoverRate) {
            val (parentA, parentB) = pickTwoDistinct(state.rng)
            applyChild(state, crossover(state, parentA.sample, parentB.sample, state.rng))
            return
        }
        val anchor = pickAnchor(state) ?: bestSoFar
        if (anchor == null) {
            state.restart()
        } else {
            anchorAndPerturb(state, anchor, perturbationStrength, perturbationKind)
        }
    }

    private fun pickAnchor(state: LocalSearchState): Sample? {
        if (population.isEmpty()) return null
        return population[state.rng.nextInt(population.size)].sample
    }

    private fun pickTwoDistinct(rng: Random): Pair<Incumbent, Incumbent> {
        val i = rng.nextInt(population.size)
        var j = rng.nextInt(population.size - 1)
        if (j >= i) j++
        return population[i] to population[j]
    }

    private fun crossover(state: LocalSearchState, a: Sample, b: Sample, rng: Random): Sample {
        val bools = BooleanArray(state.problem.numBoolVars) { pickBool(a, b, it, rng) }
        val ints = LongArray(state.problem.numIntVars) { pickLong(a, b, it, rng) }
        val reals = DoubleArray(inheritedReals(state)) { pickReal(state, a, b, it) }
        return Sample(bools, ints, reals)
    }

    // A walk that leaves continuous columns to its completion inherits none and draws nothing for them.
    private fun inheritedReals(state: LocalSearchState): Int =
        if (state.scoredGuide == null) 0 else state.problem.numRealVars

    private fun pickReal(state: LocalSearchState, a: Sample, b: Sample, i: Int): Double {
        val (first, second) = if (state.rng.nextDouble() < 0.5) a to b else b to a
        return when {
            i < first.numRealVars -> first.approximateRealValue(i)
            i < second.numRealVars -> second.approximateRealValue(i)
            else -> state.startingReal(i)
        }
    }

    // Incumbents captured at different arities can differ in length, so a short parent falls back to the other.
    private fun pickBool(a: Sample, b: Sample, i: Int, rng: Random): Boolean {
        val preferA = rng.nextDouble() < 0.5
        return when {
            preferA && i < a.numBoolVars -> a.boolValue(i)
            !preferA && i < b.numBoolVars -> b.boolValue(i)
            i < a.numBoolVars -> a.boolValue(i)
            i < b.numBoolVars -> b.boolValue(i)
            else -> false
        }
    }

    private fun pickLong(a: Sample, b: Sample, i: Int, rng: Random): Long {
        val preferA = rng.nextDouble() < 0.5
        return when {
            preferA && i < a.numIntVars -> a.intValue(i)
            !preferA && i < b.numIntVars -> b.intValue(i)
            i < a.numIntVars -> a.intValue(i)
            i < b.numIntVars -> b.intValue(i)
            else -> 0L
        }
    }

    private fun applyChild(state: LocalSearchState, child: Sample) {
        val problem = state.problem
        for (b in 0 until problem.numBoolVars) state.assignment.setBool(b, child.boolValue(b))
        for (i in 0 until problem.numIntVars) state.assignment.setInt(i, child.intValue(i))
        if (state.scoredGuide != null) state.seedReals(child)
        state.resetStepCounters()
        state.recompute()
    }

    private fun insertSortedByObjective(item: Incumbent) {
        var idx = 0
        while (idx < population.size && population[idx].objective <= item.objective) idx++
        population.add(idx, item)
    }
}
