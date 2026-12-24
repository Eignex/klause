package com.eignex.klause.localsearch.acceptance

/**
 * The acceptance axis of a local-search recipe: how a `SourceDrivenStrategy` selects one move from the
 * scored candidate pools, independently of its sources and scoring.
 *
 * Stochastic rules draw only from the noise-eligible pool and fall back to a deterministic best; the
 * score-only pool holds coordinated escapes that are never drawn by chance. Deterministic rules range over
 * both pools. Lower scores are better.
 */
sealed interface AcceptanceRule {

    /** A copy steered by the schedule's diversification-noise [level] in `[0, 1]`; noise-free rules return self. */
    fun steered(level: Double): AcceptanceRule = this

    /** Strict greedy descent: the minimum-scored move over both pools (ties broken uniformly). */
    data object Greedy : AcceptanceRule

    /**
     * Strict-improvement greedy: the minimum-scored move only when `score < 0`, else null so the engine
     * restarts instead of committing a worsening move.
     */
    data object GreedyDescent : AcceptanceRule

    /**
     * WalkSAT-style noisy greedy: with probability [noise] take a uniformly-random move from the noise
     * pool, otherwise the greedy best over both pools. B. Selman, H. Kautz, B. Cohen, "Noise strategies
     * for improving local search", AAAI 1994, https://mlanthology.org/aaai/1994/selman1994aaai-noise.
     */
    data class WalkSatNoise(
        /** Probability of taking a uniformly-random noise-pool move instead of the greedy best. */
        val noise: Double,
    ) : AcceptanceRule {
        init {
            require(noise in 0.0..1.0) { "noise ∈ [0, 1], got $noise" }
        }

        /** Adaptive-noise WalkSAT: the steered level *is* the noise probability. H. H. Hoos, "An adaptive
         *  noise mechanism for WalkSAT", AAAI 2002, https://www.cs.ubc.ca/~hoos/Publ/Hoos02c-err.pdf. */
        override fun steered(level: Double): AcceptanceRule = WalkSatNoise(level)
    }

    /**
     * probSAT roulette: sample the noise pool with weight `(eps + score + shift)^(-cb)`, where `shift`
     * keeps the base non-negative. A. Balint, U. Schöning, "Choosing probability
     * distributions for stochastic local search and the role of make versus break", SAT 2012,
     * https://doi.org/10.1007/978-3-642-31612-8_3.
     */
    data class ProbSat(
        /** Break exponent: higher sharpens the distribution toward the lowest-scored moves. */
        val cb: Double = 2.06,
        /** Additive smoothing keeping the roulette base positive. */
        val eps: Double = 1.0,
    ) : AcceptanceRule {
        init {
            require(cb >= 0.0) { "cb >= 0, got $cb" }
            require(eps > 0.0) { "eps > 0, got $eps" }
        }

        /** A higher level flattens the roulette toward uniform by scaling the break exponent down. */
        override fun steered(level: Double): AcceptanceRule = ProbSat(cb * (1.0 - level * 0.5), eps)
    }

    /**
     * Metropolis acceptance: sample the noise pool and take the first candidate with `delta <= 0` or
     * `rng < exp(-delta / temperature)`. The driver owns the cooling schedule. S. Kirkpatrick, C. D. Gelatt,
     * M. P. Vecchi, "Optimization by simulated annealing", Science 220, 1983,
     * https://doi.org/10.1126/science.220.4598.671.
     */
    data object Metropolis : AcceptanceRule
}
