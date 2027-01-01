package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi

// The destroy and repair bandits already vary operators within one arm, so cross-arm ALNS diversity comes
// from the destroy-size band.
@InternalKlauseApi
data class AlnsProfile(
    val label: String,
    val minDestroyFraction: Double,
    val maxDestroyFraction: Double,
) {
    @InternalKlauseApi
    companion object {
        val Default: AlnsProfile = AlnsProfile("balanced", 0.10, 0.40)
        private val Intensify = AlnsProfile("intensify", 0.10, 0.25)
        private val Diversify = AlnsProfile("diversify", 0.30, 0.60)

        // Small neighbourhoods take two of every four slots.
        val Curated: List<AlnsProfile> = listOf(Default, Intensify, Diversify, Intensify)
    }
}
