package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.config.propertyKnob
import com.eignex.util.process.processProperty

// CLI-only `klause.*` env/property knobs that set defaults a flag then overrides. Each key derives from its
// property name via `propertyKnob`; read it with `processProperty`.
@InternalKlauseApi
object CliKnobs {
    val engine by propertyKnob()

    val portfolioArms by propertyKnob()

    val lp by propertyKnob()

    val debug by propertyKnob()
}

// `KLAUSE_LP` lets a packaged image ship a different LP default; null keeps the per-engine default.
@InternalKlauseApi
fun defaultLp(): String? = processProperty(CliKnobs.lp)
