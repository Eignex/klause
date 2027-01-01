package com.eignex.klause.cli.stats

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
data class CliRoutingStats(val outcome: String, val elapsedMs: Long)
