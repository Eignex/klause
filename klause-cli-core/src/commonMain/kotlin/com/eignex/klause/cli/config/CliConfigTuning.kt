package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the CLI configuration, in one place so that each can be read against the others.

// Deterministic work cap for optional open-bound proof routing when no tighter presolve-work-limit is set.
// Exceeding declines optional bound proofs and leaves required source admission under the invocation stop.
@InternalKlauseApi
const val ROUTING_WORK_LIMIT: Long = 200_000_000L

// Source options.
internal const val MAX_SEMANTIC_DECIMAL_SCALE: Long = 10000L
