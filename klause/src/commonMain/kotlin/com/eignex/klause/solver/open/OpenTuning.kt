package com.eignex.klause.solver.open

// Every tuning constant of open-model binding and publication, in one place so that each can be read against the
// others.

// Polls one publication may spend narrowing its algebraic values; unsettled coordinates publish their enclosure
// midpoint and are listed in undeterminedReals without changing the exact values or verdict.
internal const val PUBLICATION_NARROWING_POLLS: Int = 1 shl 16

// Distinct Boolean variables in one linear row beyond which linearAuthorityContext returns null (avoids 2^k guard
// enumeration; matches ProblemSourceEvidence).
internal const val LINEAR_AUTHORITY_MAX_ROW_BOOLEANS: Int = 8
