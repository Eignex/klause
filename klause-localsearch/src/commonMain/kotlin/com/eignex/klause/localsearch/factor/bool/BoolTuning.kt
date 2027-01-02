package com.eignex.klause.localsearch.factor.bool

// Every tuning constant of the Boolean factors, in one place so that each can be read against the others.

// Longest clause whose literals are scanned instead of indexed by variable; longer clauses build an index map.
internal const val CLAUSE_LINEAR_SCAN_LIMIT: Int = 4

// Pairs of a true and a false literal that one structured proposal flips together; larger sets are sampled or cut off
// for that call.
internal const val BOOL_PAIR_PROPOSAL_CAP: Int = 32
