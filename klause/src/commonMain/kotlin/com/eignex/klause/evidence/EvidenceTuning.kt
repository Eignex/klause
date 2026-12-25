package com.eignex.klause.evidence

// Every tuning constant of source proof verification, in one place so that each can be read against the others.

// Default proof traversal allowance: exceeding steps or recursion depth returns SourceEvidenceCheck.Unavailable.
internal const val DEFAULT_PROOF_MAX_STEPS: Int = 100_000
internal const val DEFAULT_PROOF_MAX_DEPTH: Int = 128

// Aggregate integer-row scope caps: scopes with more rows, wider support, or wider integer scalars return
// SourceEvidenceCheck.Rejected.
internal const val PROOF_MAX_INTEGER_ROWS: Int = 128
internal const val PROOF_MAX_INTEGER_ROW_SUPPORT: Int = 32
internal const val PROOF_MAX_INTEGER_ROW_BITS: Int = 4096

// Scalar bit-width ceiling for mixed-integer rounding derivations; wider scalars throw SourceRoundingLimit,
// which verification reports as SourceEvidenceCheck.Unavailable.
internal const val PROOF_MIR_MAX_SCALAR_BITS: Int = 4096
