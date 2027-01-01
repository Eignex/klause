package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of witness validation that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `ValidationMargins.kt`.

// Visits between cancellation polls: of a source point check and of a recession check.
@InternalKlauseApi
const val SOURCE_POINT_POLL_BATCH: Int = 64

@InternalKlauseApi
const val RECESSION_POLL_BATCH: Int = 64

// Widest dyadic exponent, in bits, evaluated by repeated square roots; wider or non-dyadic exponents fall back to
// the rational-power function table.
@InternalKlauseApi
const val SHORT_EXPONENT_BITS: Int = 6

// Starting series term count for transcendental source enclosure refinement; doubles until decided or caller stop.
@InternalKlauseApi
const val SOURCE_ENCLOSURE_INITIAL_TERMS: Int = 16

// Starting series term count for exact logarithm witness validation; doubles until decided or caller stop.
@InternalKlauseApi
const val LOGARITHM_VALIDATION_INITIAL_TERMS: Int = 18

// Starting series term count for exact circular-function witness validation; doubles until decided or caller stop.
@InternalKlauseApi
const val CIRCULAR_VALIDATION_INITIAL_TERMS: Int = 16

// Starting series term count for exact rational-power logarithm comparison; doubles until decided or caller stop.
@InternalKlauseApi
const val RATIONAL_POWER_INITIAL_TERMS: Int = 8

// Maximum bit length kept for an exact rational value during outward-enclosure checking when exact literals are off;
// exceeding drops the exact companion and continues with the outward binary64 box.
@InternalKlauseApi
const val ENCLOSED_EXACT_MAX_BITS: Int = 4096

// Maximum integer exponent magnitude evaluated by exact rational squaring during outward-enclosure checking when
// exact literals are off; exceeding falls back to the outward numerical function table.
@InternalKlauseApi
const val ENCLOSED_EXACT_MAX_POWER_EXPONENT: Int = 1024

// Bit-width threshold matching `POLYNOMIAL_CHECKPOINT_BITS` (`ENCLOSED_EXACT_MAX_BITS`) above which sparse defining
// polynomial evaluation charges work before allocating the rational power; exceeding cancellation stops with null.
internal const val SPARSE_ROOT_CHECKPOINT_BITS: Long = ENCLOSED_EXACT_MAX_BITS.toLong()
