package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi

// The caller stopped an exact computation before it had an answer.
@InternalKlauseApi
abstract class ArithmeticInterrupted : RuntimeException()

// An exact computation met a value too large for its representation limits.
@InternalKlauseApi
abstract class ArithmeticResourceLimit : RuntimeException()
