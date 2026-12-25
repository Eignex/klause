package com.eignex.klause.arithmetic

// The caller stopped an exact computation before it had an answer.
internal abstract class ArithmeticInterrupted : RuntimeException()

// An exact computation met a value too large for its representation limits.
internal abstract class ArithmeticResourceLimit : RuntimeException()
