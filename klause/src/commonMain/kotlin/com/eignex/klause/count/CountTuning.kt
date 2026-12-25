package com.eignex.klause.count

// Every tuning constant of counting and sampling, in one place so that each can be read against the others.

// Decisions of one cell. An interrupted cell returns undecided (confidence 0 in ApproxMC, rejected cell in UniGen).
internal const val CELL_DECISION_BUDGET: Long = 500_000L

// Draws in a row that find no usable cell before UniGen throws SamplingStoppedException(NoUsableCell).
internal const val UNIGEN_MAX_CONSECUTIVE_REJECTS: Int = 64
