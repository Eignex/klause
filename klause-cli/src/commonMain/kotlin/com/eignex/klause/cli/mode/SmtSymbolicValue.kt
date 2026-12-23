package com.eignex.klause.cli.mode

import com.eignex.klause.formats.smtlib.smtSymbolicTerm
import com.eignex.klause.util.ExactRealValue

internal fun smtSymbolicValue(value: ExactRealValue): String = smtSymbolicTerm(value)
