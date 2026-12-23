package com.eignex.klause.cli.mode

import com.eignex.klause.formats.smtlib.smtAlgebraicTerm
import com.eignex.klause.util.AlgebraicReal

internal fun smtAlgebraicValue(value: AlgebraicReal): String = smtAlgebraicTerm(value)
