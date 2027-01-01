package com.eignex.klause.theory.smt

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigInt

// States `dividend = divisor * quotient + remainder` with `0 <= remainder < |divisor|`.
@InternalKlauseApi
class SmtDivision(val dividend: SmtTerm, val divisor: BigInt, val quotient: SmtTerm, val remainder: SmtTerm)
