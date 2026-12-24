package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Problem
import com.eignex.klause.result.TerminationReason

internal sealed interface ExactRealCertificationOutcome {
    class Certified(val problem: Problem) : ExactRealCertificationOutcome
    data object InvalidDomain : ExactRealCertificationOutcome
    class Declined(val reason: TerminationReason, val detail: String? = null) : ExactRealCertificationOutcome
}
