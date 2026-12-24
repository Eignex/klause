package com.eignex.klause.lp.optimization

import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertEquals

internal fun SourceProofContext.assertAccepts(evidence: SourceEvidence) =
    assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(withLinearAuthority()).verify(evidence))

internal fun exactRow(rhs: Long, vararg coefficients: Pair<Int, Long>, strict: Boolean = false) =
    ExactRationalInequality(
        IntArray(coefficients.size) { coefficients[it].first },
        coefficients.map { (_, value) -> BigFraction.ofLong(value) },
        BigFraction.ofLong(rhs),
        strict,
    )
