package com.eignex.klause.theory.transcendental

import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult

internal interface TranscendentalPolynomialCompletion : AutoCloseable {
    fun advance(): TranscendentalCheckResult?
}

internal fun polynomialCompletion(
    query: QfNraQuery,
    certify: (QfNraAssignment) -> TranscendentalWitness?,
): TranscendentalPolynomialCompletion = object : TranscendentalPolynomialCompletion {
    override fun advance(): TranscendentalCheckResult? = when (val exact = query.next()) {
        null -> null
        is QfNraResult.Unsatisfiable -> TranscendentalCheckResult.Refuted
        is QfNraResult.Unknown -> TranscendentalCheckResult.Unknown
        is QfNraResult.Satisfiable -> certify(exact.assignment)?.let(TranscendentalCheckResult::Witness)
            ?: TranscendentalCheckResult.Unknown
    }

    override fun close() = query.close()
}
