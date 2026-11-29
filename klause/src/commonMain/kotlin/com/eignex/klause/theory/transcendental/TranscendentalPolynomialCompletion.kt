package com.eignex.klause.theory.transcendental

import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult

internal class TranscendentalPolynomialCompletion(
    private val query: QfNraQuery,
    private val certify: (QfNraAssignment) -> TranscendentalWitness?,
) : AutoCloseable {
    fun advance(): TranscendentalCheckResult? = when (val exact = query.next()) {
        null -> null
        is QfNraResult.Unsatisfiable -> TranscendentalCheckResult.Refuted
        is QfNraResult.Unknown -> TranscendentalCheckResult.Unknown
        is QfNraResult.Satisfiable -> certify(exact.assignment)?.let(TranscendentalCheckResult::Witness)
            ?: TranscendentalCheckResult.Unknown
    }

    override fun close() = query.close()
}
