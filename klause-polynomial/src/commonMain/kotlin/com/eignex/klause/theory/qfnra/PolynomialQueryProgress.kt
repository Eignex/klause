package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
data class PolynomialQueryProgress(
    var snapshots: Long = 0,
    var rootWork: Long = 0,
    var searchWork: Long = 0,
    var searchRestarts: Long = 0,
    var rootFinishedWork: Long? = null,
    var partialChecks: Long = 0,
    var partialConflicts: Long = 0,
) {
    fun committed(reduction: PolynomialFormulaReduction, work: Long) {
        snapshots++
        if (reduction.finished) rootFinishedWork = work
    }
}
