package com.eignex.klause.theory.qflra

import com.eignex.util.collections.IntHashSet

internal class SmtSourceRecheckCensus {
    var boundNanos = 0L
    var boundChecks = 0
    var acceptedBounds = 0
    var selectionNanos = 0L
    var rowsNanos = 0L
    var activityNanos = 0L
    var rowVisits = 0L
    private var fixedPositive = 0L
    private var fixedPositiveNanos = 0L
    private var fixedNegative = 0L
    private var fixedNegativeNanos = 0L
    private var dependsOnBooleans = 0L
    private var dependsOnBooleansNanos = 0L
    private val negativeRows = IntHashSet()
    private var reported = false

    fun recordComparison(row: Int, truth: Boolean, hasBooleanTerms: Boolean, elapsed: Long) {
        when {
            hasBooleanTerms -> {
                dependsOnBooleans++
                dependsOnBooleansNanos += elapsed
            }
            truth -> {
                fixedPositive++
                fixedPositiveNanos += elapsed
            }
            else -> {
                fixedNegative++
                fixedNegativeNanos += elapsed
                negativeRows.add(row)
            }
        }
    }

    fun report() {
        if (reported || boundChecks == 0) return
        reported = true
        println("; SOURCE_RECHECK_CENSUS boundChecks=$boundChecks acceptedBounds=$acceptedBounds " +
            "visits=$rowVisits fixedPositive=$fixedPositive fixedNegative=$fixedNegative " +
            "booleanTerms=$dependsOnBooleans distinctNegativeRows=${negativeRows.size} " +
            "boundNs=$boundNanos selectNs=$selectionNanos rowsNs=$rowsNanos activityNs=$activityNanos " +
            "fixedPositiveNs=$fixedPositiveNanos fixedNegativeNs=$fixedNegativeNanos " +
            "booleanTermsNs=$dependsOnBooleansNanos")
    }
}
