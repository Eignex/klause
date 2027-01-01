package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.engine.LpComponentAdmission
import com.eignex.klause.lp.engine.LpComponentEditDecline
import com.eignex.klause.lp.engine.LpComponentShape
import com.eignex.klause.lp.engine.simplexWorkspaceWork
import com.eignex.klause.lp.lp

internal fun componentReuseMergeWork(): Long = simplexWorkspaceWork(0, 0)

// Component construction must fit a bounded fraction of the available worker horizon.
// A deadline alone supplies no deterministic grant for optional retained owners.
internal fun componentReuseFundingAvailable(
    allowance: Long?,
    horizon: Long? = null,
    deadlineBounded: Boolean = false,
    tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT,
): Boolean {
    val available = when {
        allowance == null -> horizon
        horizon == null -> allowance
        else -> minOf(allowance, horizon)
    }
    return if (available == null) !deadlineBounded else available / 4L >= tuning.maxComponentPreparationWork
}

internal fun componentReusePreparationWork(
    remaining: Long?,
    tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT,
): Long = minOf(tuning.maxComponentPreparationWork, remaining?.coerceAtLeast(1L) ?: tuning.maxComponentPreparationWork)

internal val LpEngine.numericalComponentAdmission: LpComponentAdmission
    get() = object : LpComponentAdmission {
        override val basisEntryLimit = 131_072L
        override val basisWorkLimit = 8_000_000L
        override val ownerMergeWork = componentReuseMergeWork()

        override fun inspect(columns: Int, rows: Int, entries: Int): Boolean {
            val outcome = componentReuseInspection(columns, rows, entries, boundingTuning) ?: return true
            sink.lp.observeComponentAdmission(outcome, 0, 0L)
            return false
        }

        override fun declinedEdit(reason: LpComponentEditDecline) {
            sink.lp.observeComponentAdmission("EDIT_${reason.name}", 0, 0L)
        }

        override fun accepts(shape: LpComponentShape): Boolean {
            val outcome = componentReuseAdmission(shape, boundingTuning)
            sink.lp.observeComponentAdmission(outcome, shape.blocks, shape.modeledBytes,
                if (outcome == "ADMITTED") basisEntryLimit else 0L)
            return outcome == "ADMITTED"
        }
    }

internal fun componentReuseInspection(
    columns: Int,
    rows: Int,
    entries: Int,
    tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT,
): String? = when {
    rows.toLong() * (columns.toLong() + rows + 1L) < tuning.minComponentCells -> "SMALL_MODEL"
    128L * (entries.toLong() + columns + rows + 2L) + 4L * rows > tuning.maxComponentBytes -> "STORAGE"
    else -> null
}

internal fun componentReuseAdmission(
    shape: LpComponentShape,
    tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT,
): String = when {
    shape.blocks !in 2..tuning.maxReuseComponents -> "COMPONENT_COUNT"
    shape.monolithicCells < tuning.minComponentCells -> "SMALL_MODEL"
    shape.modeledBytes > tuning.maxComponentBytes -> "STORAGE"
    shape.componentCells > shape.monolithicCells - shape.monolithicCells / 4L -> "DOMINANT_COMPONENT"
    else -> "ADMITTED"
}

internal class LpComponentGuidanceEvidence(private val tuning: LpBoundingTuning = LpBoundingTuning.DEFAULT) {
    private var points = 0
    private var refutations = 0
    private var enabled: Boolean? = null

    fun reset() {
        points = 0
        refutations = 0
        enabled = null
    }

    fun recordRefutation(hasIncumbent: Boolean) {
        if (!hasIncumbent && refutations < Int.MAX_VALUE) refutations++
    }

    fun permitsPoint(hasIncumbent: Boolean, optimal: Boolean, onDecision: (Int, Int, Boolean) -> Unit): Boolean {
        if (!hasIncumbent) {
            if (optimal && points < Int.MAX_VALUE) points++
            return false
        }
        return enabled ?: supportsGuidance().also { use ->
            enabled = use
            onDecision(points, refutations, use)
        }
    }

    // Before the first incumbent, distinguish workers that usually produce useful LP points
    // from those that mostly refute nodes. A small refutation lead can be sampling noise.
    private fun supportsGuidance(): Boolean {
        if (points == 0) return false
        val lead = refutations.toLong() - points
        val observations = points.toLong() + refutations
        val margin = tuning.componentRefutationMargin
        return lead <= 0L || lead * lead <= margin * margin * observations
    }
}
