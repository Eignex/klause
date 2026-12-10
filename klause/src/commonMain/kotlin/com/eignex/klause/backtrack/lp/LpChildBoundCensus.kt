package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.VarRef

internal class LpChildBoundCensus(private val observe: (String) -> Unit, private val maxAge: Long) {
    data class Split(val variable: VarRef, val lower: Long)

    enum class Outcome { OPEN, PROVED }

    class Frame(val split: Split, val startedAt: Long) {
        var lower: Outcome? = null
        var upper: Outcome? = null
        var direction: Boolean? = null
        var wouldReorder = false
        var committed = false
        var evaluatedBox = false
        var excludedByBox: Boolean? = null
        var evaluatedCurrentBox = false
        var excludedByCurrentBox: Boolean? = null
        var firstCommitted = false
        var attribution: LpChildBoxAttribution? = null
        var firstLinearCause: LpChildBoxAttribution.Cause? = null
        var incidentFirstOnly = false
    }

    private data class Sample(val split: Split, val startedAt: Long, val endedAt: Long, val openUp: Boolean?)

    private val samples = arrayOfNulls<Sample>(maxAge.toInt() + 1)

    fun clear() = samples.fill(null)

    fun open(variable: VarRef, lower: Long, stamp: Long): Frame {
        observe("CHILD_BOUND_PARENT")
        return Frame(Split(variable, lower), stamp)
    }

    fun ordinaryOrder(frame: Frame, up: Boolean) {
        observe("CHILD_BOUND_ORDER")
        frame.direction = up
        var newest: Sample? = null
        var preceding: Sample? = null
        for (sample in samples) {
            if (sample == null || sample.split != frame.split || sample.endedAt >= frame.startedAt ||
                frame.startedAt - sample.startedAt > maxAge
            ) continue
            if (newest == null || sample.endedAt > newest.endedAt) {
                preceding = newest
                newest = sample
            } else if (preceding == null || sample.endedAt > preceding.endedAt) {
                preceding = sample
            }
        }
        if (newest == null || preceding == null) return
        observe("CHILD_BOUND_TWO_PRIOR_PAIRS")
        val openUp = newest.openUp ?: return
        if (preceding.openUp != openUp || preceding.endedAt >= newest.startedAt) return
        observe("CHILD_BOUND_AGREEMENT")
        frame.wouldReorder = up != openUp
        if (frame.wouldReorder) observe("CHILD_BOUND_WOULD_REORDER")
    }

    fun commit(frame: Frame, up: Boolean) {
        if (frame.committed) return
        frame.committed = true
        frame.firstCommitted = frame.direction == up
        if (frame.wouldReorder && frame.direction == up) observe("CHILD_BOUND_WOULD_CHANGE_COMMIT")
        if (frame.excludedByBox == up && frame.direction == up) observe("CHILD_BOX_WOULD_CHANGE_COMMIT")
        if (frame.excludedByCurrentBox == up && frame.direction == up) observe("CURRENT_CHILD_BOX_WOULD_CHANGE_COMMIT")
    }

    fun forecast(frame: Frame, up: Boolean, firstPrunes: Boolean, secondPrunes: Boolean) {
        frame.evaluatedBox = true
        observe("CHILD_BOX_EVALUATED")
        frame.excludedByBox = if (firstPrunes == secondPrunes) null else if (firstPrunes) up else !up
        if (firstPrunes != secondPrunes) {
            observe(if (firstPrunes) "CHILD_BOX_EXCLUDES_FIRST" else "CHILD_BOX_EXCLUDES_SECOND")
        }
    }

    fun forecastAfterFixing(frame: Frame, up: Boolean, firstPrunes: Boolean, secondPrunes: Boolean) {
        frame.evaluatedCurrentBox = true
        observe("CURRENT_CHILD_BOX_EVALUATED")
        frame.excludedByCurrentBox = if (firstPrunes == secondPrunes) null else if (firstPrunes) up else !up
        if (firstPrunes != secondPrunes) {
            observe(if (firstPrunes) "CURRENT_CHILD_BOX_EXCLUDES_FIRST" else "CURRENT_CHILD_BOX_EXCLUDES_SECOND")
        }
    }

    fun incidentForecast(frame: Frame, forecast: Pair<Boolean, Boolean>) {
        observe("CHILD_INCIDENT_FORECAST_EVALUATED")
        val (first, second) = forecast
        frame.incidentFirstOnly = first && !second
        if (frame.incidentFirstOnly) observe("CHILD_INCIDENT_FORECAST_FIRST_ONLY")
    }

    fun finish(
        frame: Frame,
        up: Boolean,
        outcome: Outcome,
        stamp: Long,
        linearCause: () -> LpChildBoxAttribution.Cause? = { null },
    ) {
        if (stamp - frame.startedAt > maxAge) return
        if (up) {
            if (frame.upper != null) return
            frame.upper = outcome
        } else {
            if (frame.lower != null) return
            frame.lower = outcome
        }
        if (frame.firstCommitted && frame.direction == up) {
            frame.firstLinearCause = linearCause()
            frame.firstLinearCause?.let { observe("CHILD_BOX_ATTRIBUTION_FIRST_${it.name}") }
            frame.attribution = null
            if (frame.incidentFirstOnly && outcome == Outcome.OPEN) {
                observe("CHILD_INCIDENT_FORECAST_FIRST_OPEN")
            }
        }
        observe(if (outcome == Outcome.PROVED) "CHILD_BOUND_PROVED" else "CHILD_BOUND_OPEN")
        if (outcome == Outcome.PROVED) {
            observe(when {
                !frame.evaluatedBox -> "CHILD_BOX_PROVED_WITHOUT_FORECAST"
                frame.excludedByBox == up -> "CHILD_BOX_PROVED_AS_FORECAST"
                else -> "CHILD_BOX_PROVED_BEYOND_FORECAST"
            })
        } else if (frame.excludedByBox == up) {
            observe("CHILD_BOX_FORECAST_BUT_OPEN")
        }
        if (outcome == Outcome.PROVED) {
            observe(when {
                !frame.evaluatedCurrentBox -> "CURRENT_CHILD_BOX_PROVED_WITHOUT_FORECAST"
                frame.excludedByCurrentBox == up -> "CURRENT_CHILD_BOX_PROVED_AS_FORECAST"
                else -> "CURRENT_CHILD_BOX_PROVED_BEYOND_FORECAST"
            })
        } else if (frame.excludedByCurrentBox == up) {
            observe("CURRENT_CHILD_BOX_FORECAST_BUT_OPEN")
        }
        val lower = frame.lower ?: return
        val upper = frame.upper ?: return
        if ((if (frame.direction == true) lower else upper) == Outcome.OPEN) {
            frame.firstLinearCause?.let { observe("CHILD_BOX_ATTRIBUTION_OPEN_SIBLING_${it.name}") }
            if (frame.incidentFirstOnly && frame.firstLinearCause == LpChildBoxAttribution.Cause.COMBINED_TERMS) {
                observe("CHILD_INCIDENT_FORECAST_CONFIRMED_COMBINED")
            }
        }
        val openUp = if (lower == upper) null else upper == Outcome.OPEN
        samples[(stamp % samples.size).toInt()] = Sample(frame.split, frame.startedAt, stamp, openUp)
        observe(if (openUp == null) "CHILD_BOUND_EQUAL_PAIR" else "CHILD_BOUND_MIXED_PAIR")
    }
}
