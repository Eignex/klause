package com.eignex.klause.lp.engine

internal class LogicalComplementObservation(rows: Int) {
    private val scheduled = Seats(rows)
    private val early = Seats(rows)
    private var ordinaryBuilds = 0
    private var initialBases = 0
    private var unobservedChanges = 0
    private var scheduledDepartures = 0
    private var scheduledCoinciding = 0
    private var earlyBuilds = 0
    private var earlyCoinciding = 0
    private var firstScheduleDepartureAge = -1
    private var minimumDepartureAge = Int.MAX_VALUE
    private var maximumDepartureAge = 0
    private var maximumBoundedUnits = 0
    private var entriesWithBoundedUnits = 0
    private var pivotCount = 0
    private var pivotCountWithoutEpoch = 0
    private var scheduledCoreRows = 0L
    private var earlyCoreRows = 0L
    private var minimumUnits = Int.MAX_VALUE
    private var maximumUnits = 0

    fun begin(headings: IntArray, structuralColumns: Int, eligible: BooleanArray, hasBasis: Boolean) {
        if (!hasBasis) {
            if (scheduled.valid) unobservedChanges++
            invalidate()
            return
        }
        if (!scheduled.valid) {
            initialBases++
            install(headings, structuralColumns, eligible)
        } else if (!scheduled.agreesWith(headings) || !early.agreesWith(headings)) {
            unobservedChanges++
            install(headings, structuralColumns, eligible)
        }
        val bounded = scheduled.boundedUnits(structuralColumns, eligible)
        if (bounded > 0) entriesWithBoundedUnits++
        maximumBoundedUnits = maxOf(maximumBoundedUnits, bounded)
    }

    fun rebuilt(headings: IntArray, structuralColumns: Int, eligible: BooleanArray, succeeded: Boolean) {
        if (succeeded) {
            ordinaryBuilds++
            install(headings, structuralColumns, eligible)
        } else invalidate()
    }

    fun pivot(
        slot: Int,
        leaving: Int,
        headings: IntArray,
        structuralColumns: Int,
        eligible: BooleanArray,
        updateAge: Int,
        naturalRebuild: Boolean,
    ) {
        if (!scheduled.valid) {
            pivotCountWithoutEpoch++
            return
        }
        pivotCount++
        scheduledCoreRows += headings.size - scheduled.count
        earlyCoreRows += headings.size - early.count
        if (scheduled.depart(slot, leaving)) {
            scheduledDepartures++
            if (naturalRebuild) scheduledCoinciding++
            if (firstScheduleDepartureAge < 0) {
                firstScheduleDepartureAge = updateAge
                minimumDepartureAge = minOf(minimumDepartureAge, updateAge)
                maximumDepartureAge = maxOf(maximumDepartureAge, updateAge)
            }
        }
        if (!early.depart(slot, leaving)) return
        if (naturalRebuild) {
            earlyCoinciding++
        } else {
            earlyBuilds++
            early.install(headings, structuralColumns, eligible)
        }
    }

    private fun install(headings: IntArray, structuralColumns: Int, eligible: BooleanArray) {
        scheduled.install(headings, structuralColumns, eligible)
        early.install(headings, structuralColumns, eligible)
        firstScheduleDepartureAge = -1
        minimumUnits = minOf(minimumUnits, scheduled.count)
        maximumUnits = maxOf(maximumUnits, scheduled.count)
    }

    private fun invalidate() {
        scheduled.valid = false
        early.valid = false
    }

    fun emit(query: Int) {
        println(
            "LP_LOGICAL_COMPLEMENT query=$query initialBases=$initialBases ordinaryBuilds=$ordinaryBuilds" +
                " unobservedChanges=$unobservedChanges scheduledDepartures=$scheduledDepartures" +
                " scheduledCoinciding=$scheduledCoinciding earlyBuilds=$earlyBuilds earlyCoinciding=$earlyCoinciding" +
                " firstDepartureMinimumAge=${if (minimumDepartureAge == Int.MAX_VALUE) 0 else minimumDepartureAge}" +
                " firstDepartureMaximumAge=$maximumDepartureAge maximumBoundedUnits=$maximumBoundedUnits" +
                " entriesWithBoundedUnits=$entriesWithBoundedUnits pivotCount=$pivotCount" +
                " pivotCountWithoutEpoch=$pivotCountWithoutEpoch scheduledCoreRows=$scheduledCoreRows" +
                " earlyCoreRows=$earlyCoreRows minimumUnits=${if (minimumUnits == Int.MAX_VALUE) 0 else minimumUnits}" +
                " maximumUnits=$maximumUnits",
        )
    }

    private class Seats(rows: Int) {
        private val column = IntArray(rows)
        var valid = false
        var count = 0
            private set

        fun install(headings: IntArray, structuralColumns: Int, eligible: BooleanArray) {
            count = 0
            for (slot in headings.indices) {
                val heading = headings[slot]
                val row = heading - structuralColumns
                val selected = row in eligible.indices && eligible[row]
                column[slot] = if (selected) heading else -1
                if (selected) count++
            }
            valid = true
        }

        fun agreesWith(headings: IntArray): Boolean =
            column.indices.all { column[it] < 0 || column[it] == headings[it] }

        fun boundedUnits(structuralColumns: Int, eligible: BooleanArray): Int =
            column.count { it >= 0 && !eligible[it - structuralColumns] }

        fun depart(slot: Int, leaving: Int): Boolean {
            if (column[slot] != leaving) return false
            column[slot] = -1
            count--
            return true
        }
    }
}
