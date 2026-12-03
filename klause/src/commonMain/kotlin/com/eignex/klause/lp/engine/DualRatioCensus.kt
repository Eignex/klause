package com.eignex.klause.lp.engine

internal class DualRatioCensus {
    var rowNanos = 0L
    var eligibilityNanos = 0L
    var enteringNanos = 0L
    private var sortNanos = 0L
    private var sameOrderNanos = 0L
    private var equalRatioNanos = 0L
    private var maxSortNanos = 0L
    private var sorts = 0
    private var single = 0
    private var sameOrder = 0
    private var equalRatio = 0
    private var maxColumns = 0
    private var columnsTotal = 0L

    fun recordSort(columns: Int, ordered: Boolean, equal: Boolean, elapsed: Long) {
        sorts++
        sortNanos += elapsed
        maxSortNanos = maxOf(maxSortNanos, elapsed)
        maxColumns = maxOf(maxColumns, columns)
        columnsTotal += columns
        if (columns == 1) single++
        if (columns > 1 && ordered) {
            sameOrder++
            sameOrderNanos += elapsed
        }
        if (columns > 1 && equal) {
            equalRatio++
            equalRatioNanos += elapsed
        }
    }

    fun report(rows: Int, columns: Int) {
        if (sorts == 0 && rowNanos == 0L) return
        println("; DUAL_RATIO_CENSUS rows=$rows columns=$columns sorts=$sorts single=$single sameOrder=$sameOrder " +
            "equalRatio=$equalRatio maxColumns=$maxColumns totalColumns=$columnsTotal sortNs=$sortNanos " +
            "sameOrderNs=$sameOrderNanos equalRatioNs=$equalRatioNanos maxSortNs=$maxSortNanos " +
            "rowNs=$rowNanos eligibilityNs=$eligibilityNanos enteringNs=$enteringNanos")
        rowNanos = 0L
        eligibilityNanos = 0L
        enteringNanos = 0L
        sortNanos = 0L
        sameOrderNanos = 0L
        equalRatioNanos = 0L
        maxSortNanos = 0L
        sorts = 0
        single = 0
        sameOrder = 0
        equalRatio = 0
        maxColumns = 0
        columnsTotal = 0L
    }
}
