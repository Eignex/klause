package com.eignex.klause.lp.engine

internal class OpeningCostTrace {
    private var emptyCost = 0
    private var singleCost = 0
    private var multipleCosts = 0
    private var nonzeroDual = 0
    private var rejected = 0
    private var directWork = 0L
    private var scanWork = 0L

    fun recordScan(column: Int, work: Long, feasible: Boolean) {
        if (column == MULTIPLE_OBJECTIVE_COSTS) multipleCosts++ else nonzeroDual++
        if (!feasible) rejected++
        scanWork += work
    }

    fun recordDirect(column: Int, work: Long, feasible: Boolean) {
        if (column == NO_OBJECTIVE_COST) emptyCost++ else singleCost++
        if (!feasible) rejected++
        directWork += work
    }

    fun report(rows: Int, columns: Int) {
        val calls = emptyCost + singleCost + multipleCosts + nonzeroDual
        if (calls == 0) return
        println("; OPENING_COST_PATH rows=$rows columns=$columns calls=$calls emptyCost=$emptyCost " +
            "singleCost=$singleCost multipleCosts=$multipleCosts nonzeroDual=$nonzeroDual rejected=$rejected " +
            "directWork=$directWork scanWork=$scanWork")
        emptyCost = 0
        singleCost = 0
        multipleCosts = 0
        nonzeroDual = 0
        rejected = 0
        directWork = 0L
        scanWork = 0L
    }
}
