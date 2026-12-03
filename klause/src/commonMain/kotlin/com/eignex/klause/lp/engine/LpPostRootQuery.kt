package com.eignex.klause.lp.engine

internal class LpPostRootQuery(private val index: Int, private val booleans: Int, private val level: Int) {
    private var input = "-"
    private val starts = ArrayList<String>(2)
    private val steps = ArrayList<String>(16)
    private var stepCount = 0
    private var harrisCount = 0

    fun harris(iteration: Int, row: Int, leaving: Int, age: Int, delta: Double, belowLower: Boolean): HarrisPivotTrace? =
        if (index == 1 && harrisCount < 128) HarrisPivotTrace(++harrisCount, iteration, row, leaving, age, delta,
            belowLower) else null

    fun recordInput(state: LpExactState, claim: LpClaim) {
        val assertions = state.assertionView
        val fingerprint = assertions.fold(1L) { hash, entry ->
            val side = if (entry.upper) 1 else 0
            31L * (31L * (31L * hash + 2L * entry.column + side) + entry.witness) + entry.side.hashCode()
        }
        input = "$claim,${state.model.m},${state.model.n},${state.depth},${state.matrixRevision}," +
            "${state.rowRevision},${state.boundRevision},${state.popRevision},${assertions.size},$fingerprint"
    }

    fun startDual(kept: Boolean, restored: Boolean, updates: Int, headings: IntArray, status: Array<VarStatus>) {
        val seats = status.fold(1) { hash, side -> 31 * hash + side.ordinal }
        starts += "$kept,$restored,$updates,${headings.contentHashCode()},$seats"
    }

    fun step(outcome: String, row: Int, leaving: Int, entering: Int, updates: Int, beta: Double) {
        if (stepCount++ < 128) {
            steps += "$outcome,$row,$leaving,$entering,$updates,${beta.toRawBits().toString(16)}"
        }
    }

    fun finish(result: CertifiedLpResult?, metrics: LpSolveMetrics) {
        val point = result?.exactPrimal?.hashCode()
        val basis = result?.float?.basis?.basicVars?.contentHashCode()
        val support = result?.conflictSupport ?: result?.bound?.support
        val rows = support?.rows?.joinToString(",") { it.first.toString() }.orEmpty()
        val sides = support?.sides?.joinToString("|") { "${it.column},${it.upper},${it.witness}" }.orEmpty()
        val builds = "${metrics.initialRefactorizations},${metrics.warmStartRefactorizations}," +
            "${metrics.backendRequestedRefactorizations},${metrics.updateLimitRefactorizations}," +
            "${metrics.numericalRecoveryRefactorizations},${metrics.primalRefactorizations}"
        println("; POST_ROOT_QUERY index=$index bools=$booleans level=$level input=$input " +
            "starts=${starts.joinToString("|")} steps=${steps.joinToString("|")} stepCount=$stepCount " +
            "pivots=${metrics.pivots} builds=$builds work=${metrics.workOps} verdict=${result?.verdict} " +
            "point=$point basis=$basis bound=${result?.lowerBound} rows=$rows sides=$sides")
    }
}
