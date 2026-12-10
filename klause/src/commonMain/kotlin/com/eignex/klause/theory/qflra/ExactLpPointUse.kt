package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpPhaseMetrics

internal class ExactLpPointUse(
    private val query: Int,
    private val claim: LpClaim,
    private val level: Int,
    private val unassigned: Int,
) {
    private var nanos = 0L
    private var certification: LpPhaseMetrics? = null
    private var verdict = "NO_RESULT"
    private var exactPoint = false
    var positiveMargin: Boolean? = null
    private var sourceReuses = 0
    private var lpReuses = 0
    private var hintBuilds = 0
    private var hintReads = 0
    private var witnesses = 0
    private var conflicts = 0

    fun recordClaim(metrics: LpPhaseMetrics) {
        if (metrics.phase == claim.phase) certification = metrics
    }

    fun finish(result: CertifiedLpResult?, nanos: Long) {
        this.nanos = nanos
        verdict = result?.verdict?.name ?: "NO_RESULT"
        exactPoint = result?.witness != null
    }

    fun reusedOnSource() { sourceReuses++ }
    fun reusedInLp() { lpReuses++ }
    fun builtHints() { hintBuilds++ }
    fun usedHint() { hintReads++ }
    fun completedWitness() { witnesses++ }
    fun publishedConflict() { conflicts++ }

    fun report(owner: Int) {
        val cert = certification
        println(
            "POINT_USE owner=$owner query=$query claim=${claim.name} level=$level unassigned=$unassigned" +
                " verdict=$verdict exact=$exactPoint positive=$positiveMargin ns=$nanos" +
                " cert=${cert?.outcome ?: "NONE"} certNs=${cert?.nanos ?: 0L} certWork=${cert?.work ?: 0L}" +
                " source=$sourceReuses lp=$lpReuses builds=$hintBuilds hints=$hintReads" +
                " witnesses=$witnesses conflicts=$conflicts",
        )
    }
}
