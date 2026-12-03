package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisOperationWork

internal class BasisAgeTrace {
    private var maximumAge = 0
    private var samples = 0
    private var olderSamples = 0
    private var maximumSampleAge = 0
    private var maximumOlderResidual = 0.0
    private var previousWork: BasisOperationWork? = null
    private val rebuilds = IntArray(LpRefactorReason.entries.size)

    fun update(age: Int) {
        maximumAge = maxOf(maximumAge, age)
    }

    fun sample(age: Int, relativeResidual: Double) {
        samples++
        maximumSampleAge = maxOf(maximumSampleAge, age)
        if (age >= 50) {
            olderSamples++
            maximumOlderResidual = maxOf(maximumOlderResidual, relativeResidual)
        }
    }

    fun rebuild(reason: LpRefactorReason) {
        rebuilds[reason.ordinal]++
    }

    fun emit(rows: Int, work: BasisOperationWork?) {
        if (samples == 0 && rebuilds.all { it == 0 }) return
        val previous = previousWork
        val counts = LpRefactorReason.entries.joinToString(",") { "$it:${rebuilds[it.ordinal]}" }
        println("BASIS_AGE rows=$rows maxAge=$maximumAge samples=$samples olderSamples=$olderSamples " +
            "sampleAge=$maximumSampleAge oldResidual=$maximumOlderResidual rebuilds=$counts complete=${work?.complete} " +
            "build=${work?.refactorization?.units?.minus(previous?.refactorization?.units ?: 0L)} " +
            "repair=${work?.repair?.units?.minus(previous?.repair?.units ?: 0L)} " +
            "ftran=${work?.ftran?.units?.minus(previous?.ftran?.units ?: 0L)} " +
            "btran=${work?.btran?.units?.minus(previous?.btran?.units ?: 0L)} " +
            "update=${work?.update?.units?.minus(previous?.update?.units ?: 0L)}")
        previousWork = work
        maximumAge = 0
        samples = 0
        olderSamples = 0
        maximumSampleAge = 0
        maximumOlderResidual = 0.0
        rebuilds.fill(0)
    }
}
