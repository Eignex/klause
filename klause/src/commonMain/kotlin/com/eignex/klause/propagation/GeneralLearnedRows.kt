package com.eignex.klause.propagation

import com.eignex.klause.solver.search.LearnedPolicyRows
import com.eignex.klause.solver.search.ReclamationPreparation

internal class GeneralLearnedRows(
    private val rows: LearnedPolicyRows = LearnedPolicyRows(columns = 6, objectColumns = true),
) : AbstractList<LearnedPropagator>() {
    override val size: Int get() = rows.size
    val hasEmptyReservation: Boolean get() = rows.hasEmptyReservation
    val hasRetiredRows: Boolean get() = rows.hasRetiredRows
    val admissionWork: Long get() = rows.admissionWork

    private fun checkIndex(index: Int) {
        if (index !in 0 until size) throw IndexOutOfBoundsException("learned row $index outside $size")
    }

    override operator fun get(index: Int): LearnedPropagator {
        checkIndex(index)
        return rows.propagator(index) as LearnedPropagator? ?: RetiredLearnedPropagator
    }

    operator fun set(index: Int, propagator: LearnedPropagator) =
        rows.setPropagator(index, propagator.takeUnless { it === RetiredLearnedPropagator })
    operator fun get(index: Int, column: Int): Int = rows[index, column]
    operator fun set(index: Int, column: Int, value: Int) {
        rows[index, column] = value
    }
    fun payload(index: Int): Any? {
        checkIndex(index)
        return rows.payload(index)
    }
    fun setPayload(index: Int, value: Any?): Any? {
        checkIndex(index)
        return rows.setPayload(index, value)
    }
    fun admission(index: Int): Long = rows.admission(index)
    fun add(propagator: LearnedPropagator, stage: Int, lbd: Int, permanent: Boolean, origin: Int, admission: Long) =
        rows.add(stage, lbd, permanent, origin, admission, propagator)
    fun releaseEmptyReservation() = rows.releaseEmptyReservation()
    fun release(index: Int) = rows.release(index)
    fun enqueueRetired(index: Int) = rows.enqueueRetired(index)
    fun releaseRetired() = rows.releaseRetired()
    fun resetRetirements(): Long = rows.resetRetirements()
    fun move(source: Int, target: Int): Long = rows.move(source, target)
    fun truncateTo(count: Int): Long = rows.truncateTo(count)
    fun prepareRemap(budget: ReclamationPreparation) = rows.prepareRemap(budget)
}
