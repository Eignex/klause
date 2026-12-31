package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.jvm.JvmField

@InternalKlauseApi
interface ArithmeticWorkSource {
    val metered: Boolean get() = true
    val quotaOwner: Any? get() = null
    val quotaRemaining: Long? get() = null
    val quotaAvailable: Long? get() = quotaRemaining
    val exhausted: Boolean
    fun reserve(maximum: Int): WorkReservation?
}

@InternalKlauseApi
abstract class WorkReservation(@JvmField val capacity: Int) {
    private var settled = false

    init {
        require(capacity > 0)
    }

    fun settle(used: Int) {
        require(used in 0..capacity)
        check(!settled)
        settled = true
        commit(used)
    }

    protected abstract fun commit(used: Int)

    @InternalKlauseApi
    companion object {
        // Capture the settlement state in the grant itself, without a second object per reservation.
        inline operator fun invoke(capacity: Int, crossinline settlement: (Int) -> Unit): WorkReservation =
            object : WorkReservation(capacity) {
                override fun commit(used: Int) = settlement(used)
            }
    }
}

private interface QuotaSource {
    val underlying: ArithmeticWorkSource
}

@InternalKlauseApi
fun ArithmeticWorkSource.withoutQuotaViews(): ArithmeticWorkSource {
    var source = this
    while (source is QuotaSource) source = source.underlying
    return source
}

private fun tighter(own: Long?, bound: Long?): Long? =
    if (own == null) bound else if (bound == null) own else minOf(own, bound)

@InternalKlauseApi
fun ArithmeticWorkSource.withQuota(bound: ArithmeticWorkSource): ArithmeticWorkSource =
    @InternalKlauseApi
    object : ArithmeticWorkSource, QuotaSource {
        override val underlying = this@withQuota
        override val metered: Boolean get() = this@withQuota.metered
        override val quotaOwner get() = this@withQuota.quotaOwner
        override val quotaRemaining: Long? get() = tighter(this@withQuota.quotaRemaining, bound.quotaRemaining)
        override val quotaAvailable: Long? get() = tighter(this@withQuota.quotaAvailable, bound.quotaAvailable)
        override val exhausted: Boolean get() = this@withQuota.exhausted || quotaRemaining?.let { it <= 0L } == true
        override fun reserve(maximum: Int): WorkReservation? {
            val capacity = minOf(maximum.toLong(), quotaAvailable?.coerceAtLeast(0L) ?: Long.MAX_VALUE).toInt()
            return if (capacity == 0) null else this@withQuota.reserve(capacity)
        }
    }
