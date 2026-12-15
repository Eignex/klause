package com.eignex.klause.propagation

import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.magnitudeBitLength

internal data class ArithmeticLearningLimits(
    val work: Long = 262_144,
    val allocationBytes: Long = 8L * 1024 * 1024,
) {
    init {
        require(work >= 0 && allocationBytes >= 0)
    }
}

internal class ArithmeticLearningDeclined(val reason: String) : RuntimeException()

internal class ArithmeticLearningBudget(
    private val state: PropagationState,
    private val limits: ArithmeticLearningLimits = state.arithmeticLearningLimits,
) {
    private val initialWork = state.work
    private var allocation = 0L
    private var recordedCharges: LongArrayList? = null
    private var chargeLimit = 0

    fun spend(work: Long = 1, bytes: Long = 0) {
        require(work >= 0 && bytes >= 0)
        if (work > 64) state.finiteWork.checkNow() else state.finiteWork.check()
        if (work > state.workLimit - state.work) throw FinitePropagationInterrupted()
        val reason = when {
            work > limits.work - (state.work - initialWork) -> "work"
            bytes > limits.allocationBytes - allocation -> "allocation"
            else -> null
        }
        if (reason != null) throw ArithmeticLearningDeclined(reason)
        state.work += work
        allocation += bytes
        recordedCharges?.let { charges ->
            if (charges.size == chargeLimit || work > MAX_PACKED_CHARGE || bytes > MAX_PACKED_CHARGE) {
                recordedCharges = null
            } else {
                charges.add((work shl 32) or bytes)
            }
        }
    }

    fun <T> captureCharges(maxCharges: Int, action: () -> T): Pair<T, LongArray?> {
        check(recordedCharges == null)
        chargeLimit = maxCharges
        recordedCharges = LongArrayList(minOf(maxCharges, 32))
        return try {
            val result = action()
            result to recordedCharges?.toLongArray()
        } finally {
            recordedCharges = null
        }
    }

    fun replayCharges(charges: LongArray) {
        // A combined debit could cross a funding or cancellation check at a different point.
        for (charge in charges) spend(charge ushr 32, charge and MAX_PACKED_CHARGE)
    }

    fun scalar(left: BigInt, right: BigInt = left) {
        val leftWords = integerWords(left)
        val rightWords = integerWords(right)
        spend(leftWords * rightWords, 64 + (leftWords + rightWords) * 16)
    }
}

private const val MAX_PACKED_CHARGE = 0xffff_ffffL

internal fun PropagationState.checkIntegerScalarWork(left: BigInt, right: BigInt = left) {
    spendIntegerWork(integerWords(left) * integerWords(right))
}

internal fun PropagationState.checkIntegerComparisonWork(
    left: BigInt, right: BigInt, budget: ArithmeticLearningBudget?
) {
    val units = maxOf(integerWords(left), integerWords(right))
    if (budget == null) spendIntegerWork(units) else budget.spend(work = units)
}

private fun PropagationState.spendIntegerWork(units: Long) {
    if (units > workLimit - work) throw FinitePropagationInterrupted()
    if (units > 64) finiteWork.checkNow() else finiteWork.check()
    work += units
}

internal fun PropagationState.checkIntegerWordWork(budget: ArithmeticLearningBudget?) {
    if (budget == null) {
        checkFiniteWork()
        checkFiniteWork()
    } else budget.spend(work = 2, bytes = 64)
}

private fun integerWords(value: BigInt): Long =
    ((value.magnitudeBitLength().toLong() + 63) / 64).coerceAtLeast(1)
