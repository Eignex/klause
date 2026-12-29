package com.eignex.klause.propagation

import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage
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

// Tracks consecutive non-admitting integer-row attempts and spaces retries exponentially up to [maxStride].
// Admission is observed via the session's learned lifecycle so rows rejected after derivation also trigger backoff,
// while any admitted row resets the stride to 1.
internal class IntegerLearningBackoff(
    private val warmupMisses: Int = INTEGER_LEARNING_BACKOFF_WARMUP,
    private val maxStride: Int = INTEGER_LEARNING_BACKOFF_MAX_STRIDE,
) {
    private var lastAdmitted = 0L
    private var pendingDerivation = false
    private var consecutiveMisses = 0
    private var stride = 1
    private var remainingSkips = 0

    init {
        require(warmupMisses >= 1 && maxStride >= 1)
    }

    inline fun attempt(
        state: PropagationState,
        derive: () -> ConflictAnalyzer.AnalysisResult.LearnedIntegerRow?,
    ): ConflictAnalyzer.AnalysisResult.LearnedIntegerRow? {
        if (!shouldAttempt(state)) {
            state.declineIntegerRow(IntegerLearningDecline.Backoff)
            return null
        }
        val row = derive()
        recordAttempt(row != null)
        return row
    }

    fun shouldAttempt(state: PropagationState): Boolean {
        val admitted = state.learned.lifecycle.count(LearnedKind.Integer, LearnedStage.Admitted)
        if (admitted > lastAdmitted) {
            lastAdmitted = admitted
            pendingDerivation = false
            consecutiveMisses = 0
            stride = 1
            remainingSkips = 0
            return true
        }
        if (pendingDerivation) {
            pendingDerivation = false
            recordMiss()
        }
        val skip = remainingSkips > 0
        if (skip) remainingSkips--
        return !skip
    }

    fun recordAttempt(derived: Boolean) {
        if (derived) {
            pendingDerivation = true
        } else {
            recordMiss()
        }
    }

    private fun recordMiss() {
        if (consecutiveMisses < warmupMisses) consecutiveMisses++
        if (consecutiveMisses >= warmupMisses && stride < maxStride) {
            stride = if (stride > maxStride / 2) maxStride else stride * 2
        }
        remainingSkips = stride - 1
    }
}

internal class ArithmeticLearningDeclined(val reason: String) : RuntimeException()

internal class ArithmeticLearningBudget(
    private val state: PropagationState,
    private val limits: ArithmeticLearningLimits = state.arithmeticLearningLimits,
) {
    private val initialWork = state.work
    private var allocation = 0L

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
    }

    fun scalar(left: BigInt, right: BigInt = left) {
        val leftWords = integerWords(left)
        val rightWords = integerWords(right)
        spend(leftWords * rightWords, 64 + (leftWords + rightWords) * 16)
    }

    // The charge of [scalar] when both operands fit a word, for callers that hold them as words.
    fun scalarWords() = spend(1, 96)

    // A cancellation poll without a charge, for passes that charge nothing.
    fun poll() = state.finiteWork.check()

    // Whether [work] more units stay within this allowance and the containing work limit.
    fun affords(work: Long): Boolean =
        work <= state.workLimit - state.work && work <= limits.work - (state.work - initialWork)

    // Whether [bytes] more allocation stays within this allowance.
    fun affordsBytes(bytes: Long): Boolean = bytes <= limits.allocationBytes - allocation
}

internal fun PropagationState.checkIntegerScalarWork(left: BigInt, right: BigInt = left) {
    spendIntegerWork(integerWords(left) * integerWords(right))
}

internal fun PropagationState.checkIntegerComparisonWork(
    left: BigInt, right: BigInt, budget: ArithmeticLearningBudget?
) {
    val units = maxOf(integerWords(left), integerWords(right))
    if (budget == null) spendIntegerWork(units) else budget.spend(work = units)
}

internal fun PropagationState.spendIntegerWork(units: Long) {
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
