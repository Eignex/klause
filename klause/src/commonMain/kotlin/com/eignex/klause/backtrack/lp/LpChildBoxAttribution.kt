package com.eignex.klause.backtrack.lp

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.ceil

internal class LpChildBoxAttribution private constructor(
    private val objective: LinearObjective,
    private val parentTerms: LongArray,
    private val parentFloor: Long,
    private val directFloor: Long,
    private val branchTerm: Int,
    private val target: Long,
) {
    enum class Cause { DIRECT, BRANCH_ENDPOINT, SINGLE_OTHER_TERM, COMBINED_TERMS, BOX_INSUFFICIENT }

    fun classify(session: PropagationSession): Cause? = try {
        classify(readTerms(session, objective))
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun classify(childTerms: LongArray): Cause? {
        if (directFloor >= target) return Cause.DIRECT
        if (childTerms.size != parentTerms.size) return null
        var fullFloor = parentFloor
        var greatestOtherIncrease = 0L
        var actualBranchIncrease = 0L
        for (index in childTerms.indices) {
            val increase = subExact(childTerms[index], parentTerms[index])
            if (increase < 0L) return null
            fullFloor = addExact(fullFloor, increase)
            if (index == branchTerm) actualBranchIncrease = increase
            else greatestOtherIncrease = maxOf(greatestOtherIncrease, increase)
        }
        val branchFloor = addExact(parentFloor, actualBranchIncrease)
        if (fullFloor < target || branchFloor < directFloor) return Cause.BOX_INSUFFICIENT
        return when {
            branchFloor >= target -> Cause.BRANCH_ENDPOINT
            addExact(directFloor, greatestOtherIncrease) >= target -> Cause.SINGLE_OTHER_TERM
            else -> Cause.COMBINED_TERMS
        }
    }

    companion object {
        fun capture(
            session: PropagationSession,
            objective: LinearObjective,
            parentFloor: Long,
            cutoff: Double,
            first: SearchDecision,
        ): LpChildBoxAttribution? {
            if (!cutoff.isFinite() || abs(cutoff) >= EXACT_LONG_DOUBLE) return null
            val direct = projectChildBox(session, objective, parentFloor, first) ?: return null
            val boolCount = minOf(session.problem.numBoolVars, objective.boolWeightValues.size)
            val index = when (first) {
                is SearchDecision.Bool -> (first.literal ushr 1).takeIf { it < boolCount } ?: -1
                is SearchDecision.IntAtMost -> boolCount + first.variable
                is SearchDecision.IntAtLeast -> boolCount + first.variable
                else -> return null
            }
            return try {
                LpChildBoxAttribution(objective, readTerms(session, objective), parentFloor,
                    direct, index, ceil(cutoff).toLong())
            } catch (_: CheckedLongOverflowException) {
                null
            }
        }

        private fun readTerms(session: PropagationSession, objective: LinearObjective): LongArray {
            val boolCount = minOf(session.problem.numBoolVars, objective.boolWeightValues.size)
            val intCount = minOf(session.problem.numIntVars, objective.intCoefficientValues.size)
            val terms = LongArray(boolCount + intCount)
            for (id in 0 until boolCount) {
                val weight = objective.boolWeightValues[id]
                if (weight == 0L) continue
                terms[id] = when (session.boolValue(id)) {
                    true -> weight
                    false -> 0L
                    null -> minOf(0L, weight)
                }
            }
            for (id in 0 until intCount) {
                val weight = objective.intCoefficientValues[id]
                if (weight == 0L) continue
                val domain = session.intDomain(id)
                terms[boolCount + id] = mulExact(weight, if (weight > 0) domain.min else domain.max)
            }
            return terms
        }
    }
}
