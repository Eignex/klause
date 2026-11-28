package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.numbers.BigFraction

internal class OrdinaryFinitePrefixes {
    private val path = arrayOfNulls<SearchDecision>(4)
    private val prefixes = ArrayList<SourceCondition>(4)
    private var previousLevel = 0
    private var shallow = 0
    private var deep = 0

    fun commit(decision: SearchDecision, level: Int) {
        if (prefixes.size == 4 || level !in 1..path.size) return
        if (level > previousLevel + 1) path.fill(null, previousLevel, level - 1)
        previousLevel = level
        path[level - 1] = decision
        if ((level != 2 || shallow == 2) && (level != 4 || deep == 2)) return
        var condition = SourceCondition()
        for (index in 0 until level) {
            condition = when (val side = path[index]) {
                is SearchDecision.IntAtLeast -> condition.bound(integer(side.variable),
                    BigFraction.ofLong(side.lower), upper = false)
                is SearchDecision.IntAtMost -> condition.bound(integer(side.variable),
                    BigFraction.ofLong(side.upper), upper = true)
                is SearchDecision.IntEqual -> condition.bound(integer(side.variable),
                    BigFraction.ofLong(side.value), upper = false).bound(integer(side.variable),
                    BigFraction.ofLong(side.value), upper = true)
                else -> return
            }
        }
        if (condition in prefixes) return
        prefixes += condition
        if (level == 2) shallow++ else deep++
    }

    val size: Int get() = prefixes.size
    fun sample(index: Int): SourceCondition? = prefixes.getOrNull(index)

    private fun integer(id: Int): SourceCoordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, id)
}
