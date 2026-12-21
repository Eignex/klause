package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.MipGeneralRelation
import com.eignex.klause.formats.MipOrderedSet
import com.eignex.util.numbers.BigFraction

internal data class MpsExtensions(
    val semiColumns: Set<String>,
    val orderedSets: List<MipOrderedSet>,
    val general: List<MipGeneralRelation> = emptyList(),
    val functions: List<MipFunctionalConstraint> = emptyList(),
    val expressions: MipExpressionSections? = null,
    val binaryColumns: Set<String> = emptySet(),
)

internal class MpsOrderedSets {
    private val sets = ArrayList<MipOrderedSet>()
    private var name: String? = null
    private var adjacentPair = false
    private val members = ArrayList<Pair<String, BigFraction?>>()

    fun read(fields: List<String>, offset: Int, columnExists: (String) -> Boolean, weight: (String) -> BigFraction) {
        if (fields.size !in 1..2) mpsError("SOS records require a type or member column")
        val first = fields[0]
        val second = fields.getOrNull(1)
        val type = first.uppercase()
        val typeToken = type == "S1" || type == "S2"
        val readsAsMember = name != null && columnExists(first) &&
            (second == null || second.replace('D', 'E').replace('d', 'e').toDoubleOrNull() != null)
        if (typeToken && readsAsMember && offset in 2..3) mpsError("ambiguous SOS record for '$first'")
        val fixedMember = offset >= 4 && name != null && columnExists(first)
        if (typeToken && (offset == 1 || (!fixedMember && !readsAsMember))) {
            finishSet()
            name = second ?: "SOS${sets.size + 1}"
            adjacentPair = type == "S2"
        } else {
            if (name == null) mpsError("SOS member '$first' is missing its set declaration")
            if (!columnExists(first)) mpsError("SOS references unknown column '$first'")
            members.add(first to second?.let(weight))
        }
    }

    fun finishSet() {
        val label = name ?: return
        val hasWeights = members.any { it.second != null }
        val ordered = members.mapIndexed { index, (member, weight) ->
            member to (weight ?: if (!hasWeights) BigFraction.ofLong(index + 1L)
            else mpsError("ordered set '$label' mixes explicit and omitted weights"))
        }
        sets += MipOrderedSet(label, adjacentPair, ordered, ::mpsError)
        name = null
        members.clear()
    }

    fun finish(semiColumns: Set<String>): MpsExtensions? {
        finishSet()
        return if (semiColumns.isEmpty() && sets.isEmpty()) null else MpsExtensions(semiColumns, sets.toList())
    }
}
