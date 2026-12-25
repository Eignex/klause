package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.MipGeneralRelation
import com.eignex.klause.formats.MipOrderedSet
import com.eignex.klause.formats.SourceNumber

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
    private var hasExplicitWeights = false
    private var hasOmittedWeights = false
    private val members = ArrayList<Pair<String, SourceNumber?>>()

    fun read(fields: List<String>, offset: Int, columnExists: (String) -> Boolean, weight: (String) -> SourceNumber) {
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
            val label = name ?: mpsError("SOS member '$first' is missing its set declaration")
            if (!columnExists(first)) mpsError("SOS references unknown column '$first'")
            val parsedWeight = second?.let(weight)
            if (parsedWeight != null) hasExplicitWeights = true else hasOmittedWeights = true
            if (hasExplicitWeights && hasOmittedWeights) {
                mpsError("ordered set '$label' mixes explicit and omitted weights")
            }
            members.add(first to parsedWeight)
        }
    }

    fun finishSet() {
        val label = name ?: return
        sets += MipOrderedSet(label, adjacentPair, members.toList(), explicitWeights = hasExplicitWeights)
        name = null
        hasExplicitWeights = false
        hasOmittedWeights = false
        members.clear()
    }

    fun finish(semiColumns: Set<String>): MpsExtensions? {
        finishSet()
        return if (semiColumns.isEmpty() && sets.isEmpty()) null else MpsExtensions(semiColumns, sets.toList())
    }
}
