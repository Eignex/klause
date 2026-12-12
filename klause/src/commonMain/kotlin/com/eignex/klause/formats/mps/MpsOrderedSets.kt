package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipOrderedSet
import com.eignex.util.numbers.BigFraction

internal class MpsExtensions(
    val semiColumns: Set<String>,
    val orderedSets: List<MipOrderedSet>,
)

internal class MpsOrderedSets {
    private val sets = ArrayList<MipOrderedSet>()
    private var name: String? = null
    private var adjacentPair = false
    private val members = ArrayList<Pair<String, BigFraction>>()

    fun read(fields: List<String>, offset: Int, columnExists: (String) -> Boolean, weight: (String) -> BigFraction) {
        if (fields.size != 2) mpsError("SOS records require a type and set name, or a column and weight")
        val (first, second) = fields
        val type = first.uppercase()
        val readsAsMember = name != null && columnExists(first) &&
            second.replace('D', 'E').replace('d', 'e').toDoubleOrNull() != null
        val typeToken = type == "S1" || type == "S2"
        if (typeToken && readsAsMember && offset in 2..3) mpsError("ambiguous SOS record for '$first'")
        if (typeToken && (!readsAsMember || offset == 1)) {
            finishSet()
            name = second
            adjacentPair = type == "S2"
        } else {
            if (name == null) mpsError("SOS member '$first' is missing its set declaration")
            if (!columnExists(first)) mpsError("SOS references unknown column '$first'")
            members.add(first to weight(second))
        }
    }

    fun finishSet() {
        val label = name ?: return
        sets += MipOrderedSet(label, adjacentPair, members, ::mpsError)
        name = null
        members.clear()
    }

    fun finish(semiColumns: Set<String>): MpsExtensions? {
        finishSet()
        return if (semiColumns.isEmpty() && sets.isEmpty()) null else MpsExtensions(semiColumns, sets.toList())
    }
}
