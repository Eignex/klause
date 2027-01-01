package com.eignex.klause.formats.xcsp3

import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.Factor
import com.eignex.klause.lowering.ImpliedFactors

// Constraint classes are inherited from every enclosing `block`, `group` and `slide`. `symmetryBreaking` and
// `redundantConstraints` mark the factors a classified constraint emits as implied; every other class is inert.
internal class Xcsp3ConstraintClasses(private val factors: List<Factor>) {
    private var symmetry = false
    private var redundant = false
    private var scopeStart = 0

    private val implied = ImpliedFactors()

    private var lastClasses: String? = null
    private var lastFlags = 0

    var hasSymmetryBreaking = false
        private set

    private val classified: Boolean get() = symmetry || redundant

    inline fun within(classes: String, body: () -> Unit) {
        if (classes.isEmpty()) return body()
        val saved = enter(classes)
        try {
            body()
        } finally {
            exit(saved)
        }
    }

    // Returns the state `exit` restores.
    fun enter(classes: String): Int {
        val saved = (if (symmetry) SYMMETRY else 0) or (if (redundant) REDUNDANT else 0)
        val flags = flagsOf(classes)
        if (saved == 0 && flags != 0) scopeStart = factors.size
        if ((flags and SYMMETRY) != 0) {
            symmetry = true
            hasSymmetryBreaking = true
        }
        if ((flags and REDUNDANT) != 0) redundant = true
        return saved
    }

    // The outermost classified scope marks every factor it emitted.
    fun exit(saved: Int) {
        if (saved == 0 && classified) implied.mark(scopeStart, factors.size)
        symmetry = (saved and SYMMETRY) != 0
        redundant = (saved and REDUNDANT) != 0
    }

    fun define(variable: Int, start: Int) = implied.define(variable, start, factors.size, classified)

    fun useFactor(index: Int) {
        if (!classified) implied.promote(index, index + 1)
    }

    fun mask(count: Int): BooleanArray? = implied.mask(count)

    // A group template's attribute value is one string shared by every row, so the last parse is reused.
    private fun flagsOf(classes: String): Int {
        if (classes === lastClasses) return lastFlags
        var flags = 0
        for (name in classes.splitWhitespace()) {
            when (name) {
                in SYMMETRY_CLASSES -> flags = flags or SYMMETRY
                in REDUNDANT_CLASSES -> flags = flags or REDUNDANT
            }
        }
        lastClasses = classes
        lastFlags = flags
        return flags
    }

    private companion object {
        const val SYMMETRY = 1
        const val REDUNDANT = 2

        // The specification's names, and the hyphenated spellings generated instances carry.
        val SYMMETRY_CLASSES = setOf("symmetryBreaking", "symmetry-breaking")
        val REDUNDANT_CLASSES = setOf("redundantConstraints", "redundant-constraints")
    }
}
