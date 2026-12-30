package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet

internal class HallReasonScratch {
    val values = LongHashSet()
    val literals = IntArrayList()
    private val seen = IntHashSet()

    fun add(lit: Int) {
        if (lit != Lit.NONE && seen.add(lit)) literals.add(lit)
    }

    operator fun contains(lit: Int): Boolean = lit in seen

    fun clear() {
        values.clear()
        literals.clear()
        seen.clear()
    }
}
