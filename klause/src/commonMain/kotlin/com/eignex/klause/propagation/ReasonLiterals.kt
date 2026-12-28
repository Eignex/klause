package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// The distinct literals of one reason in citation order. [Lit.NONE] stands for an unconditional fact and adds nothing.
internal open class ReasonLiterals {
    private val seen = IntHashSet()
    private val cited = IntArrayList()

    fun add(literal: Int) {
        if (literal != Lit.NONE && seen.add(literal)) cited.add(literal)
    }

    fun addAll(literals: IntArray?) {
        literals?.forEach { add(it) }
    }

    fun literals(): IntArray = cited.toIntArray()

    fun literalsOrNull(): IntArray? = if (cited.size == 0) null else cited.toIntArray()
}

// Null when neither reason cites anything.
internal fun mergeReasons(first: IntArray?, second: IntArray?): IntArray? = when {
    first == null || first.isEmpty() -> second?.takeIf { it.isNotEmpty() }

    second == null || second.isEmpty() -> first

    else -> {
        val out = IntArrayList(first.size + second.size)
        for (lit in first) out.add(lit)
        for (lit in second) if (!out.contains(lit)) out.add(lit)
        out.toIntArray()
    }
}
