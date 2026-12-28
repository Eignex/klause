package com.eignex.klause.propagation

import com.eignex.klause.ir.IntDomain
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

// The falsified literal of one bound of `v` under `d`, or [Lit.NONE] for a root bound.
internal fun PropagationState.currentBoundLiteral(v: Int, upper: Boolean, d: IntDomain = intDomains[v]): Int {
    val root = rootDomains[v]
    return when {
        upper && d.max < root.max -> Lit.make(atomVarLe(v, d.max), false)
        !upper && d.min > root.min -> Lit.make(atomVarGe(v, d.min), false)
        else -> Lit.NONE
    }
}

internal fun PropagationState.boundReason(v: Int, upper: Boolean): IntArray? {
    val literal = currentBoundLiteral(v, upper)
    return if (literal == Lit.NONE) null else intArrayOf(literal)
}
