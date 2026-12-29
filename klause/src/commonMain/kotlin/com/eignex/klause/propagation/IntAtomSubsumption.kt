package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap

internal const val INT_LIT_LE: Byte = 0
internal const val INT_LIT_GE: Byte = 1
internal const val INT_LIT_EQ: Byte = 2
internal const val INT_LIT_NE: Byte = 3
internal const val INT_LIT_FALSE: Byte = 4
internal const val INT_LIT_TRUE: Byte = 5

// Canonical subset semantics over signed 64-bit integers. Boundary inequalities collapse to equality,
// disequality, true, or false so two canonical forms have the same satisfying set iff kind and bound match,
// and `INT_LIT_LE` / `INT_LIT_GE` bounds always stay strictly inside `(Long.MIN_VALUE + 1, Long.MAX_VALUE - 1)`
// so `+ 1` / `- 1` never overflow.
internal fun intLitNormKind(kind: AtomKind, threshold: Long, positive: Boolean): Byte = when (kind) {
    AtomKind.LE -> if (positive) {
        normLeKind(threshold)
    } else if (threshold == Long.MAX_VALUE) {
        INT_LIT_FALSE
    } else {
        normGeKind(threshold + 1L)
    }

    AtomKind.GE -> if (positive) {
        normGeKind(threshold)
    } else if (threshold == Long.MIN_VALUE) {
        INT_LIT_FALSE
    } else {
        normLeKind(threshold - 1L)
    }

    AtomKind.EQ -> if (positive) INT_LIT_EQ else INT_LIT_NE
}

internal fun intLitNormBound(kind: AtomKind, threshold: Long, positive: Boolean): Long = when (kind) {
    AtomKind.LE -> if (positive) {
        normLeBound(threshold)
    } else if (threshold == Long.MAX_VALUE) {
        0L
    } else {
        normGeBound(threshold + 1L)
    }

    AtomKind.GE -> if (positive) {
        normGeBound(threshold)
    } else if (threshold == Long.MIN_VALUE) {
        0L
    } else {
        normLeBound(threshold - 1L)
    }

    AtomKind.EQ -> threshold
}

private fun normLeKind(u: Long): Byte = when (u) {
    Long.MAX_VALUE -> INT_LIT_TRUE
    Long.MAX_VALUE - 1L -> INT_LIT_NE
    Long.MIN_VALUE -> INT_LIT_EQ
    else -> INT_LIT_LE
}

private fun normLeBound(u: Long): Long = when (u) {
    Long.MAX_VALUE -> 0L
    Long.MAX_VALUE - 1L -> Long.MAX_VALUE
    else -> u
}

private fun normGeKind(l: Long): Byte = when (l) {
    Long.MIN_VALUE -> INT_LIT_TRUE
    Long.MIN_VALUE + 1L -> INT_LIT_NE
    Long.MAX_VALUE -> INT_LIT_EQ
    else -> INT_LIT_GE
}

private fun normGeBound(l: Long): Long = when (l) {
    Long.MIN_VALUE -> 0L
    Long.MIN_VALUE + 1L -> Long.MIN_VALUE
    else -> l
}

// True iff every 64-bit integer satisfying `(ka, ba)` also satisfies `(kb, bb)` (so in a disjunctive clause
// `a ∨ b <=> b` and `a` is subsumed by `b`).
internal fun intLitImplies(ka: Byte, ba: Long, kb: Byte, bb: Long): Boolean = when (ka) {
    INT_LIT_FALSE -> true
    INT_LIT_TRUE -> kb == INT_LIT_TRUE
    INT_LIT_LE -> when (kb) {
        INT_LIT_TRUE -> true
        INT_LIT_LE -> ba <= bb
        INT_LIT_NE -> ba < bb
        else -> false
    }

    INT_LIT_GE -> when (kb) {
        INT_LIT_TRUE -> true
        INT_LIT_GE -> ba >= bb
        INT_LIT_NE -> ba > bb
        else -> false
    }

    INT_LIT_EQ -> when (kb) {
        INT_LIT_TRUE -> true
        INT_LIT_LE -> ba <= bb
        INT_LIT_GE -> ba >= bb
        INT_LIT_EQ -> ba == bb
        INT_LIT_NE -> ba != bb
        else -> false
    }

    INT_LIT_NE -> kb == INT_LIT_TRUE || (kb == INT_LIT_NE && ba == bb)
    else -> false
}

// Looks up an already-allocated dual bound literal equivalent to [lit] (`+(x ≤ k) ↔ ¬(x ≥ k+1)`,
// `+(x ≥ k) ↔ ¬(x ≤ k-1)`) without materializing a new atom. Returns [Lit.NONE] when absent.
@Suppress("ReturnCount")
internal fun PropagationState.findDualBoundAtomLit(lit: Int): Int {
    val v = Lit.variable(lit)
    val atomId = v - numBoolVars
    if (atomId !in 0 until atoms.intVar.size) return Lit.NONE
    val intVar = atoms.intVar[atomId]
    val idx = atoms.byIntVar[intVar] ?: return Lit.NONE
    val k = atoms.threshold[atomId]
    val pos = Lit.isPositive(lit)
    return when (atoms.kind[atomId]) {
        AtomKind.LE -> {
            if (k == Long.MAX_VALUE) return Lit.NONE
            val dualId = idx.find(AtomKind.GE, k + 1L)
            if (dualId >= 0) Lit.make(numBoolVars + dualId, !pos) else Lit.NONE
        }

        AtomKind.GE -> {
            if (k == Long.MIN_VALUE) return Lit.NONE
            val dualId = idx.find(AtomKind.LE, k - 1L)
            if (dualId >= 0) Lit.make(numBoolVars + dualId, !pos) else Lit.NONE
        }

        AtomKind.EQ -> Lit.NONE
    }
}

// Subsumes stronger literals on the same integer variable in a disjunctive clause (e.g. `(x ≤ 5) ∨ (x ≤ 10)`
// keeps `(x ≤ 10)` because `(x ≤ 5) ⇒ (x ≤ 10)`), drops identically false literals, and detects tautologies.
// Reusable scratch keeps hot-path conflict finalization free of per-conflict allocations.
internal class IntClauseSubsumer {
    private val groupHead = MutableIntIntMap()
    private val touchedVars = IntArrayList()
    private val eqBestByVal = MutableLongIntMap()
    private val out = IntArrayList()

    private var nextInGroup = IntArray(0)
    private var litKinds = ByteArray(0)
    private var litBounds = LongArray(0)
    private var litLevels = IntArray(0)
    private var dropped = BooleanArray(0)

    // Returns the compacted clause, [clause] unchanged if nothing was dropped, or null when the clause is a
    // tautology. Preserves the unique highest-level asserting literal if one exists.
    @Suppress("ReturnCount")
    fun subsume(clause: IntArrayList, state: PropagationState, graph: ReasonGraph): IntArrayList? {
        val n = clause.size
        if (n == 0) return clause
        ensureCapacity(n)

        val numBoolVars = state.numBoolVars
        val atoms = state.atoms
        val atomCount = atoms.intVar.size
        val denseLevels = graph.denseLevels
        var highest = 0
        var atHighest = 0
        var highestIdx = -1
        var intCount = 0
        var droppedCount = 0

        try {
            for (i in 0 until n) {
                state.finiteWork.check()
                val lit = clause[i]
                val v = Lit.variable(lit)
                val lvl = if (denseLevels != null) denseLevels[v] else graph.levelOf(v)
                litLevels[i] = lvl
                dropped[i] = false
                if (v >= numBoolVars) {
                    val atomId = v - numBoolVars
                    if (atomId in 0 until atomCount) {
                        val nk = intLitNormKind(atoms.kind[atomId], atoms.threshold[atomId], Lit.isPositive(lit))
                        if (nk == INT_LIT_TRUE) return null
                        if (nk == INT_LIT_FALSE) {
                            dropped[i] = true
                            droppedCount++
                            continue
                        }
                        val nb = intLitNormBound(atoms.kind[atomId], atoms.threshold[atomId], Lit.isPositive(lit))
                        litKinds[i] = nk
                        litBounds[i] = nb
                        val intVar = atoms.intVar[atomId]
                        val prev = groupHead.getOrDefault(intVar, -1)
                        nextInGroup[i] = prev
                        if (prev < 0) touchedVars.add(intVar)
                        groupHead.put(intVar, i)
                        intCount++
                    }
                }
                if (lvl > highest) {
                    highest = lvl
                    atHighest = 1
                    highestIdx = i
                } else if (lvl == highest && highest > 0) {
                    atHighest++
                }
            }

            if (intCount <= 1 && droppedCount == 0) return clause

            // Protect the unique highest-level asserting literal so subsumption can never drop or weaken it into
            // a non-asserting clause.
            val protectedIndex = if (highest > 0 && atHighest == 1) highestIdx else -1

            for (g in 0 until touchedVars.size) {
                val head = groupHead.getOrDefault(touchedVars[g], -1)
                if (head < 0 || nextInGroup[head] < 0) continue
                val delta = reduceGroup(head, protectedIndex)
                if (delta < 0) return null
                droppedCount += delta
            }

            if (droppedCount == 0) return clause
            out.clear()
            for (i in 0 until n) {
                if (!dropped[i]) out.add(clause[i])
            }
            return out
        } finally {
            if (!groupHead.isEmpty()) groupHead.clear()
            if (!touchedVars.isEmpty()) touchedVars.clear()
            if (!eqBestByVal.isEmpty()) eqBestByVal.clear()
        }
    }

    // Processes one variable's linked list of ≥ 2 integer literals. Returns the number of newly dropped literals,
    // or -1 if the variable's literals form a tautology.
    @Suppress("ReturnCount")
    private fun reduceGroup(head: Int, protectedIndex: Int): Int {
        var bestLeIdx = -1
        var bestLeBound = Long.MIN_VALUE
        var bestLeLvl = Int.MAX_VALUE
        var bestGeIdx = -1
        var bestGeBound = Long.MAX_VALUE
        var bestGeLvl = Int.MAX_VALUE
        var bestNeIdx = -1
        var bestNeVal = 0L
        var bestNeLvl = Int.MAX_VALUE

        var cur = head
        while (cur >= 0) {
            val k = litKinds[cur]
            val b = litBounds[cur]
            val lvl = litLevels[cur]
            when (k) {
                INT_LIT_LE -> if (bestLeIdx < 0 || b > bestLeBound ||
                    (b == bestLeBound && preferEquivalent(cur, lvl, bestLeIdx, bestLeLvl, protectedIndex))
                ) {
                    bestLeIdx = cur
                    bestLeBound = b
                    bestLeLvl = lvl
                }

                INT_LIT_GE -> if (bestGeIdx < 0 || b < bestGeBound ||
                    (b == bestGeBound && preferEquivalent(cur, lvl, bestGeIdx, bestGeLvl, protectedIndex))
                ) {
                    bestGeIdx = cur
                    bestGeBound = b
                    bestGeLvl = lvl
                }

                INT_LIT_NE -> if (bestNeIdx < 0) {
                    bestNeIdx = cur
                    bestNeVal = b
                    bestNeLvl = lvl
                } else if (b != bestNeVal) {
                    return -1
                } else if (preferEquivalent(cur, lvl, bestNeIdx, bestNeLvl, protectedIndex)) {
                    bestNeIdx = cur
                    bestNeLvl = lvl
                }
            }
            cur = nextInGroup[cur]
        }

        if (bestNeIdx >= 0) {
            return reduceGroupWithNe(head, bestLeIdx, bestLeBound, bestGeIdx, bestGeBound, bestNeIdx, bestNeVal,
                protectedIndex)
        }

        // `INT_LIT_LE` has `bestLeBound < Long.MAX_VALUE - 1`, so `bestLeBound + 1L` cannot overflow.
        if (bestLeIdx >= 0 && bestGeIdx >= 0 && bestGeBound <= bestLeBound + 1L) return -1

        return reduceGroupWithoutNe(head, bestLeIdx, bestLeBound, bestGeIdx, bestGeBound, protectedIndex)
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun reduceGroupWithNe(
        head: Int,
        bestLeIdx: Int,
        bestLeBound: Long,
        bestGeIdx: Int,
        bestGeBound: Long,
        bestNeIdx: Int,
        bestNeVal: Long,
        protectedIndex: Int,
    ): Int {
        if (bestLeIdx >= 0 && bestNeVal <= bestLeBound) return -1
        if (bestGeIdx >= 0 && bestNeVal >= bestGeBound) return -1
        var drops = 0
        var cur = head
        while (cur >= 0) {
            if (litKinds[cur] == INT_LIT_EQ && litBounds[cur] == bestNeVal) return -1
            if (cur != bestNeIdx && cur != protectedIndex) {
                dropped[cur] = true
                drops++
            }
            cur = nextInGroup[cur]
        }
        return drops
    }

    @Suppress("LongParameterList")
    private fun reduceGroupWithoutNe(
        head: Int,
        bestLeIdx: Int,
        bestLeBound: Long,
        bestGeIdx: Int,
        bestGeBound: Long,
        protectedIndex: Int,
    ): Int {
        if (!eqBestByVal.isEmpty()) eqBestByVal.clear()
        var drops = 0
        var cur = head
        while (cur >= 0) {
            when (litKinds[cur]) {
                INT_LIT_LE -> if (cur != bestLeIdx && cur != protectedIndex) {
                    dropped[cur] = true
                    drops++
                }

                INT_LIT_GE -> if (cur != bestGeIdx && cur != protectedIndex) {
                    dropped[cur] = true
                    drops++
                }

                INT_LIT_EQ -> {
                    val v = litBounds[cur]
                    val subsumed = (bestLeIdx >= 0 && v <= bestLeBound) || (bestGeIdx >= 0 && v >= bestGeBound)
                    if (subsumed) {
                        if (cur != protectedIndex) {
                            dropped[cur] = true
                            drops++
                        }
                    } else {
                        val prev = eqBestByVal.getOrDefault(v, -1)
                        if (prev < 0) {
                            eqBestByVal.put(v, cur)
                        } else if (preferEquivalent(cur, litLevels[cur], prev, litLevels[prev], protectedIndex)) {
                            if (prev != protectedIndex) {
                                dropped[prev] = true
                                drops++
                            }
                            eqBestByVal.put(v, cur)
                        } else if (cur != protectedIndex) {
                            dropped[cur] = true
                            drops++
                        }
                    }
                }
            }
            cur = nextInGroup[cur]
        }

        val eqCount = eqBestByVal.size
        if (bestLeIdx >= 0 && bestGeIdx >= 0 && eqCount > 0) {
            val gap = bestGeBound.toULong() - bestLeBound.toULong() - 1UL
            if (gap == eqCount.toULong()) return -1
        }
        return drops
    }

    private fun preferEquivalent(
        candidateIdx: Int,
        candidateLvl: Int,
        bestIdx: Int,
        bestLvl: Int,
        protectedIndex: Int,
    ): Boolean = when {
        candidateIdx == protectedIndex -> true
        bestIdx == protectedIndex -> false
        candidateLvl != bestLvl -> candidateLvl < bestLvl
        else -> candidateIdx < bestIdx
    }

    private fun ensureCapacity(size: Int) {
        if (nextInGroup.size >= size) return
        val cap = maxOf(size, nextInGroup.size * 2)
        nextInGroup = IntArray(cap)
        litKinds = ByteArray(cap)
        litBounds = LongArray(cap)
        litLevels = IntArray(cap)
        dropped = BooleanArray(cap)
    }
}
