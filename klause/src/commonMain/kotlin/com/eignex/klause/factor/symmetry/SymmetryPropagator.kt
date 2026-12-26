package com.eignex.klause.factor.symmetry

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.util.PermutationGroup
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

// At every search node enforces the lex-leader predicate `V ≤lex σ(V)` for each generator. The lex-minimum of
// every orbit satisfies it for every group element, so each predicate is a sound symmetry break and at least one
// representative per orbit survives.
//
// Generators are kind-preserving, so each lex position compares a variable against its image of the same kind.
// The filtering is the `α`/`β` lex rule (α = first undecided position, β = start of the forced `≥` suffix) of
// Frisch, Hnich, Kiziltan, Miguel and Walsh, "Propagation algorithms for lexicographic ordering constraints",
// Artificial Intelligence 170(10), 2006, https://doi.org/10.1016/j.artint.2006.03.002, generalised over typed
// positions: a Boolean reads as the domain `[0,1]`, so a bound tightening at a Boolean position is a pin.
internal class SymmetryPropagator(
    private val generators: List<Generator>,
    private val unified: List<IntArray>,
    private val nInt: Int,
    private val supportOrder: IntArray,
) : Propagator {

    private companion object {
        const val MAX_CACHED_ORBIT_WORDS = 65_536
    }

    // Position k compares leftVar(k) against its image rightVar(k), both Boolean when isBool(k).
    class Generator(val leftVar: IntArray, val rightVar: IntArray, val isBool: BooleanArray)

    // Permutation degree, `nInt + nBool`.
    private val n: Int = if (unified.isEmpty()) nInt else unified.first().size

    private class OrbitCache(size: Int) {
        val frontiers = arrayOfNulls<IntArray>(size)
        var words = 0
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        for (g in generators) if (!propagateLexLeader(state, g)) return false
        return orbitalFix(state, factorId)
    }

    // Orbital fixing: the lex-leader implies `x_k ≤ x_j` for every `j` in the orbit of `k` under the pointwise
    // stabiliser of the positions preceding `k`, since an element fixing those positions equalises the prefix.
    // Applied at the first unfixed position, it prunes with the whole group's stabiliser structure rather than
    // only the propagated generators. After Margot, "Exploiting orbits in symmetric ILP", Math. Program. 98,
    // 2003, https://doi.org/10.1007/s10107-003-0394-6.
    @Suppress("ReturnCount")
    private fun orbitalFix(state: PropagationState, factorId: Int): Boolean {
        if (unified.isEmpty()) return true
        val cache = (state.refPayload[factorId] as? OrbitCache)
            ?: OrbitCache(supportOrder.size).also { state.refPayload[factorId] = it }
        for (index in supportOrder.indices) {
            val k = supportOrder[index]
            val kBool = k >= nInt
            val kVar = if (kBool) k - nInt else k
            if (lo(state, kVar, kBool) == hi(state, kVar, kBool)) {
                continue
            }
            val orbit = frontierOrbit(cache, index)
            for (j in orbit) {
                if (j == k) continue
                val jBool = j >= nInt
                val jVar = if (jBool) j - nInt else j
                // x_k ≤ x_j: tighten x_k's max down to x_j's max, and x_j's min up to x_k's min.
                if (!tightenHi(
                        state,
                        kVar,
                        kBool,
                        hi(state, jVar, jBool),
                        boundReason(state, jVar, jBool, upper = true),
                    )
                ) {
                    state.propagatorFailures[this] = orbitalConflictReason(state, kVar, kBool, jVar, jBool)
                    return false
                }
                if (!tightenLo(
                        state,
                        jVar,
                        jBool,
                        lo(state, kVar, kBool),
                        boundReason(state, kVar, kBool, upper = false),
                    )
                ) {
                    state.propagatorFailures[this] = orbitalConflictReason(state, kVar, kBool, jVar, jBool)
                    return false
                }
            }
            return true // only the frontier position; deeper positions resolve as it fixes
        }
        return true
    }

    private fun frontierOrbit(cache: OrbitCache, index: Int): IntArray {
        // The group and prefix positions are immutable; the trail only selects which frontier is reached.
        cache.frontiers[index]?.let { return it }
        val orbit = PermutationGroup.orbitUnderStabilizer(
            unified, supportOrder.copyOf(index), supportOrder[index], n,
        ).toIntArray()
        if (orbit.size <= MAX_CACHED_ORBIT_WORDS - cache.words) {
            cache.frontiers[index] = orbit
            cache.words += orbit.size
        }
        return orbit
    }

    private fun boundLit(state: PropagationState, v: Int, isBool: Boolean, upper: Boolean): Int = if (isBool) {
        val value = state.boolValues[v]
        when {
            upper && value == false -> Lit.make(v, true)
            !upper && value == true -> Lit.make(v, false)
            else -> Lit.NONE
        }
    } else {
        val d = state.intDomains[v]
        val root = state.rootDomains[v]
        when {
            upper && d.max < root.max -> Lit.make(state.atomVarLe(v, d.max), false)
            !upper && d.min > root.min -> Lit.make(state.atomVarGe(v, d.min), false)
            else -> Lit.NONE
        }
    }

    private fun boundReason(state: PropagationState, v: Int, isBool: Boolean, upper: Boolean): IntArray? {
        val lit = boundLit(state, v, isBool, upper)
        return if (lit == Lit.NONE) null else intArrayOf(lit)
    }

    private fun orbitalConflictReason(
        state: PropagationState,
        kVar: Int,
        kBool: Boolean,
        jVar: Int,
        jBool: Boolean,
    ): IntArray {
        val loLit = boundLit(state, kVar, kBool, upper = false)
        val hiLit = boundLit(state, jVar, jBool, upper = true)
        return when {
            loLit != Lit.NONE && hiLit != Lit.NONE -> intArrayOf(loLit, hiLit)
            loLit != Lit.NONE -> intArrayOf(loLit)
            hiLit != Lit.NONE -> intArrayOf(hiLit)
            else -> emptyIntArray()
        }
    }

    // Returns a recorded orbital-fixing contradiction when present, otherwise finds the generator whose
    // fixed-equal prefix forces `V >lex σ(V)` with no equal-tail rescue and cites the prefix and scanned suffix;
    // every surviving solution has `V ≤lex σ(V)`, so the clause is entailed.
    @Suppress("ReturnCount", "NestedBlockDepth")
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        state.propagatorFailures[this]?.let { return it }
        for (g in generators) {
            val len = g.leftVar.size
            val a = skipFixedEqual(state, g, 0)
            if (a == len) continue
            if (hi(state, g.leftVar[a], g.isBool[a]) < lo(state, g.rightVar[a], g.isBool[a])) continue
            val i = firstExceeding(state, g, a)
            if (i < len && equalRunStart(state, g, a, i) == a) return reason(state, g, a, i, strictHere = true)
        }
        return null
    }

    // The first position from [from] whose sides are not pinned to a common value.
    private fun skipFixedEqual(state: PropagationState, g: Generator, from: Int): Int {
        var a = from
        while (a < g.leftVar.size) {
            val low = lo(state, g.leftVar[a], g.isBool[a])
            if (low != hi(state, g.leftVar[a], g.isBool[a]) || low != lo(state, g.rightVar[a], g.isBool[a]) ||
                low != hi(state, g.rightVar[a], g.isBool[a])
            ) {
                break
            }
            a++
        }
        return a
    }

    // The first position from [from] whose left side must exceed its right side, or the length when there is none.
    private fun firstExceeding(state: PropagationState, g: Generator, from: Int): Int {
        var i = from
        while (i < g.leftVar.size && lo(state, g.leftVar[i], g.isBool[i]) <= hi(state, g.rightVar[i], g.isBool[i])) i++
        return i
    }

    // The most significant position of the run before [end] in which no left side can be below its right side.
    private fun equalRunStart(state: PropagationState, g: Generator, from: Int, end: Int): Int {
        for (b in end - 1 downTo from) {
            if (lo(state, g.leftVar[b], g.isBool[b]) != hi(state, g.rightVar[b], g.isBool[b])) return b + 1
        }
        return from
    }

    private fun propagateLexLeader(state: PropagationState, g: Generator): Boolean {
        val len = g.leftVar.size
        var a = 0
        while (true) {
            a = skipFixedEqual(state, g, a)
            if (a == len) return true // whole sequence forced equal: V = σ(V) satisfies ≤lex
            if (hi(state, g.leftVar[a], g.isBool[a]) < lo(state, g.rightVar[a], g.isBool[a])) return true

            // β is the most significant index from which the suffix is forced x ≥ y.
            val i = firstExceeding(state, g, a)
            // Equal length, non-strict: without an exceeding position the tail may stay equal.
            val b = if (i == len) Int.MAX_VALUE else equalRunStart(state, g, a, i)
            if (b <= a) return false

            val strictHere = b == a + 1
            val laLo = lo(state, g.leftVar[a], g.isBool[a])
            val raHi = hi(state, g.rightVar[a], g.isBool[a])
            val newLeftHi = if (strictHere) raHi - 1 else raHi
            val newRightLo = if (strictHere) laLo + 1 else laLo
            val ant = reason(state, g, a, i, strictHere)
            if (!tightenHi(state, g.leftVar[a], g.isBool[a], newLeftHi, ant)) return false
            if (!tightenLo(state, g.rightVar[a], g.isBool[a], newRightLo, ant)) return false

            // Re-examine α after the tightening.
            if (hi(state, g.leftVar[a], g.isBool[a]) < lo(state, g.rightVar[a], g.isBool[a])) return true
            if (skipFixedEqual(state, g, a) == a) return true
            a++
        }
    }

    private fun lo(state: PropagationState, v: Int, isBool: Boolean): Long =
        if (isBool) (if (state.boolValues[v] == true) 1L else 0L) else state.intDomains[v].min

    private fun hi(state: PropagationState, v: Int, isBool: Boolean): Long =
        if (isBool) (if (state.boolValues[v] == false) 0L else 1L) else state.intDomains[v].max

    private fun tightenHi(state: PropagationState, v: Int, isBool: Boolean, newHi: Long, ant: IntArray?): Boolean =
        if (isBool) (newHi >= 1 || state.pinBool(v, false, ant)) else state.tightenIntMax(v, newHi, ant)

    private fun tightenLo(state: PropagationState, v: Int, isBool: Boolean, newLo: Long, ant: IntArray?): Boolean =
        if (isBool) (newLo <= 0 || state.pinBool(v, true, ant)) else state.tightenIntMin(v, newLo, ant)

    // The fixed-equal prefix, the α pair and, when strict, the scanned suffix. A superset is sound.
    private fun reason(state: PropagationState, g: Generator, a: Int, scanStop: Int, strictHere: Boolean): IntArray? {
        val intVars = IntArrayList()
        val boolVars = IntArrayList()
        fun add(pos: Int) {
            if (g.isBool[pos]) {
                boolVars.add(g.leftVar[pos])
                boolVars.add(g.rightVar[pos])
            } else {
                intVars.add(g.leftVar[pos])
                intVars.add(g.rightVar[pos])
            }
        }
        for (j in 0 until a) add(j)
        add(a)
        if (strictHere) {
            val last = minOf(scanStop, g.leftVar.size - 1)
            for (j in a + 1..last) add(j)
        }
        val intPart = state.composeIntVarAtomAntecedents(intVars)
        val out = IntArrayList()
        if (intPart != null) out.addAll(intPart)
        for (k in 0 until boolVars.size) {
            val v = boolVars[k]
            val value = state.boolValues[v] ?: continue
            out.add(Lit.make(v, !value))
        }
        return if (out.size == 0) null else out.toIntArray()
    }
}
