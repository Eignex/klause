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

    // Position k compares leftVar(k) against its image rightVar(k), both Boolean when isBool(k).
    class Generator(val leftVar: IntArray, val rightVar: IntArray, val isBool: BooleanArray)

    // Permutation degree, `nInt + nBool`.
    private val n: Int = if (unified.isEmpty()) nInt else unified.first().size

    // Static pointwise-stabiliser level for position `index`: `orbit` is `Orb_{S_index}(p_index)`, and
    // `transversal(r)` (when retained within the cache budget) maps `p_index -> orbit(r)` while fixing every
    // earlier position in `supportOrder`.
    private class StabilizerLevel(
        val orbit: IntArray,
        val transversal: Array<IntArray>?,
    )

    private class OrbitCache(size: Int, initialGenerators: List<IntArray>) {
        val levels = arrayOfNulls<StabilizerLevel>(size)
        var builtThrough = 0
        var emptyFrom = Int.MAX_VALUE
        var frontierStabilizer: List<IntArray> = initialGenerators
        var words = 0
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        for (g in generators) if (!propagateLexLeader(state, g)) return false
        return orbitalFix(state, factorId)
    }

    // Dynamic orbital fixing along the active branch trail: at every position `k = supportOrder(index)`, any group
    // element `σ = t ∘ u` that fixes every unfixed prefix position pointwise and maps every fixed prefix position
    // `p` to a variable fixed to the same trail value equalises the prefix under those trail bounds, so `V ≤lex σ(V)`
    // implies `x_k ≤ x_{σ(k)}`. Continuing past unfixed positions with the static pointwise stabiliser and carrying
    // equal-value coset representatives keeps deeper orbits active under out-of-order branching while producing
    // sound LCG conflict and deduction clauses. After Margot, "Exploiting orbits in symmetric ILP", Math. Program.
    // 98, 2003, https://doi.org/10.1007/s10107-003-0394-6.
    @Suppress("ReturnCount")
    private fun orbitalFix(state: PropagationState, factorId: Int): Boolean {
        if (unified.isEmpty() || supportOrder.isEmpty()) return true
        val cache = (state.refPayload[factorId] as? OrbitCache)
            ?: OrbitCache(supportOrder.size, unified).also { state.refPayload[factorId] = it }
        // `null` stands for the identity coset representative without allocating an identity array.
        var cosets = ArrayList<IntArray?>(4).apply { add(null) }
        for (index in supportOrder.indices) {
            if (index >= cache.emptyFrom && cosets.size == 1) break
            val level = stabilizerLevel(cache, index)
            if (index >= cache.emptyFrom && cosets.size == 1) break
            val k = supportOrder[index]
            val kBool = k >= nInt
            val kVar = if (kBool) k - nInt else k
            if (!tightenOrbitalLevel(state, index, k, kVar, kBool, level.orbit, cosets)) return false
            if (index + 1 < supportOrder.size) {
                cosets = advanceCosets(state, k, kVar, kBool, level, cosets)
            }
        }
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun tightenOrbitalLevel(
        state: PropagationState,
        index: Int,
        k: Int,
        kVar: Int,
        kBool: Boolean,
        orbit: IntArray,
        cosets: List<IntArray?>,
    ): Boolean {
        for (cosetIdx in cosets.indices) {
            val coset = cosets[cosetIdx]
            var cachedPrefix: IntArray? = null
            for (gammaIdx in orbit.indices) {
                val gamma = orbit[gammaIdx]
                val j = if (coset == null) gamma else coset[gamma]
                if (j == k) continue
                val jBool = j >= nInt
                val jVar = if (jBool) j - nInt else j
                val jHi = hi(state, jVar, jBool)
                if (jHi < hi(state, kVar, kBool)) {
                    val prefix = if (coset == null) {
                        null
                    } else {
                        cachedPrefix ?: prefixLits(state, coset, index).also { cachedPrefix = it }
                    }
                    if (!tightenHi(
                            state,
                            kVar,
                            kBool,
                            jHi,
                            orbitalBoundReason(state, prefix, jVar, jBool, upper = true),
                        )
                    ) {
                        state.propagatorFailures[this] =
                            orbitalConflictReason(state, prefix, kVar, kBool, jVar, jBool)
                        return false
                    }
                }
                val kLo = lo(state, kVar, kBool)
                if (kLo > lo(state, jVar, jBool)) {
                    val prefix = if (coset == null) {
                        null
                    } else {
                        cachedPrefix ?: prefixLits(state, coset, index).also { cachedPrefix = it }
                    }
                    if (!tightenLo(
                            state,
                            jVar,
                            jBool,
                            kLo,
                            orbitalBoundReason(state, prefix, kVar, kBool, upper = false),
                        )
                    ) {
                        state.propagatorFailures[this] =
                            orbitalConflictReason(state, prefix, kVar, kBool, jVar, jBool)
                        return false
                    }
                }
            }
        }
        return true
    }

    // Advances the active coset representatives from `index` to `index + 1`. An unfixed `k` keeps only extensions
    // fixing `k` pointwise (`t(γ) == k`); a fixed `k = val` keeps extensions mapping `k` onto any variable fixed
    // to the same `val` on the trail.
    @Suppress("LongParameterList")
    private fun advanceCosets(
        state: PropagationState,
        k: Int,
        kVar: Int,
        kBool: Boolean,
        level: StabilizerLevel,
        cosets: ArrayList<IntArray?>,
    ): ArrayList<IntArray?> {
        val kLo = lo(state, kVar, kBool)
        val kFixed = kLo == hi(state, kVar, kBool)
        if (!kFixed && cosets.size == 1) return cosets
        val next = ArrayList<IntArray?>(minOf(cosets.size * 2, SYMMETRY_MAX_DYNAMIC_ORBIT_COSETS))
        next.add(null)
        val orbit = level.orbit
        val transversal = level.transversal
        if (!kFixed) {
            for (c in 1 until cosets.size) {
                if (next.size >= SYMMETRY_MAX_DYNAMIC_ORBIT_COSETS) break
                val t = cosets[c] ?: continue
                if (t[k] == k) {
                    next.add(t)
                } else if (transversal != null) {
                    for (r in orbit.indices) {
                        if (t[orbit[r]] == k) {
                            next.add(PermutationGroup.compose(t, transversal[r]))
                            break
                        }
                    }
                }
            }
            return next
        }
        for (c in cosets.indices) {
            if (next.size >= SYMMETRY_MAX_DYNAMIC_ORBIT_COSETS) break
            val t = cosets[c]
            for (r in orbit.indices) {
                if (next.size >= SYMMETRY_MAX_DYNAMIC_ORBIT_COSETS) break
                val gamma = orbit[r]
                if (t == null && gamma == k) continue
                val img = if (t == null) gamma else t[gamma]
                val imgBool = img >= nInt
                val imgVar = if (imgBool) img - nInt else img
                if (lo(state, imgVar, imgBool) != kLo || hi(state, imgVar, imgBool) != kLo) continue
                val extended = when {
                    t == null -> transversal?.get(r)
                    gamma == k -> t
                    transversal != null -> PermutationGroup.compose(t, transversal[r])
                    else -> null
                } ?: continue
                next.add(extended)
            }
        }
        return next
    }

    private fun stabilizerLevel(cache: OrbitCache, index: Int): StabilizerLevel {
        cache.levels[index]?.let { return it }
        // Advance the static pointwise-stabiliser chain incrementally from `builtThrough` to `index`.
        while (cache.builtThrough <= index) {
            val pos = cache.builtThrough
            val point = supportOrder[pos]
            val current = cache.frontierStabilizer
            val level = if (current.isEmpty()) {
                if (pos < cache.emptyFrom) cache.emptyFrom = pos
                StabilizerLevel(intArrayOf(point), null)
            } else {
                val step = PermutationGroup.stabilizerStep(current, point, n)
                cache.frontierStabilizer = step.stabilizer
                val transversalWords = step.orbit.size.toLong() * n
                val keepTransversal = transversalWords <= SYMMETRY_MAX_CACHED_ORBIT_WORDS - cache.words
                val retainedTransversal = if (keepTransversal) {
                    cache.words += transversalWords.toInt()
                    step.transversal
                } else {
                    null
                }
                if (step.orbit.size <= SYMMETRY_MAX_CACHED_ORBIT_WORDS - cache.words) {
                    cache.words += step.orbit.size
                }
                StabilizerLevel(step.orbit, retainedTransversal)
            }
            cache.levels[pos] = level
            cache.builtThrough = pos + 1
        }
        return checkNotNull(cache.levels[index])
    }

    // For each moved prefix position `p = supportOrder(r)` with `r < index`, `x_p >= val` and `x_{perm(p)} <= val`
    // together with `V ≤lex perm(V)` force `x_p == x_{perm(p)}` by induction over `r`.
    private fun prefixLits(state: PropagationState, perm: IntArray, index: Int): IntArray {
        val out = IntArrayList()
        for (r in 0 until index) {
            val p = supportOrder[r]
            val img = perm[p]
            if (img == p) continue
            val pBool = p >= nInt
            val pVar = if (pBool) p - nInt else p
            val imgBool = img >= nInt
            val imgVar = if (imgBool) img - nInt else img
            addUnique(out, boundLit(state, pVar, pBool, upper = false))
            addUnique(out, boundLit(state, imgVar, imgBool, upper = true))
        }
        return if (out.isEmpty()) emptyIntArray() else out.toIntArray()
    }

    private fun addUnique(out: IntArrayList, lit: Int) {
        if (lit == Lit.NONE) return
        for (i in 0 until out.size) if (out[i] == lit) return
        out.add(lit)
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

    private fun orbitalBoundReason(
        state: PropagationState,
        prefix: IntArray?,
        v: Int,
        isBool: Boolean,
        upper: Boolean,
    ): IntArray? {
        val lit = boundLit(state, v, isBool, upper)
        if (prefix == null || prefix.isEmpty()) {
            return if (lit == Lit.NONE) null else intArrayOf(lit)
        }
        if (lit == Lit.NONE || prefix.contains(lit)) return prefix
        val combined = IntArray(prefix.size + 1)
        prefix.copyInto(combined)
        combined[prefix.size] = lit
        return combined
    }

    @Suppress("LongParameterList")
    private fun orbitalConflictReason(
        state: PropagationState,
        prefix: IntArray?,
        kVar: Int,
        kBool: Boolean,
        jVar: Int,
        jBool: Boolean,
    ): IntArray {
        val loLit = boundLit(state, kVar, kBool, upper = false)
        val hiLit = boundLit(state, jVar, jBool, upper = true)
        if (prefix == null || prefix.isEmpty()) {
            return when {
                loLit != Lit.NONE && hiLit != Lit.NONE -> intArrayOf(loLit, hiLit)
                loLit != Lit.NONE -> intArrayOf(loLit)
                hiLit != Lit.NONE -> intArrayOf(hiLit)
                else -> emptyIntArray()
            }
        }
        val out = IntArrayList(prefix.size + 2)
        for (lit in prefix) out.add(lit)
        addUnique(out, loLit)
        addUnique(out, hiLit)
        return out.toIntArray()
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
