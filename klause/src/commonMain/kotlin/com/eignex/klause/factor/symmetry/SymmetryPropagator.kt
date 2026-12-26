package com.eignex.klause.factor.symmetry

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.checkFiniteWork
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
        // Int-word budget for cached stabilizer orbits and transversals per search state; levels exceeding the cap
        // recompute their transversal on demand from the retained stabilizer generators without losing deductions.
        const val MAX_CACHED_ORBIT_WORDS = 65_536
    }

    // Position k compares leftVar(k) against its image rightVar(k), both Boolean when isBool(k).
    class Generator(val leftVar: IntArray, val rightVar: IntArray, val isBool: BooleanArray)

    // Permutation degree, `nInt + nBool`.
    private val n: Int = if (unified.isEmpty()) nInt else unified.first().size

    // Static pointwise-stabiliser level for position `index`: `orbit` is `Orb_{S_index}(p_index)`, and
    // `transversal(r)` maps `p_index -> orbit(r)` while fixing every earlier position in `supportOrder`. When a
    // transversal exceeds the memory cache budget, `generatorsBefore` allows recomputing it on demand.
    private class StabilizerLevel(
        val orbit: IntArray,
        val transversal: Array<IntArray>?,
        val generatorsBefore: List<IntArray>?,
    )

    private class CosetFrame(
        val depth: Int,
        val coset: IntArray?,
        var tightenIdx: Int = 0,
        var childIdx: Int = 0,
        var cachedPrefix: IntArray? = null,
    )

    // Value-aware suffix signature over `supportOrder[depth .. m-1]`: unfixed targets keep their variable id while
    // fixed targets collapse to their fixed value, so cosets that only permute equal-value fixed variables collide.
    private class SuffixKey(private val words: LongArray) {
        override fun hashCode(): Int = words.contentHashCode()

        override fun equals(other: Any?): Boolean =
            this === other || (other is SuffixKey && words.contentEquals(other.words))
    }

    private class OrbitCache(state: PropagationState, size: Int, initialGenerators: List<IntArray>) {
        val levels = arrayOfNulls<StabilizerLevel>(size)
        var builtThrough = 0
        var emptyFrom = Int.MAX_VALUE
        var frontierStabilizer: List<IntArray> = initialGenerators
        var words = 0

        // Resumable DFS cursor for work-funded dynamic coset traversal across interruptions.
        val stack = ArrayList<CosetFrame>()
        val seenSuffix = arrayOfNulls<HashSet<SuffixKey>>(size)
        private val ticket = RevInt(state, 0)
        private var lastTicket = 0
        private var paused = false

        val parked: Boolean get() = paused && ticket.value == lastTicket

        fun park() {
            if (parked) return
            // Undo invalidates a suspended fire without retaining its scratch in the undo log.
            ticket.set(++lastTicket)
            paused = true
        }

        fun resetTraversal() {
            stack.clear()
            for (i in seenSuffix.indices) seenSuffix[i]?.clear()
            paused = false
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        val cache = (state.refPayload[factorId] as? OrbitCache)
        val resuming = cache?.parked == true
        if (!resuming) {
            for (g in generators) if (!propagateLexLeader(state, g)) return false
        }
        return orbitalFix(state, factorId, resuming)
    }

    // Dynamic orbital fixing along the active branch trail: at every position `k = supportOrder(index)`, any group
    // element `σ = t ∘ u` that fixes every unfixed prefix position pointwise and maps every fixed prefix position
    // `p` to a variable fixed to the same trail value equalises the prefix under those trail bounds, so `V ≤lex σ(V)`
    // implies `x_k ≤ x_{σ(k)}`. Exploration runs depth-first along the static pointwise-stabiliser chain, deduplicates
    // cosets by their remaining suffix action, charges the solve's finite work budget, and resumes after interruption
    // so no deduction is permanently discarded. After Margot, "Exploiting orbits in symmetric ILP", Math. Program.
    // 98, 2003, https://doi.org/10.1007/s10107-003-0394-6.
    @Suppress("ReturnCount")
    private fun orbitalFix(state: PropagationState, factorId: Int, resuming: Boolean): Boolean {
        if (unified.isEmpty() || supportOrder.isEmpty()) return true
        val cache = (state.refPayload[factorId] as? OrbitCache)
            ?: OrbitCache(state, supportOrder.size, unified).also { state.refPayload[factorId] = it }
        if (!resuming) {
            cache.resetTraversal()
            if (isMonotoneFixed(state)) return true
            cache.stack.add(CosetFrame(depth = 0, coset = null))
        }
        return try {
            val feasible = runCosetDfs(state, cache)
            cache.resetTraversal()
            feasible
        } catch (interrupted: FinitePropagationInterrupted) {
            cache.park()
            throw interrupted
        }
    }

    @Suppress("ReturnCount")
    private fun runCosetDfs(state: PropagationState, cache: OrbitCache): Boolean {
        val stack = cache.stack
        while (stack.isNotEmpty()) {
            val frame = stack[stack.size - 1]
            val depth = frame.depth
            val coset = frame.coset
            if (coset == null && depth >= cache.emptyFrom) {
                stack.removeAt(stack.size - 1)
                continue
            }
            if (isValueInvariantFixedSuffix(state, depth, coset)) {
                stack.removeAt(stack.size - 1)
                continue
            }
            val level = stabilizerLevel(state, cache, depth)
            if (coset == null && depth >= cache.emptyFrom) {
                stack.removeAt(stack.size - 1)
                continue
            }
            val k = supportOrder[depth]
            val kBool = k >= nInt
            val kVar = if (kBool) k - nInt else k
            if (!tightenFrame(state, frame, k, kVar, kBool, level.orbit)) return false
            if (depth + 1 >= supportOrder.size) {
                stack.removeAt(stack.size - 1)
                continue
            }
            val pushed = pushNextChild(state, cache, frame, k, kVar, kBool, level)
            if (!pushed) stack.removeAt(stack.size - 1)
        }
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun tightenFrame(
        state: PropagationState,
        frame: CosetFrame,
        k: Int,
        kVar: Int,
        kBool: Boolean,
        orbit: IntArray,
    ): Boolean {
        val coset = frame.coset
        val depth = frame.depth
        while (frame.tightenIdx < orbit.size) {
            state.checkFiniteWork()
            val gamma = orbit[frame.tightenIdx]
            val j = if (coset == null) gamma else coset[gamma]
            if (j != k) {
                val jBool = j >= nInt
                val jVar = if (jBool) j - nInt else j
                val jHi = hi(state, jVar, jBool)
                if (jHi < hi(state, kVar, kBool)) {
                    val prefix = framePrefix(state, frame, depth)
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
                    val prefix = framePrefix(state, frame, depth)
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
            frame.tightenIdx++
        }
        return true
    }

    private fun framePrefix(state: PropagationState, frame: CosetFrame, depth: Int): IntArray? {
        val coset = frame.coset ?: return null
        return frame.cachedPrefix ?: prefixLits(state, coset, depth).also { frame.cachedPrefix = it }
    }

    // Pushes the next unseen child coset frame at `depth + 1` onto `cache.stack`, returning true if one was pushed.
    // Because `orbit(0) == k`, the identity spine descends first with zero-premise tightenings before exploring
    // equal-value non-identity cosets.
    @Suppress("LongParameterList", "ReturnCount")
    private fun pushNextChild(
        state: PropagationState,
        cache: OrbitCache,
        frame: CosetFrame,
        k: Int,
        kVar: Int,
        kBool: Boolean,
        level: StabilizerLevel,
    ): Boolean {
        val orbit = level.orbit
        val coset = frame.coset
        val nextDepth = frame.depth + 1
        val kLo = lo(state, kVar, kBool)
        val kFixed = kLo == hi(state, kVar, kBool)
        if (!kFixed && coset == null) {
            if (frame.childIdx > 0) return false
            frame.childIdx = orbit.size
            if (nextDepth >= cache.emptyFrom) return false
            cache.stack.add(CosetFrame(depth = nextDepth, coset = null))
            return true
        }
        var transversal: Array<IntArray>? = level.transversal
        while (frame.childIdx < orbit.size) {
            state.checkFiniteWork()
            val r = frame.childIdx
            val gamma = orbit[r]
            if (coset == null && gamma == k) {
                frame.childIdx = r + 1
                if (nextDepth < cache.emptyFrom) {
                    cache.stack.add(CosetFrame(depth = nextDepth, coset = null))
                    return true
                }
                continue
            }
            val img = if (coset == null) gamma else coset[gamma]
            val matches = if (!kFixed) {
                img == k
            } else {
                val imgBool = img >= nInt
                val imgVar = if (imgBool) img - nInt else img
                lo(state, imgVar, imgBool) == kLo && hi(state, imgVar, imgBool) == kLo
            }
            if (!matches) {
                frame.childIdx = r + 1
                continue
            }
            val extended = when {
                coset != null && gamma == k -> coset
                else -> {
                    val trans = transversal ?: recomputeTransversal(state, level, k).also { transversal = it }
                    val u = trans[r]
                    if (coset == null) u else PermutationGroup.compose(coset, u)
                }
            }
            frame.childIdx = r + 1
            if (!admitSuffixAction(state, cache, nextDepth, extended)) continue
            cache.stack.add(CosetFrame(depth = nextDepth, coset = extended))
            return true
        }
        return false
    }

    // When every variable in `supportOrder` is fixed in non-decreasing order per kind, the assignment is already
    // the global lex-minimum of every kind-preserving permutation, so no tightening or conflict is possible.
    private fun isMonotoneFixed(state: PropagationState): Boolean {
        var hasInt = false
        var prevInt = 0L
        var hasBool = false
        var prevBool = 0L
        for (k in supportOrder) {
            val isBool = k >= nInt
            val v = if (isBool) k - nInt else k
            val vLo = lo(state, v, isBool)
            if (vLo != hi(state, v, isBool)) return false
            if (isBool) {
                if (hasBool && vLo < prevBool) return false
                prevBool = vLo
                hasBool = true
            } else {
                if (hasInt && vLo < prevInt) return false
                prevInt = vLo
                hasInt = true
            }
        }
        return true
    }

    // True when every variable in the remaining suffix `R = supportOrder[depth..m-1]` and its image `coset(R)` is
    // fixed to a single value per kind; every deeper comparison is `c <= c`, so the entire subtree is vacuous.
    @Suppress("ReturnCount")
    private fun isValueInvariantFixedSuffix(state: PropagationState, depth: Int, coset: IntArray?): Boolean {
        var hasInt = false
        var intVal = 0L
        var hasBool = false
        var boolVal = 0L
        fun fixedMatches(idx: Int): Boolean {
            val isBool = idx >= nInt
            val v = if (isBool) idx - nInt else idx
            val vLo = lo(state, v, isBool)
            if (vLo != hi(state, v, isBool)) return false
            if (isBool) {
                if (!hasBool) {
                    boolVal = vLo
                    hasBool = true
                }
                return vLo == boolVal
            }
            if (!hasInt) {
                intVal = vLo
                hasInt = true
            }
            return vLo == intVal
        }
        for (r in depth until supportOrder.size) {
            val v = supportOrder[r]
            if (!fixedMatches(v)) return false
            if (coset != null) {
                val img = coset[v]
                if (img != v && !fixedMatches(img)) return false
            }
        }
        return true
    }

    // Skips value-invariant fixed suffixes, cosets indistinguishable from the identity on `supportOrder[depth..m-1]`
    // (mapping every fixed position to a variable fixed to the same value and fixing every unfixed position), and
    // cosets whose value-aware suffix signature was already explored at `depth`.
    @Suppress("ReturnCount")
    private fun admitSuffixAction(state: PropagationState, cache: OrbitCache, depth: Int, perm: IntArray): Boolean {
        if (isValueInvariantFixedSuffix(state, depth, perm)) return false
        val suffixLen = supportOrder.size - depth
        val words = LongArray(2 * suffixLen)
        var differsFromIdentity = false
        for (i in 0 until suffixLen) {
            val v = supportOrder[depth + i]
            val img = perm[v]
            val imgBool = img >= nInt
            val imgVar = if (imgBool) img - nInt else img
            val imgLo = lo(state, imgVar, imgBool)
            if (imgLo == hi(state, imgVar, imgBool)) {
                words[2 * i] = 1L
                words[2 * i + 1] = imgLo
                if (!differsFromIdentity && img != v) {
                    val vBool = v >= nInt
                    val vVar = if (vBool) v - nInt else v
                    if (lo(state, vVar, vBool) != imgLo || hi(state, vVar, vBool) != imgLo) {
                        differsFromIdentity = true
                    }
                }
            } else {
                words[2 * i] = 0L
                words[2 * i + 1] = img.toLong()
                if (img != v) differsFromIdentity = true
            }
        }
        if (!differsFromIdentity) return false
        val seen = cache.seenSuffix[depth] ?: HashSet<SuffixKey>().also { cache.seenSuffix[depth] = it }
        return seen.add(SuffixKey(words))
    }

    private fun recomputeTransversal(state: PropagationState, level: StabilizerLevel, point: Int): Array<IntArray> {
        state.checkFiniteWork()
        val gens = checkNotNull(level.generatorsBefore)
        return PermutationGroup.stabilizerStep(gens, point, n, cap = 0).transversal
    }

    private fun stabilizerLevel(state: PropagationState, cache: OrbitCache, index: Int): StabilizerLevel {
        cache.levels[index]?.let { return it }
        // Advance the static pointwise-stabiliser chain incrementally from `builtThrough` to `index`.
        while (cache.builtThrough <= index) {
            state.checkFiniteWork()
            val pos = cache.builtThrough
            val point = supportOrder[pos]
            val current = cache.frontierStabilizer
            val level = if (current.isEmpty()) {
                if (pos < cache.emptyFrom) cache.emptyFrom = pos
                StabilizerLevel(intArrayOf(point), null, null)
            } else {
                val step = PermutationGroup.stabilizerStep(current, point, n)
                cache.frontierStabilizer = step.stabilizer
                val transversalWords = step.orbit.size.toLong() * n
                val keepTransversal = transversalWords <= MAX_CACHED_ORBIT_WORDS - cache.words
                val retainedTransversal = if (keepTransversal) {
                    cache.words += transversalWords.toInt()
                    step.transversal
                } else {
                    null
                }
                if (step.orbit.size <= MAX_CACHED_ORBIT_WORDS - cache.words) {
                    cache.words += step.orbit.size
                }
                val retainedGens = if (retainedTransversal == null) current else null
                StabilizerLevel(step.orbit, retainedTransversal, retainedGens)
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
