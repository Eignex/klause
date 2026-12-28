package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Classical 1UIP clause resolvent (L. Zhang, C. F. Madigan, M. W. Moskewicz, S. Malik, "Efficient Conflict
// Driven Learning in a Boolean Satisfiability Solver", ICCAD 2001, https://doi.org/10.1109/ICCAD.2001.968634).
// It shares the ReasonGraph level and antecedent view with the pivot scan and minimizer.
internal class ClauseResolvent(private val state: PropagationState, private val graph: ReasonGraph) :
    ConflictResolvent {

    // Reads through the shared ReasonGraph so its atom-level memo is reused.
    private val minimizer = ClauseMinimizer(state, graph)

    // Scratch is grown once; loops bound by `universe` because a buffer may exceed it after a deeper earlier
    // conflict. Per-variable state: 0 = unseen, 1 = live frontier at currentLevel, 2 = closed (either resolved out
    // as a pivot or already added to `learned` from a shallower level). Re-ingesting a resolved variable would let
    // the 1UIP loop ping-pong forever (and grow `bumpIntVars` until OOM), so the guard stays.
    private var universe = 0
    internal var varState = ByteArray(0)
        private set

    // The VSIDS bump set: every variable seen while walking the implication graph.
    override val bumpBoolVars = IntArrayList()
    override val bumpIntVars = IntArrayList()

    // Fallback frontier for seen atoms materialized mid-analysis and so off the pin trail, scanned in
    // O(frontier) rather than over all atoms. A superset of the seen atoms, so the scan re-checks `isFrontier`.
    override val offTrailFrontier = IntArrayList()

    // Literals waiting to be folded in. Draining an explicit list keeps substituting an order literal for its
    // premises free of recursion depth however long the derived-reason chain gets.
    private val pending = IntArrayList()

    // Order literals already resolved through by substitution this analysis — the closed role for
    // variables that have no frontier slot. Keyed by var id rather than indexed by `universe` because
    // building a derived reason materialises atoms, so ids grow past the universe the analysis started
    // with.
    private val substituted = IntHashSet()

    // Dedup set for literals materialized past `universe` in mixed integer/Boolean models. Pure-Boolean conflicts
    // never touch this set because `varState` already deduplicates every variable in O(1).
    private val litsInLearned = IntHashSet()

    // Reused because a conflict is on the hot path; `finalizeResult` copies it out.
    private val learned = IntArrayList()
    private var distinctLevelStamp = emptyIntArray()
    private var distinctLevelEpoch = 0
    private val distinctLevelScratch = IntArrayList()

    // 1UIP terminates when resolving a pivot drops this to zero.
    private var currentLevelCount = 0

    override val liveAtCurrentLevel: Int get() = currentLevelCount

    override fun isFrontier(v: Int): Boolean = varState[v] == STATE_FRONTIER

    override fun reset(universe: Int) {
        // Clear only the variables touched by the previous conflict instead of scanning the full universe.
        val states = varState
        for (i in 0 until bumpBoolVars.size) states[bumpBoolVars[i]] = STATE_UNSEEN
        for (i in 0 until offTrailFrontier.size) states[offTrailFrontier[i]] = STATE_UNSEEN
        this.universe = universe
        if (varState.size < universe) varState = ByteArray(maxOf(universe, varState.size * 2))
        if (!offTrailFrontier.isEmpty()) offTrailFrontier.clear()
        if (!pending.isEmpty()) pending.clear()
        if (!substituted.isEmpty()) substituted.clear()
        if (!litsInLearned.isEmpty()) litsInLearned.clear()
        bumpBoolVars.clear()
        if (!bumpIntVars.isEmpty()) bumpIntVars.clear()
        currentLevelCount = 0
        learned.clear()
    }

    override fun resolveOut(pivot: Int) {
        varState[pivot] = STATE_CLOSED
        currentLevelCount--
    }

    override fun addAsserting(pivot: Int) {
        val lit = uipLit(pivot)
        if (state.problem.numIntVars == 0) {
            learned.add(lit)
        } else {
            addLearned(lit)
        }
    }

    // Every literal reaches the clause through here on mixed models, keeping `litsInLearned` exact.
    private fun addLearned(lit: Int) {
        learned.add(lit)
        litsInLearned.add(lit)
    }

    private fun uipLit(pivot: Int): Int {
        val numBoolVars = state.problem.numBoolVars
        return if (pivot < numBoolVars) {
            val dense = state.assignments.denseTruth
            val pinned = if (dense != null) {
                val code = dense[pivot].toInt()
                if (code == 0) error("UIP bool var $pivot unpinned")
                code == 2
            } else {
                state.boolValues[pivot] ?: error("UIP bool var $pivot unpinned")
            }
            Lit.make(pivot, !pinned)
        } else {
            val atomId = pivot - numBoolVars
            val holds = state.atomCurrentTruth(atomId) ?: error("UIP atom $atomId undetermined")
            Lit.make(pivot, !holds)
        }
    }

    // Current-level literals join the frontier; lower-level ones go straight to the clause.
    override fun resolve(reason: IntArray, currentLevel: Int) = resolveSlice(reason, 0, reason.size, currentLevel)

    internal fun resolvePureBoolLiteral(lit: Int, currentLevel: Int) {
        val v = Lit.variable(lit)
        val states = varState
        if (states[v] != STATE_UNSEEN) return
        val reasons = state.booleanReasons
        val denseLevels = reasons.denseLevels
        val lvl = denseLevels?.get(v) ?: reasons.levelAt(v)
        if (lvl <= state.bindingTop) return
        bumpBoolVars.add(v)
        if (lvl == currentLevel) {
            states[v] = STATE_FRONTIER
            currentLevelCount++
        } else {
            states[v] = STATE_CLOSED
            val denseTruth = state.assignments.denseTruth
            val truth = if (denseTruth != null) denseTruth[v] == 2.toByte() else state.boolValueAt(v)
            learned.add(Lit.make(v, !truth))
        }
    }

    internal fun resolvePureBoolSlice(data: IntArray, start: Int, end: Int, currentLevel: Int) {
        val reasons = state.booleanReasons
        val denseLevels = reasons.denseLevels
        val denseTruth = state.assignments.denseTruth
        val states = varState
        val bindingTop = state.bindingTop
        for (i in start until end) {
            val v = Lit.variable(data[i])
            if (states[v] != STATE_UNSEEN) continue
            val lvl = denseLevels?.get(v) ?: reasons.levelAt(v)
            if (lvl <= bindingTop) continue
            bumpBoolVars.add(v)
            if (lvl == currentLevel) {
                states[v] = STATE_FRONTIER
                currentLevelCount++
            } else {
                states[v] = STATE_CLOSED
                val truth = if (denseTruth != null) denseTruth[v] == 2.toByte() else state.boolValueAt(v)
                learned.add(Lit.make(v, !truth))
            }
        }
    }

    fun resolveSlice(data: IntArray, start: Int, end: Int, currentLevel: Int) {
        if (state.problem.numIntVars == 0) {
            resolvePureBoolSlice(data, start, end, currentLevel)
            return
        }
        val numBoolVars = state.problem.numBoolVars
        val bindingTop = state.bindingTop
        val states = varState
        for (i in start until end) pending.add(data[i])
        while (pending.size > 0) {
            val lit = pending.last()
            pending.truncateTo(pending.size - 1)
            val v = Lit.variable(lit)
            if (v >= numBoolVars && substituteOffTrail(v, currentLevel)) continue
            if (v >= universe) {
                // An order literal materialised mid-analysis that `substituteOffTrail` could not resolve
                // through. It has no frontier slot, so keep the literal in the clause as a leaf (deduped
                // via `litsInLearned`): adding a literal only weakens the clause, while dropping it would
                // silently strengthen the nogood past what was derived.
                if (!litsInLearned.contains(lit)) {
                    addLearned(lit)
                    if (graph.levelOf(v) == currentLevel) currentLevelCount++
                }
                continue
            }
            // Skip both already-frontier variables and variables already resolved out or added to `learned`.
            if (states[v] != STATE_UNSEEN) continue
            val lvl = graph.levelOf(v)
            if (lvl <= bindingTop) continue
            if (v < numBoolVars) {
                bumpBoolVars.add(v)
            } else {
                bumpIntVars.add(state.atoms.intVar[v - numBoolVars])
                offTrailFrontier.add(v) // frontier atom — candidate for the 1UIP atom-pivot scan
            }
            if (lvl == currentLevel) {
                states[v] = STATE_FRONTIER
                currentLevelCount++
            } else {
                states[v] = STATE_CLOSED
                if (v < numBoolVars) {
                    val pinned = state.boolValues[v] ?: error("seen var $v not pinned")
                    addLearned(Lit.make(v, !pinned))
                } else {
                    val atomId = v - numBoolVars
                    val holds = state.atomCurrentTruth(atomId)
                        ?: error("ingest atom $atomId at lower level undetermined")
                    addLearned(Lit.make(v, !holds))
                }
            }
        }
    }

    // An order literal materialized after its bound crossed never went on the pin trail, so the driver would
    // reach it only after the whole trail, past the facts its reason cites, which would then recur as already
    // resolved and cost the clause its literals. Resolving it where it is cited puts its premises below the
    // citing literal. A decision move gives no reason, and literals below the conflict level stay leaves.
    private fun substituteOffTrail(v: Int, currentLevel: Int): Boolean {
        val atomId = v - state.problem.numBoolVars
        if (atomId >= state.atoms.intVar.size || state.atoms.lvl[atomId] >= 0) return false
        if (substituted.contains(v)) return true
        if (graph.levelOf(v) != currentLevel) return false
        val premises = state.atomAntecedentsDerived(atomId) ?: return false
        substituted.add(v)
        bumpIntVars.add(state.atoms.intVar[atomId])
        pending.addAll(premises)
        return true
    }

    override fun drainFrontier() {
        val numBoolVars = state.problem.numBoolVars
        val states = varState
        val pureBool = state.problem.numIntVars == 0
        for (v in 0 until universe) {
            if (states[v] != STATE_FRONTIER) continue
            val lit: Int = if (v < numBoolVars) {
                val pinned = state.boolValues[v] ?: continue
                Lit.make(v, !pinned)
            } else {
                val atomId = v - numBoolVars
                val holds = state.atomCurrentTruth(atomId) ?: continue
                Lit.make(v, !holds)
            }
            if (pureBool) {
                learned.add(lit)
            } else if (!litsInLearned.contains(lit)) {
                addLearned(lit)
            }
        }
    }

    override fun finalizeResult(currentLevel: Int): ConflictAnalyzer.AnalysisResult =
        minimizedLearned(learned, currentLevel)

    // A clause another resolvent derived, finished as this one finishes its own. The minimizer needs only that the
    // clause is implied and every literal is false on the frozen path, with a level and antecedents from the shared
    // graph; it keeps its own marks and protects the clause's highest-level literals. Null leaves the clause as
    // derived: a literal that is not false, or that materialized past the analysis universe, has no place in that
    // graph. Literals at or below the binding top are dropped as this resolvent never admits them; they hold for the
    // binding's lifetime, which bounds a clause learned inside it.
    fun finishDerived(literals: IntArray, currentLevel: Int): ConflictAnalyzer.AnalysisResult.Learned? {
        val universeSize = graph.universeSize()
        val clause = IntArrayList(literals.size)
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (v >= universeSize || !state.litFalse(lit)) return null
            if (graph.levelOf(v) > state.bindingTop) clause.add(lit)
        }
        return minimizedLearned(clause, currentLevel)
    }

    private fun minimizedLearned(clause: IntArrayList, currentLevel: Int): ConflictAnalyzer.AnalysisResult.Learned {
        val denseLevels = graph.denseLevels
        // Protect the clause's own highest level rather than only `currentLevel`: when every literal sits below
        // `currentLevel`, that highest literal is the asserting one and must survive minimization.
        var highest = 0
        for (i in 0 until clause.size) {
            val v = Lit.variable(clause[i])
            val lvl = if (denseLevels != null) denseLevels[v] else graph.levelOf(v)
            if (lvl > highest) highest = lvl
        }
        val minimized = minimizer.reduce(clause, if (highest > 0) highest else currentLevel)
        val levels = distinctLevelsOf(minimized, denseLevels)
        // A proper 1UIP clause carries exactly one literal at the conflict level; that lone literal becomes the
        // unit-asserting literal after the backjump. A clause whose literals all sit below the conflict level
        // was already false lower down, where propagation missed it; it asserts in the same way from its own
        // highest level. A clause that rests on several literals at its highest level is not unit after any
        // backjump, so the engine must not try to assert it.
        var top = 0
        var atTop = 0
        var backjump = 0
        for (i in 0 until minimized.size) {
            val v = Lit.variable(minimized[i])
            val lvl = if (denseLevels != null) denseLevels[v] else graph.levelOf(v)
            if (lvl > top) {
                backjump = top
                top = lvl
                atTop = 1
            } else if (lvl == top) {
                atTop++
            } else if (lvl > backjump) {
                backjump = lvl
            }
        }
        return ConflictAnalyzer.AnalysisResult.Learned(
            minimized.toIntArray(),
            backjump,
            levels.size,
            levels,
            asserting = top > 0 && atTop == 1,
        )
    }

    private fun distinctLevelsOf(learned: IntArrayList, denseLevels: IntArray?): IntArray {
        if (learned.size == 0) return emptyIntArray()
        var stamp = ++distinctLevelEpoch
        if (stamp == 0) {
            distinctLevelStamp.fill(0)
            stamp = 1
            distinctLevelEpoch = 1
        }
        val scratch = distinctLevelScratch
        scratch.clear()
        for (i in 0 until learned.size) {
            val v = Lit.variable(learned[i])
            val lvl = if (denseLevels != null) denseLevels[v] else graph.levelOf(v)
            if (lvl >= 0) {
                if (lvl >= distinctLevelStamp.size) {
                    distinctLevelStamp = distinctLevelStamp.copyOf(maxOf(lvl + 1, distinctLevelStamp.size * 2))
                }
                if (distinctLevelStamp[lvl] != stamp) {
                    distinctLevelStamp[lvl] = stamp
                    scratch.add(lvl)
                }
            }
        }
        val out = scratch.toIntArray()
        out.sort()
        return out
    }

    internal companion object {
        const val STATE_UNSEEN: Byte = 0
        const val STATE_FRONTIER: Byte = 1
        const val STATE_CLOSED: Byte = 2
    }
}
