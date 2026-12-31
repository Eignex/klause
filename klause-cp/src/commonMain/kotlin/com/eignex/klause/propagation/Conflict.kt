package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

private fun PropagationState.factorBoolVars(fid: Int): IntArray = when {
    fid < baseFactorCount -> problem.factors[fid].boolVars
    nativeEngine != null -> nativeEngine.literalsOf(fid - baseFactorCount).litVars()
    else -> {
        val index = fid - baseFactorCount
        val prop = learned.store[index]
        when {
            prop === FlatLearnedClausePropagator ->
                generalLearnedClauses?.literalsCopy(index)?.litVars() ?: emptyIntArray()
            prop is ObjectiveCutoffPropagator -> prop.activeBoolVars
            else -> prop.boolVars
        }
    }
}

internal fun PropagationState.factorIntVars(fid: Int): IntArray = when {
    fid < baseFactorCount && nativeEngine == null ->
        (baseFactors[fid] as? CrossFactorPropagator)?.premiseIntVars ?: problem.factors[fid].intVars
    fid < baseFactorCount -> problem.factors[fid].intVars
    nativeEngine != null -> emptyIntArray()
    else -> {
        val prop = learned.store[fid - baseFactorCount]
        if (prop is ObjectiveCutoffPropagator) prop.activeIntVars else prop.intVars
    }
}

internal fun PropagationState.factorVarsConflictLevels(fid: Int): IntArray {
    if (bindingLearnedFloor >= 0 && objectiveCutoffIndex >= 0 && fid == baseFactorCount + objectiveCutoffIndex) {
        return if (currentLevel > 0) intArrayOf(currentLevel) else emptyIntArray()
    }
    return collectLevelsForVars(factorBoolVars(fid), factorIntVars(fid))
}

// A clause with atom literals lists atom-var ids among its boolVars.
private fun PropagationState.levelForConflict(v: Int, reasons: BooleanReasons): Int =
    if (v < numBoolVars) reasons.levelAt(v) else atomLevelForConflict(v - numBoolVars)

private inline fun PropagationState.maxConflictLevel(count: Int, levelAt: (Int) -> Int): Int {
    // No live level can exceed the number of decisions pushed so far; a stored level
    // above that is a stale advisory left by a pop and must be clamped, or it poisons
    // currentLevel and every pin stamped from it.
    val cap = levelToDecisionVar.size
    var max = 0
    for (index in 0 until count) {
        // With no decisions pushed (root bake, presolve) this skips the O(arity) scan.
        if (max >= cap) return cap
        work++
        val level = levelAt(index)
        if (level > max) max = level
    }
    return minOf(max, cap)
}

internal fun PropagationState.maxLevelForVars(boolVars: IntArray, intVars: IntArray): Int {
    val reasons = booleanReasons
    val bools = boolVars.size
    return maxConflictLevel(bools + intVars.size) { index ->
        if (index < bools) levelForConflict(boolVars[index], reasons) else intLevel[intVars[index - bools]]
    }
}

// Used when a factor fails without setting conflictLevels.
internal fun PropagationState.collectLevelsForVars(boolVars: IntArray, intVars: IntArray): IntArray {
    val reasons = booleanReasons
    val bools = boolVars.size
    return distinctLevels(bools + intVars.size) { index ->
        work++
        if (index < bools) levelForConflict(boolVars[index], reasons) else intLevel[intVars[index - bools]]
    }
}

// Distinct levels above the root that `levelAt` gives for `count` premises.
internal inline fun PropagationState.distinctLevels(count: Int, levelAt: (Int) -> Int): IntArray {
    val levels = levelScratch
    levels.clear()
    for (index in 0 until count) {
        val level = levelAt(index)
        if (level > 0) levels.add(level)
    }
    return if (levels.isEmpty()) emptyIntArray() else levels.toIntArray()
}

internal fun PropagationState.extractConflictBools(levels: IntArray): IntArray =
    collectDecisions(levels) { encoded, out -> if (encoded < numBoolVars) out.add(encoded) }

internal fun PropagationState.extractConflictInts(levels: IntArray): IntArray =
    collectDecisions(levels) { encoded, out ->
        if (encoded >= numBoolVars) out.add(encoded - numBoolVars)
    }

internal fun PropagationState.unsatFrom(conflict: IntArray): PropagationResult.Unsat = PropagationResult.Unsat(
    extractConflictBools(conflict),
    extractConflictInts(conflict),
    conflict,
    extractConflictFactors(),
)

private inline fun PropagationState.collectDecisions(levels: IntArray, collect: (Int, IntHashSet) -> Unit): IntArray {
    if (levels.isEmpty()) return emptyIntArray()
    val out = IntHashSet(levels.size)
    for (lvl in levels) {
        if (lvl <= 0 || lvl > levelToDecisionVar.size) continue
        collect(levelToDecisionVar[lvl - 1], out)
    }
    return out.toIntArray()
}

// Every factor whose firing transitively contributed, walking bool pins and every int narrowing on the current path.
// Empty when no seed was recorded, such as a seed-assumption contradiction that never reached a factor.
internal fun PropagationState.extractConflictFactors(): IntArray {
    if (conflictSeedFactors.isEmpty()) return emptyIntArray()
    val scratch = conflictFactorScratch
    scratch.clear()
    scratch.visitedInts.ensureCapacity(intDomains.size)
    val reasons = booleanReasons
    val frontier = scratch.frontier
    fun addIntReasons(v: Int) {
        // Every incident factor and bound atom sees the same narrowing history during this walk.
        if (!scratch.visitedInts.add(v)) return
        val rMin = intMinReason[v]
        if (rMin >= 0) scratch.add(rMin)
        val rMax = intMaxReason[v]
        if (rMax >= 0) scratch.add(rMax)
        boundHistory.forEachNarrowingFactor(v) { scratch.add(it) }
    }
    fun addVarReasons(v: Int) {
        if (v < numBoolVars) {
            val r = reasons.factorAt(v)
            if (r >= 0) scratch.add(r)
        } else {
            val atomId = v - numBoolVars
            if (atomId < atoms.intVar.size) addIntReasons(atoms.intVar[atomId])
        }
    }
    conflictSeedFactors.forEach { fid ->
        scratch.add(fid)
    }
    var head = 0
    while (head < frontier.size) {
        // Conflicts can name a learned clause as their failing factor; tail ids route like `factorBoolVars`.
        val fid = frontier.get(head++)
        val native = nativeEngine
        if (fid >= baseFactorCount && native == null &&
            learned.store[fid - baseFactorCount] is ObjectiveCutoffPropagator
        ) continue
        if (fid < baseFactorCount && native == null) {
            (baseFactors[fid] as? CrossFactorPropagator)?.premiseFactors?.let { rows ->
                for (row in rows) scratch.add(row)
            }
        }
        if (fid >= baseFactorCount && native != null) {
            val index = fid - baseFactorCount
            for (i in 0 until native.literalCountOf(index)) {
                val r = reasons.factorAt(native.variableOf(index, i))
                if (r >= 0) scratch.add(r)
            }
        } else if (fid >= baseFactorCount && generalLearnedClauses?.isFlatClause(fid - baseFactorCount) == true) {
            val clauses = checkNotNull(generalLearnedClauses)
            val index = fid - baseFactorCount
            for (i in 0 until clauses.literalCountOf(index)) {
                addVarReasons(Lit.variable(clauses.literalOf(index, i)))
            }
        } else if (fid < baseFactorCount && problem.factors[fid] is Clause) {
            val lits = (problem.factors[fid] as Clause).literals
            for (lit in lits) {
                addVarReasons(Lit.variable(lit))
            }
        } else {
            for (v in factorBoolVars(fid)) {
                addVarReasons(v)
            }
        }
        for (v in factorIntVars(fid)) {
            addIntReasons(v)
        }
    }
    return frontier.toIntArray()
}

internal class ConflictFactorScratch {
    private val seen = DynamicBits()
    val visitedInts = GenerationMarks(0)
    val frontier = IntArrayList()

    fun clear() {
        visitedInts.clear()
        for (i in 0 until frontier.size) seen[frontier[i]] = false
        frontier.clear()
    }

    fun add(fid: Int) {
        if (fid >= seen.size || !seen[fid]) {
            seen.set(fid)
            frontier.add(fid)
        }
    }
}

internal fun antecedentsExceptVar(lits: IntArray, start: Int, len: Int, variable: Int): IntArray? {
    if (len <= 1) return null
    val out = IntArray(len - 1)
    var next = 0
    for (k in 0 until len) {
        val lit = lits[start + k]
        if (Lit.variable(lit) != variable) {
            if (next < out.size) out[next++] = lit
        }
    }
    return if (next == out.size) out else out.copyOf(next)
}

@InternalKlauseApi
fun PropagationState.boolAntecedentsOf(variable: Int): IntArray? {
    val raw = booleanReasons.antecedentsAt(variable)
    if (raw != null) return reasonOf(raw)
    val fid = booleanReasons.factorAt(variable)
    if (fid < 0) return null
    nativeEngine?.let { return it.antecedentsForVar(fid, variable) }
    generalLearnedClauses?.antecedentsForVar(fid, variable)?.let { return it }
    if (nativeBaseClauseAt(fid)) {
        val lits = (problem.factors[fid] as Clause).literals
        return antecedentsExceptVar(lits, 0, lits.size, variable)
    }
    return null
}

internal fun PropagationState.nativeClauseLiteralsForReason(fid: Int): IntArray? {
    nativeEngine?.let { native ->
        return if (native.hasClauseAntecedent(fid)) native.clauseLitsCopy(fid) else null
    }
    generalLearnedClauses?.let { clauses ->
        val index = fid - baseFactorCount
        if (clauses.isFlatClause(index) && clauses.literalCountOf(index) > 1) return clauses.literalsCopy(index)
    }
    if (nativeBaseClauseAt(fid)) {
        val lits = (problem.factors[fid] as Clause).literals
        return if (lits.size > 1) lits else null
    }
    return null
}
