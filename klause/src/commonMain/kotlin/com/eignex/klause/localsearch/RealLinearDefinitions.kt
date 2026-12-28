package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntArrayList

// Unconstrained continuous variables uniquely defined by a single linear equality row (such as lowered
// mixed-objective auxiliaries) track their defining row automatically across probes and committed moves.
internal class RealLinearDefinitions private constructor(
    private val definedRealForFactor: IntArray,
    private val factorForReal: IntArray,
    private val readsBoolArr: BooleanArray,
    private val readsIntArr: BooleanArray,
    private val readsRealArr: BooleanArray,
) {
    fun readsBool(v: Int): Boolean = readsBoolArr[v]
    fun readsInt(v: Int): Boolean = readsIntArr[v]
    fun readsReal(r: Int): Boolean = readsRealArr[r]
    fun isDefiningFactor(fid: Int): Boolean = definedRealForFactor[fid] >= 0

    // The factor whose row fixes `r`, or -1.
    fun definingFactor(r: Int): Int = factorForReal[r]

    fun forEachAffectedByReal(
        state: LocalSearchState,
        move: Move,
        realVar: Int,
        action: (factorId: Int, realVar: Int) -> Unit,
    ) {
        if (!readsRealArr[realVar]) return
        for (fid in state.projection.realOccurrences[realVar]) {
            val r = definedRealForFactor[fid]
            if (r >= 0 && !moveSetsReal(move, r)) action(fid, r)
        }
    }

    fun forEachAffected(
        state: LocalSearchState,
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
        action: (factorId: Int, realVar: Int) -> Unit,
    ) {
        fun visitOccurrences(occurrences: IntArray) {
            for (fid in occurrences) {
                val r = definedRealForFactor[fid]
                if (r >= 0 && !moveSetsReal(move, r)) action(fid, r)
            }
        }
        fun visitPart(part: Move) {
            when (part) {
                is Move.BoolFlip -> if (readsBoolArr[part.varId]) {
                    visitOccurrences(state.projection.boolOccurrences[part.varId])
                }
                is Move.IntSet -> if (readsIntArr[part.varId]) {
                    visitOccurrences(state.projection.intOccurrences[part.varId])
                }
                is Move.RealSet -> if (readsRealArr[part.varId]) {
                    visitOccurrences(state.projection.realOccurrences[part.varId])
                }
                is Move.Compound -> for (sub in part.parts) visitPart(sub)
            }
        }
        visitPart(move)
        if (net != null && affected != null) {
            for (position in 0 until affected.size) {
                val node = net.node(affected[position])
                if (node.outIsBool) {
                    if (readsBoolArr[node.out]) visitOccurrences(state.projection.boolOccurrences[node.out])
                } else if (readsIntArr[node.out]) {
                    visitOccurrences(state.projection.intOccurrences[node.out])
                }
            }
        }
    }

    companion object {
        fun detect(
            problem: Problem,
            projection: LocalSearchProblem,
            factors: Array<out Invariant>,
        ): RealLinearDefinitions? {
            if (problem.numRealVars == 0) return null
            val definedRealForFactor = IntArray(problem.numFactors) { -1 }
            val factorForReal = IntArray(problem.numRealVars) { -1 }
            var found = 0
            for (r in 0 until problem.numRealVars) {
                if (problem.realLower[r].isFinite() || problem.realUpper[r].isFinite()) continue
                val occ = projection.realOccurrences[r]
                if (occ.size != 1) continue
                val fid = occ[0]
                if (definedRealForFactor[fid] >= 0) continue
                val inv = factors[fid] as? FloatLinearInvariant ?: continue
                if (!inv.canDefineReal(r)) continue
                definedRealForFactor[fid] = r
                factorForReal[r] = fid
                found++
            }
            if (found == 0) return null
            val readsBool = BooleanArray(problem.numBoolVars)
            val readsInt = BooleanArray(problem.numIntVars)
            val readsReal = BooleanArray(problem.numRealVars)
            for (fid in definedRealForFactor.indices) {
                val defined = definedRealForFactor[fid]
                if (defined < 0) continue
                val factor = problem.factors[fid]
                for (v in factor.boolVars) readsBool[v] = true
                for (v in factor.intVars) readsInt[v] = true
                for (rv in factor.variables.reals) if (rv != defined) readsReal[rv] = true
            }
            return RealLinearDefinitions(definedRealForFactor, factorForReal, readsBool, readsInt, readsReal)
        }
    }
}

private fun moveSetsReal(move: Move, realVar: Int): Boolean = when (move) {
    is Move.RealSet -> move.varId == realVar
    is Move.Compound -> move.parts.any { moveSetsReal(it, realVar) }
    else -> false
}
