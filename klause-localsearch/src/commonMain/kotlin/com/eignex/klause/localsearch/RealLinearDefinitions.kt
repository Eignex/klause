package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntArrayList

// Unconstrained continuous variables uniquely defined by a single linear equality row (such as lowered
// mixed-objective auxiliaries) track their defining row automatically across probes and committed moves.
@InternalKlauseApi
class RealLinearDefinitions private constructor(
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

    private fun visitRows(
        probe: LocalSearchProbe,
        move: Move,
        occurrences: IntArray,
        action: (Int, Int) -> Unit,
    ) {
        for (fid in occurrences) {
            probe.checkWork()
            val r = definedRealForFactor[fid]
            if (r >= 0 && !probe.moveSetsReal(move, r)) action(fid, r)
        }
    }

    fun forEachAffectedByReal(
        state: LocalSearchState,
        move: Move,
        realVar: Int,
        action: (factorId: Int, realVar: Int) -> Unit,
    ) {
        if (readsReal(realVar)) visitRows(state.probe, move, state.projection.realOccurrences[realVar], action)
    }

    fun forEachAffected(
        state: LocalSearchState,
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
        action: (factorId: Int, realVar: Int) -> Unit,
    ) {
        val probe = state.probe
        val projection = state.projection
        probe.forEachInput(
            move, net, affected,
            bool = { if (readsBool(it)) visitRows(probe, move, projection.boolOccurrences[it], action) },
            int = { if (readsInt(it)) visitRows(probe, move, projection.intOccurrences[it], action) },
            real = { forEachAffectedByReal(state, move, it, action) },
        )
    }

    @InternalKlauseApi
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
