package com.eignex.klause.backtrack.selector

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.DecisionHeap
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random

// Domain-over-weighted-degree (Boussemart, Hemery, Lecoutre and Sais, "Boosting Systematic Search by
// Weighting Constraints", ECAI 2004, pp. 146–150): `wdeg(v) / dom(v)`, where each factor in a conflict's
// propagation-graph attribution gains weight 1. Weights persist across restarts.
internal class DomWdeg :
    VariableSelector,
    SelectorConfigKeyed,
    PrimitiveUnassignSelector {

    override fun fresh() = DomWdeg()

    override fun configKey(): Any = "DomWdeg"

    // Keyed on `wdeg(v)`; the dom(v) divider applies at pick time.
    private var tier: DecisionHeap? = null
    private var problemRef: Problem? = null
    private var numBoolCached: Int = 0
    private val pickSkipBuffer = IntArrayList(16)

    // Conflict bumps that arrive before the first pick has captured the problem.
    private val pendingBumps = IntArrayList(8)

    override val tracksUnassign: Boolean get() = true

    private fun tierFor(session: PropagationSession): DecisionHeap {
        val problem = session.problem
        val numBool = session.numBoolVars
        val numInt = problem.numIntVars
        val existing = tier
        if (existing != null && problemRef === problem) {
            if (numBool == numBoolCached) return existing
            if (numInt == 0 && numBool > numBoolCached) {
                numBoolCached = numBool
                return existing.grownTo(numBool).also { tier = it }
            }
        }
        val h = IndexedMaxHeap(numBool + numInt)
        val projection = session.projection
        for (v in 0 until minOf(numBool, problem.numBoolVars)) {
            h.insert(v, projection.boolOccurrenceCount(v).toDouble())
        }
        for (v in problem.numBoolVars until numBool) h.insert(v, 0.0)
        for (v in 0 until numInt) h.insert(numBool + v, projection.intOccurrences[v].size.toDouble())
        val built = DecisionHeap(h, 0, numBool, numInt, session.branchingState)
        tier = built
        problemRef = problem
        numBoolCached = numBool
        if (pendingBumps.size > 0) {
            val numFactors = problem.numFactors
            for (i in 0 until pendingBumps.size) {
                val fid = pendingBumps[i]
                if (fid in 0 until numFactors) applyFactorBump(problem, fid)
            }
            pendingBumps.clear()
        }
        return built
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val tier = tierFor(session)
        tier.adopt(session.branchingState)
        return tier.pickPerValue(session, pickSkipBuffer)
    }

    override fun onUnassign(varRef: VarRef) {
        tier?.offer(varRef)
    }

    override fun onUnassignBool(varId: Int) {
        tier?.offerBool(varId)
    }

    override fun onUnassignInt(varId: Int) {
        tier?.offerInt(varId)
    }

    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
        val problem = problemRef
        for (fid in unsat.conflictFactors) {
            if (problem == null) {
                pendingBumps.add(fid)
            } else if (fid in 0 until problem.numFactors) {
                applyFactorBump(problem, fid)
            }
        }
    }

    private fun applyFactorBump(problem: Problem, fid: Int) {
        val tier = tier ?: return
        val factor = problem.factors[fid]
        if (factor is Clause && !factor.tautological) {
            for (lit in factor.literals) tier.raiseBool(Lit.variable(lit), 1.0)
        } else {
            for (b in factor.boolVars) tier.raiseBool(b, 1.0)
        }
        for (i in factor.intVars) tier.raiseInt(i, 1.0)
    }
}
