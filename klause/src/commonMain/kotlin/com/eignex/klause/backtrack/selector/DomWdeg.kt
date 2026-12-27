package com.eignex.klause.backtrack.selector

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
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
    private var heap: IndexedMaxHeap? = null
    private var problemRef: Problem? = null
    private var lastSession: PropagationSession? = null
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0
    private val pickSkipBuffer = IntArrayList(16)

    // Conflict bumps that arrive before the first pick has captured the problem.
    private val pendingBumps = IntArrayList(8)

    override val tracksUnassign: Boolean get() = true

    private fun ensureInitialized(session: PropagationSession) {
        val problem = session.problem
        if (heap != null && problemRef === problem) return
        val numBool = problem.numBoolVars
        val numInt = problem.numIntVars
        val h = IndexedMaxHeap(numBool + numInt)
        val projection = session.projection
        for (v in 0 until numBool) h.insert(v, projection.boolOccurrenceCount(v).toDouble())
        for (v in 0 until numInt) h.insert(numBool + v, projection.intOccurrences[v].size.toDouble())
        heap = h
        problemRef = problem
        lastSession = session
        numBoolCached = numBool
        numIntCached = numInt
        if (pendingBumps.size > 0) {
            val numFactors = problem.numFactors
            for (i in 0 until pendingBumps.size) {
                val fid = pendingBumps[i]
                if (fid in 0 until numFactors) applyFactorBump(problem, fid)
            }
            pendingBumps.clear()
        }
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        ensureInitialized(session)
        val h = requireNotNull(heap)
        if (session !== lastSession) {
            lastSession = session
            restoreAllHeapIds(h, numBoolCached + numIntCached)
        }
        return pickByActivityWithDomDivider(
            heap = h,
            session = session,
            numBool = numBoolCached,
            numInt = numIntCached,
            skip = pickSkipBuffer,
        )
    }

    override fun onUnassign(varRef: VarRef) {
        when (varRef) {
            is VarRef.Bool -> onUnassignBool(varRef.varId)
            is VarRef.IntVar -> onUnassignInt(varRef.varId)
        }
    }

    override fun onUnassignBool(varId: Int) {
        val h = heap ?: return
        if (varId in 0 until numBoolCached && !h.contains(varId)) h.restore(varId)
    }

    override fun onUnassignInt(varId: Int) {
        val h = heap ?: return
        if (varId in 0 until numIntCached) {
            val id = numBoolCached + varId
            if (!h.contains(id)) h.restore(id)
        }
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
        val h = heap ?: return
        val factor = problem.factors[fid]
        if (factor is Clause && !factor.tautological) {
            for (lit in factor.literals) {
                val b = Lit.variable(lit)
                h.updateKey(b, h.keyOf(b) + 1.0)
            }
        } else {
            for (b in factor.boolVars) h.updateKey(b, h.keyOf(b) + 1.0)
        }
        for (i in factor.intVars) {
            val id = numBoolCached + i
            h.updateKey(id, h.keyOf(id) + 1.0)
        }
    }
}
