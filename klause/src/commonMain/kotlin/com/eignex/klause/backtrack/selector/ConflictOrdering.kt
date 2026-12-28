package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.arrays.emptyLongArray
import kotlin.random.Random

// Conflict-Ordering Search (Gay, Hartert, Lecoutre and Schaus, "Conflict Ordering Search for Scheduling
// Problems", CP 2015, https://doi.org/10.1007/978-3-319-23219-5_10): picks the unpinned variable with the
// most recent conflict stamp; never-stamped variables fall through to `base`. Stamps persist across
// restarts, since the conflict structure is a property of the constraint network.
internal class ConflictOrdering(private val base: VariableSelector) :
    VariableSelector,
    SelectorConfigKeyed,
    SelectorNeeds,
    PrimitiveUnassignSelector {
    private val primitiveUnassign = base.primitiveUnassignOrNull()

    override val needsConflictFactors: Boolean get() = base.needsConflictFactors()
    override val needsPropagationImplied: Boolean get() = base.needsPropagationImplied()

    override fun fresh() = ConflictOrdering(base.fresh())

    override fun configKey(): Any = listOf("ConflictOrdering", base.configKey())

    private var counter: Long = 0
    private var boolStamp: LongArray = emptyLongArray()
    private var intStamp: LongArray = emptyLongArray()

    private fun ensureSized(numBool: Int, numInt: Int) {
        if (boolStamp.size < numBool) boolStamp = boolStamp.copyOf(numBool)
        if (intStamp.size < numInt) intStamp = intStamp.copyOf(numInt)
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val problem = session.problem
        ensureSized(session.numBoolVars, problem.numIntVars)
        return session.highestOpenVariable(minScore = 1L, boolScore = { boolStamp[it] }, intScore = { intStamp[it] })
            ?: base.pick(session, rng)
    }

    override fun onConflict(varRef: VarRef) {
        counter++
        stamp(varRef)
        base.onConflict(varRef)
    }

    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
        counter++
        for (b in unsat.conflictBools) {
            growBool(b)
            boolStamp[b] = counter
        }
        for (i in unsat.conflictInts) {
            growInt(i)
            intStamp[i] = counter
        }
        stamp(varRef)
        base.onConflict(varRef, unsat)
    }

    private fun stamp(varRef: VarRef) {
        when (varRef) {
            is VarRef.Bool -> {
                growBool(varRef.varId)
                boolStamp[varRef.varId] = counter
            }

            is VarRef.IntVar -> {
                growInt(varRef.varId)
                intStamp[varRef.varId] = counter
            }
        }
    }

    private fun growBool(id: Int) {
        if (id >= boolStamp.size) boolStamp = boolStamp.copyOf((id + 1).coerceAtLeast(8))
    }
    private fun growInt(id: Int) {
        if (id >= intStamp.size) intStamp = intStamp.copyOf((id + 1).coerceAtLeast(8))
    }

    override fun onCommit(varRef: VarRef) = base.onCommit(varRef)
    override fun onPropagation(implied: PropagationResult.Implied) = base.onPropagation(implied)
    override fun onRestart() = base.onRestart()
    override fun onSolution(snapshot: Sample) = base.onSolution(snapshot)
    override val tracksUnassign: Boolean get() = base.tracksUnassign
    override fun onUnassign(varRef: VarRef) = base.onUnassign(varRef)
    override fun onUnassignBool(varId: Int) {
        val primitive = primitiveUnassign
        if (primitive != null) primitive.onUnassignBool(varId) else base.onUnassign(VarRef.Bool(varId))
    }
    override fun onUnassignInt(varId: Int) {
        val primitive = primitiveUnassign
        if (primitive != null) primitive.onUnassignInt(varId) else base.onUnassign(VarRef.IntVar(varId))
    }
}
