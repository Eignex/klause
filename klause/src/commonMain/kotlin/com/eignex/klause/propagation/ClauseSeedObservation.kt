package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.ir.Lit

internal class ClauseSeedObservation(private val emit: (String) -> Unit) {
    private var conflicts = 0
    private var pivots = 0
    private var active = false

    fun observe(
        state: PropagationState,
        factorId: Int,
        seed: IntArray,
        level: Int,
        probe: Boolean,
        analyze: () -> ConflictAnalyzer.AnalysisResult,
    ): ConflictAnalyzer.AnalysisResult {
        if (state.factorAt(factorId) !is ClausePropagator) return analyze()
        conflicts++
        if (conflicts > 32) {
            if (conflicts == 33) emit("conflict-cap|$conflicts")
            return analyze()
        }
        val index = factorId - state.baseFactorCount
        val source = if (index < 0) "original" else
            "learned:${state.learnedClauseOrigin(index)}:${state.learnedClausePermanent(index)}"
        pivots = 0
        active = true
        emit("seed|$conflicts|$factorId|$source|$level|${state.undo.size}|$probe|${state.integerRowLearning}|" +
            "${seed.size}|${seed.take(512).joinToString(",") { literal(state, it) }}")
        return try {
            analyze().also { result ->
                val learned = result as? ConflictAnalyzer.AnalysisResult.LearnedConstraint
                emit("result|$conflicts|${result::class.simpleName}|" +
                    "${learned?.backjumpLevel}|${learned?.asserting}|$pivots")
            }
        } finally {
            active = false
        }
    }

    fun pivot(state: PropagationState, variable: Int, reason: IntArray) {
        if (!active) return
        pivots++
        if (pivots > 256) return
        val atom = variable - state.problem.numBoolVars
        val atomTruth = if (atom in 0 until state.atoms.intVar.size) state.atomCurrentTruth(atom) else null
        val history = if (atomTruth == null) "unavailable" else state.observedAtomSources(atom, atomTruth)
        val family = state.factorAttribution?.reasonFamily(reason)
        emit("pivot|$conflicts|$pivots|$variable|$atomTruth|$history|$family|${reason.size}|" +
            reason.take(512).joinToString(",") { literal(state, it) })
    }

    private fun literal(state: PropagationState, lit: Int): String {
        val atom = Lit.variable(lit) - state.problem.numBoolVars
        if (atom !in 0 until state.atoms.intVar.size) return "$lit:bool"
        val variable = state.atoms.intVar[atom]
        val root = state.rootDomains[variable]
        val truth = state.atomCurrentTruth(atom)
        val history = if (truth == null) "unavailable" else state.observedAtomSources(atom, truth)
        return "$lit:$variable:${state.atoms.kind[atom]}:${state.atoms.threshold[atom]}:" +
            "${Lit.isPositive(lit)}:${root.min}:${root.max}:${root.spanOrNull(2)?.size}:$truth:$history"
    }
}
