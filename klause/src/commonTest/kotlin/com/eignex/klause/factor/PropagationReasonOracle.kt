package com.eignex.klause.factor

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.solution.Sample
import kotlin.test.assertTrue

object PropagationReasonOracle {

    enum class Outcome { NARROWING_FAILED, UNCHANGED, DEDUCTION, CONFLICT }

    // narrow tightens at decision level 1 before factor 0 propagates; a failed propagation checks the
    // conflict clause instead, since an omitted premise there lets learning prune solutions.

    fun assertReasonsImply(
        problem: Problem,
        label: String,
        allowReasonlessRootConflict: Boolean = false,
        narrow: (PropagationState) -> Boolean,
    ): Outcome {
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        if (!narrow(state)) return Outcome.NARROWING_FAILED
        val before = Array(problem.numIntVars) { state.intDomains[it] }
        val boolsBefore = Array(problem.numBoolVars) { state.boolValues[it] }
        state.currentFactor = 0
        if (!state.factorAt(0).propagate(state, 0)) {
            ConflictReasonOracle.assertEntailed(problem, state, 0, label, allowReasonlessRootConflict)
            return Outcome.CONFLICT
        }
        val solutions by lazy {
            FactorPropagationOracle.enumerateSat(problem, label, null)
        }
        var deduced = false
        for (b in 0 until problem.numBoolVars) {
            val value = state.boolValues[b] ?: continue
            if (boolsBefore[b] != null) continue
            deduced = true
            val reason = state.reasonOf(state.boolAntecedents[b])
            for (s in solutions) {
                val implied = s.bools[b] == value ||
                    (reason ?: IntArray(0)).any { lit -> litTrueUnder(problem, state, lit, s) }
                assertTrue(
                    implied,
                    "$label: pinning b$b=$value rests on ${reason?.map { describe(state, problem, it) }}, " +
                        "which a solution ${s.bools.toList()} ${s.ints.toList()} satisfies with b$b=${s.bools[b]}",
                )
            }
        }
        for (v in 0 until problem.numIntVars) {
            val after = state.intDomains[v]
            for (k in values(before[v])) {
                if (k in after) continue
                deduced = true
                val (recorded, holds) = when {
                    k < after.min -> state.intMinAntecedents[v] to { s: Sample -> s.ints[v] >= after.min }
                    k > after.max -> state.intMaxAntecedents[v] to { s: Sample -> s.ints[v] <= after.max }
                    else -> state.holeReasonFor(v, k) to { s: Sample -> s.ints[v] != k }
                }
                val reason = state.reasonOf(recorded)
                for (s in solutions) {
                    val implied = holds(s) ||
                        (reason ?: IntArray(0)).any { lit -> litTrueUnder(problem, state, lit, s) }
                    assertTrue(
                        implied,
                        "$label: removing $k from x$v rests on ${reason?.map { describe(state, problem, it) }}, " +
                            "which a solution ${s.ints.toList()} satisfies with x$v = ${s.ints[v]}",
                    )
                }
            }
        }
        return if (deduced) Outcome.DEDUCTION else Outcome.UNCHANGED
    }

    private fun values(d: IntDomain): List<Long> = (d.min..d.max).filter { it in d }

    private fun litTrueUnder(problem: Problem, state: PropagationState, lit: Int, s: Sample): Boolean =
        ConflictReasonOracle.litTrueUnder(problem, state, lit, s)

    private fun describe(state: PropagationState, problem: Problem, lit: Int): String {
        val v = Lit.variable(lit)
        if (v < problem.numBoolVars) return "b$v=${Lit.isPositive(lit)}"
        val atom = v - problem.numBoolVars
        val op = when (state.atoms.kind[atom]) {
            AtomKind.GE -> ">="
            AtomKind.LE -> "<="
            AtomKind.EQ -> "="
        }
        val text = "x${state.atoms.intVar[atom]} $op ${state.atoms.threshold[atom]}"
        return if (Lit.isPositive(lit)) text else "not($text)"
    }
}
