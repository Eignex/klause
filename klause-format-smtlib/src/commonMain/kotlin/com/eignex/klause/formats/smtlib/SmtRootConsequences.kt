package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// What the recorded statements say in every model without a choice between cases. It takes longer than [SmtRootFacts]
// alone, so only a term that has no meaning without its value asks for it.
internal class SmtRootConsequences(
    private val session: SmtTermSession,
    private val recorder: ProblemRecorder,
    private val facts: SmtRootFacts,
) {
    fun numberOf(term: SmtTerm): BigFraction? = facts.numberOf(term)

    // States each literal that a clause leaves alone, and the truth of each comparison of known numbers. Answers
    // whether there was any, which can settle further terms.
    fun stateLiterals(): Boolean {
        val settled = IntArrayList()
        recorder.forEachRow { row, guard, relation, strict ->
            if (guard != Lit.NONE) {
                val truth = facts.truthOf(guard) ?: facts.truthOf(row, relation, strict)
                if (truth != null) settled.add(if (truth) guard else Lit.negate(guard))
            }
        }
        recorder.forEachClause { clause ->
            val last = lastOpen(clause)
            if (last != Lit.NONE) settled.add(last)
        }
        for (index in 0 until settled.size) session.assertRootClause(listOf(session.boolTermOf(settled[index])))
        return settled.size > 0
    }

    // The only literal of [clause] that can hold, or [Lit.NONE] when the clause has more or holds already.
    private fun lastOpen(clause: IntArray): Int {
        var last = Lit.NONE
        for (literal in clause) {
            val truth = facts.truthOf(literal)
            if (truth == true || (truth == null && last != Lit.NONE)) return Lit.NONE
            if (truth == null) last = literal
        }
        return last
    }
}
