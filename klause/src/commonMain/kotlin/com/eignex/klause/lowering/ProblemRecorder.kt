package com.eignex.klause.lowering

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList

// Keeps the clauses a lowering states as the factors of a problem, over Booleans numbered in the order they were asked
// for. A clause of one literal fixes it, and later clauses are stated over what is still open. The clauses that fix
// literals stay, so the recorded ones have the models of all that were stated.
internal class ProblemRecorder(private val control: ExecutionControl) {
    // The size of each clause, then its literals. Wide words state tens of millions of clauses, and an object for each
    // takes several times the memory.
    private val recorded = IntArrayList()
    private var clauseCount = 0

    // The truth value of each variable that a clause fixed.
    private var truths = ByteArray(0)

    var variableCount = 0
        private set

    // The positive literal of a new variable.
    fun allocate(): Int {
        control.polynomialSourceCheckpoint(1)
        if (variableCount > Lit.MAX_VARIABLE) {
            throw PolynomialSourceRepresentationDeclined("Boolean variables exceed representable count")
        }
        if (variableCount == truths.size) {
            truths = truths.copyOf(minOf(truths.size * 2L + 1L, Lit.MAX_BOOL_VARS.toLong()).toInt())
        }
        return Lit.make(variableCount++, true)
    }

    // The constant [literal] was fixed to, where [one] is the true literal, or [literal] itself.
    fun resolve(literal: Int, one: Int): Int = when (truth(literal)) {
        OPEN -> literal
        TRUE -> one
        else -> Lit.negate(one)
    }

    // Answers false when the clauses before this one refute it.
    fun add(literals: IntArray): Boolean {
        control.polynomialSourceCheckpoint(1)
        var open = 0
        for (literal in literals) {
            val truth = truth(literal)
            if (truth == TRUE) return true
            if (truth == OPEN) open++
        }
        if (open == 0) return false
        val kept = if (open == literals.size) literals else openLiterals(literals, open)
        if (open == 1) truths[Lit.variable(kept[0])] = if (Lit.isPositive(kept[0])) TRUE else FALSE
        recorded.add(kept.size)
        recorded.addAll(kept)
        clauseCount++
        return true
    }

    // The recorded clauses in the order they were stated.
    fun factors(): Array<Factor> {
        var next = 0
        return Array(clauseCount) {
            control.polynomialSourceCheckpoint(1)
            val start = next + 1
            next = start + recorded[next]
            Clause(IntArray(next - start) { recorded[start + it] })
        }
    }

    private fun openLiterals(literals: IntArray, count: Int): IntArray {
        val open = IntArray(count)
        var size = 0
        for (literal in literals) if (truth(literal) == OPEN) open[size++] = literal
        return open
    }

    private fun truth(literal: Int): Byte {
        val truth = truths[Lit.variable(literal)]
        return if (Lit.isPositive(literal)) truth else (-truth).toByte()
    }

    private companion object {
        const val OPEN: Byte = 0
        const val TRUE: Byte = 1
        const val FALSE: Byte = -1
    }
}
