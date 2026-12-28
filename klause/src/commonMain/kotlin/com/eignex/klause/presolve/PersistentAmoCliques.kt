package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliquesFromBase
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

// The at-most-one constraints `matrix` states outright, rather than through a knapsack, and the maximal cliques they
// extend to. Under a metered control every step is funded before it runs, and a declined step interrupts the pass.
internal class PersistentAmoCliques(private val matrix: PresolveMatrix, private val control: ExecutionControl) {
    private val meter = control.accounting
    private val grant = control.admission
    private val budget = control.presolveBudget()
    private var declined = false

    val metered: Boolean get() = meter != null

    fun fund(work: Long): Boolean {
        if (meter == null) return true
        val available = grant?.quotaAvailable ?: budget?.remaining()
        if (available != null && work >= available) {
            budget?.activeInvocation?.interrupted = true
            declined = true
            return false
        }
        meter.charge(work)
        return true
    }

    // The literals of which `slot` allows at most one, or null for any other slot. A row that still carries a source
    // factor other than a Cardinality counts only with `rowsOfAnySource`.
    fun literalsOf(slot: Int, rowsOfAnySource: Boolean): Set<Int>? {
        val factor = matrix.factorOrNull(slot)
        if (factor is Clause) {
            if (factor.literals.size != 2) return null
            return hashSetOf(Lit.negate(factor.literals[0]), Lit.negate(factor.literals[1]))
        }
        val origin = matrix.originOrNull(slot)
        if (origin is Cardinality) return if (origin.max == 1) origin.distinctLiterals.toHashSet() else null
        if (origin != null && !rowsOfAnySource) return null
        val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: return null
        if (!isAtMostOne(row)) return null
        val literals = HashSet<Int>(row.size)
        for (k in 0 until row.size) literals.add(Lit.make(Lit.variable(Term.lit(row.refs[k])), row.coeffs[k] > 0L))
        return literals
    }

    // Null when the budget or a stop cut the merge short.
    fun maximalCliques(base: List<Set<Int>>): List<Set<Int>>? {
        val cliques = maximalPersistentAmoCliquesFromBase(
            cliques = base,
            cancellation = control,
            fundWork = if (metered) this::fund else null,
            slotCountForCharge = matrix.liveSlotCount,
        )
        return if (declined || control()) null else cliques
    }

    // The indices of the cliques holding each literal, or null when the budget or a stop cut the index short.
    fun indexByLiteral(cliques: List<Set<Int>>): MutableIntObjectMap<IntArrayList>? {
        val litToCliques = MutableIntObjectMap<IntArrayList>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && control()) return null
            val clique = cliques[ci]
            if (!fund(clique.size * AMO_INDEX_WORK_PER_LITERAL)) return null
            for (lit in clique) litToCliques.getOrPut(lit) { IntArrayList() }.add(ci)
        }
        return litToCliques
    }

    companion object {
        // Whether `row` allows at most one of its literals, reading a coefficient of -1 as the negated literal.
        fun isAtMostOne(row: MatrixRow.LongRow): Boolean {
            if (!row.isUnconditional || !row.isBoolOnly || row.excluded || !row.hasUpper || row.size < 2) return false
            var negCount = 0L
            for (k in 0 until row.size) {
                val c = row.coeffs[k]
                if (c == -1L) negCount++ else if (c != 1L) return false
            }
            return row.upper + negCount == 1L
        }
    }
}
