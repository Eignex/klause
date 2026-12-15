package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList

internal object CoverColumnDominance {
    private const val MAX_COLUMNS = 200_000
    private const val MAX_INDEX_WORK = 1_000_000L
    private const val MAX_COMPARE_WORK = 1_000_000L
    private const val COMPARE_WORK_PER_ENTRY = 16L

    // A visit is a few array reads, cheaper than one poll of the presolve stop chain, so the scan meter
    // admits visits from a reservation and polls the stop once per block.
    private class Work(private val cancellation: ExecutionControl) : AutoCloseable {
        private val scan = ScanMeter(cancellation)
        private var remaining = MAX_INDEX_WORK
        private var comparisonCredit = 0L

        fun visit(): Boolean {
            if (remaining == 0L || !scan.visit(1L)) return false
            remaining--
            comparisonCredit++
            return true
        }

        fun admitCosts(costs: Map<Int, Long>): Boolean {
            val indexedPositive = costs.indexedPositiveBooleanWeight()
            if (indexedPositive != null) {
                if (!visit() || !indexedPositive) return false
                // Fund comparisons from the prepared index independently of the first positive column's position.
                comparisonCredit += costs.size - 1L
                return true
            }
            for (cost in costs.values) {
                if (!visit()) return false
                if (cost > 0L) return true
            }
            return false
        }

        fun beginComparisons(): Boolean {
            remaining = minOf(MAX_COMPARE_WORK, comparisonCredit * COMPARE_WORK_PER_ENTRY)
            return scan.check()
        }

        fun check(): Boolean = scan.check()

        // A scan stopped by its reservation never polled the stop, which is what records the interruption.
        override fun close() {
            scan.close()
            if (scan.stopped) cancellation()
        }
    }

    private class Column {
        var clauseCount = 0
        var signature = 0L
        var anchor = -1
    }

    fun pins(
        problem: Problem,
        costs: Map<Int, Long>,
        cancellation: ExecutionControl,
        occurrenceIndex: (() -> PresolveOccurrenceIndex?)? = null,
    ): List<Factor> {
        if (costs.isEmpty() || problem.numBoolVars > MAX_COLUMNS || cancellation()) return emptyList()
        return Work(cancellation).use { work -> pins(problem, costs, work, occurrenceIndex) }
    }

    private fun pins(
        problem: Problem,
        costs: Map<Int, Long>,
        work: Work,
        occurrenceIndex: (() -> PresolveOccurrenceIndex?)?,
    ): List<Factor> {
        if (!work.admitCosts(costs)) return emptyList()
        val occurrences = if (occurrenceIndex == null) {
            null
        } else {
            if (!work.check()) return emptyList()
            occurrenceIndex() ?: return emptyList()
        }
        val cachedReaders = occurrences?.booleanReaders()
        val readers = cachedReaders ?: occurrences?.newBooleanReaders()
            ?: BooleanPresolveReaders(problem.factors.asList(), problem.numBoolVars)
        val eligible = BooleanArray(problem.numBoolVars) { true }
        val columns = arrayOfNulls<Column>(problem.numBoolVars)
        val root = (problem as? BakedProblem)?.rootDeductions as? PropagationResult.Implied
        for (v in eligible.indices) {
            if (!work.visit()) return emptyList()
            if (root?.boolValueOrNull(v) != null) eligible[v] = false
        }
        for (i in 0 until readers.slotCount) {
            if (!work.visit()) return emptyList()
            val factor = readers.factor(i) ?: continue
            val clause = factor as? Clause
            var cover = clause != null && clause.literals.size > 1
            if (clause != null) {
                for (lit in clause.literals) {
                    if (!work.visit()) return emptyList()
                    if (!Lit.isPositive(lit) || Lit.variable(lit) >= eligible.size) cover = false
                }
            }
            for (v in factor.boolVars) {
                if (!work.visit()) return emptyList()
                if (cachedReaders == null) readers.record(v, i)
                if (cover) {
                    val width = checkNotNull(clause).literals.size
                    val column = columns[v] ?: Column().also { columns[v] = it }
                    column.clauseCount++
                    column.signature = column.signature or (1L shl (i and 63))
                    val anchor = column.anchor
                    if (anchor < 0 || width < (readers.factor(anchor) as Clause).literals.size) column.anchor = i
                } else {
                    eligible[v] = false
                }
            }
        }
        if (!work.beginComparisons()) return emptyList()
        if (cachedReaders == null) occurrences?.retainBooleanReaders(readers)
        val pins = ArrayList<Factor>()
        for (x in columns.indices) {
            if (!work.visit()) break
            val column = columns[x] ?: continue
            val cost = costs[x] ?: 0L
            if (!eligible[x] || cost <= 0L) continue
            val anchor = readers.factor(column.anchor) as Clause
            val clauses = checkNotNull(readers.rows(x))
            for (lit in anchor.literals) {
                if (!work.visit()) return pins
                val y = Lit.variable(lit)
                val otherCost = costs[y] ?: 0L
                if (!eligible[y] || otherCost < 0L || cost <= otherCost) continue
                val other = checkNotNull(columns[y])
                if (column.clauseCount > other.clauseCount ||
                    (column.signature and other.signature) != column.signature
                ) {
                    continue
                }
                when (containsAll(checkNotNull(readers.rows(y)), clauses, readers, work)) {
                    null -> return pins

                    false -> continue

                    true -> {
                        // Strictly cheaper replacements form an acyclic chain. Its last column
                        // covers every clause of each predecessor, even when intermediate columns pin.
                        pins.add(Clause(intArrayOf(Lit.make(x, false))))
                        break
                    }
                }
            }
        }
        return pins
    }

    private fun containsAll(
        superset: IntArrayList,
        subset: IntArrayList,
        readers: BooleanPresolveReaders,
        work: Work,
    ): Boolean? {
        var i = 0
        for (j in 0 until subset.size) {
            if (!work.visit()) return null
            val clause = subset[j]
            if (readers.factor(clause) == null) continue
            while (i < superset.size && superset[i] < clause) {
                if (!work.visit()) return null
                i++
            }
            if (i == superset.size || superset[i] != clause) return false
        }
        return true
    }
}
