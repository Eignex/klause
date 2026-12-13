package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.IndexedIntegerRows
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveOccurrenceIndex
import com.eignex.klause.presolve.equivalentLinear
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs

// The contracting counterpart of [AffineSingletons]: given a definition `y = B + Σ_j A_j·x_j`, a row containing
// the whole sub-sum at a common multiplier `k` has `k·Σ_j A_j·x_j` replaced by `k·y`, shrinking its arity. The
// definition is retained, so the rewrite is solution-set preserving and needs no reconstruction.
internal object LinearSubSumAggregation {

    // A density optimisation only, so skipping it on giant models is sound.
    private const val MAX_FACTORS = 200_000
    private const val MAX_SCAN_WORK = 1_000_000L
    private const val SCAN_WORK_PER_TERM = 8L
    private const val CANCEL_POLL_MASK = 63L

    private class Work(val cancellation: ExecutionControl) {
        private var visits = 0L
        private var candidateWork = 0L
        private var candidateLimit = Long.MAX_VALUE
        private var stopped = false

        fun visit(countCandidate: Boolean = true): Boolean {
            if (stopped) return false
            if ((visits and CANCEL_POLL_MASK) == 0L && cancellation()) {
                stopped = true
                return false
            }
            if (countCandidate) {
                if (candidateWork >= candidateLimit) {
                    stopped = true
                    return false
                }
                candidateWork++
            }
            visits++
            cancellation.charge(1L)
            return true
        }

        fun boundScan(terms: Long, workPerTerm: Long = SCAN_WORK_PER_TERM) {
            candidateWork = 0L
            candidateLimit = minOf(MAX_SCAN_WORK, workPerTerm * terms)
        }

        fun canScan(estimate: Long): Boolean = estimate <= candidateLimit - candidateWork
    }

    private class ColumnWork {
        val rows = IntArrayList(0)
        var termVisits = 0L
            private set

        fun add(row: Int, width: Int) {
            rows.add(row)
            termVisits += 1L + 2L * width
        }
    }

    private class IndexedReaderCost(private val index: IndexedIntegerRows) {
        private var slots = 0L

        // Counting repeated requests gives an upper bound without storing another set of columns.
        fun include(variable: Int) {
            slots += index.readerCount(variable).toLong().coerceAtMost(Long.MAX_VALUE - slots)
        }

        fun within(collectionWork: Long): IndexedIntegerRows? = index.takeIf { slots <= collectionWork }
    }

    private class RowReaders(
        private val index: IndexedIntegerRows?,
        private val width: (Int, Long) -> Int,
    ) {
        private val columns = MutableIntObjectMap<ColumnWork>()

        fun column(v: Int, work: Work): ColumnWork? {
            columns[v]?.let { return it }
            val bucket = ColumnWork()
            index?.forEach(v, { if (!work.visit(countCandidate = false)) return null }) { id, coefficient ->
                val terms = width(id, coefficient)
                if (terms > 0) bucket.add(id, terms)
            }
            return bucket.also { columns.put(v, it) }
        }

        fun record(rowCount: Int, rowAt: (Int) -> Linear?, work: Work): Boolean {
            for (id in 0 until rowCount) {
                if (!work.visit()) return false
                val row = rowAt(id) ?: continue
                val constants = checkNotNull(row.integerConstants)
                for (term in row.vars.indices) {
                    if (!work.visit()) return false
                    val terms = width(id, constants.coeff(term))
                    if (terms > 0) columns.getOrPut(row.vars[term]) { ColumnWork() }.add(id, terms)
                }
            }
            return true
        }
    }

    // `y = b + Σ form(x_j)·x_j`; [defIndex] keeps the equality from being rewritten against itself.
    private class Definition(val defIndex: Int, val y: Int, val b: Long, val form: Map<Int, Long>)

    private const val MAX_SPARSE_WIDTH = 4096
    private const val MAX_RATIOS = 8
    private const val MAX_SCALE = 4L
    private const val SPARSE_WORK_PER_TERM = 128L

    private class SparseRow(val linear: Linear, val terms: Map<Int, Long>, val magnitude: Long)

    fun sparsificationEligible(factorCount: Int): Boolean = factorCount <= MAX_FACTORS

    fun sparsifyRows(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        occurrences: PresolveOccurrenceIndex? = null,
    ): PassDelta {
        if (problem.semantics.relaxesRows(0)) return PassDelta()
        if (!sparsificationEligible(problem.factors.size) || cancellation()) return PassDelta()
        val work = Work(cancellation)
        val factors = problem.factors
        val indexedCost = occurrences?.retainedIntegerRows(factors)?.let(::IndexedReaderCost)
        val rows = arrayOfNulls<SparseRow>(factors.size)
        val equalities = IntArrayList()
        var termsInRows = 0L
        for (i in rows.indices) {
            if (!work.visit()) return PassDelta()
            val linear = factors[i].equivalentLinear() ?: continue
            val constants = linear.integerConstants ?: continue
            if (linear.vars.size > MAX_SPARSE_WIDTH || constants.bound !in -OVERFLOW_GUARD..OVERFLOW_GUARD) continue
            val equalityReaders = indexedCost.takeIf { linear.op == LinearOp.EQ }
            val terms = LinkedHashMap<Int, Long>()
            var magnitude = 0L
            var safe = true
            for (j in linear.vars.indices) {
                if (!work.visit()) return PassDelta()
                val coefficient = constants.coeff(j)
                if (coefficient !in -OVERFLOW_GUARD..OVERFLOW_GUARD) safe = false
                if (coefficient != 0L) {
                    val variable = linear.vars[j]
                    terms[variable] = coefficient
                    equalityReaders?.include(variable)
                }
                if (safe) magnitude = maxOf(magnitude, abs(coefficient))
            }
            if (!safe || terms.isEmpty()) continue
            rows[i] = SparseRow(linear, terms, magnitude)
            termsInRows += terms.size
            if (linear.op == LinearOp.EQ) equalities.add(i)
        }
        if (equalities.isEmpty()) return PassDelta()

        val indexed = indexedCost?.within(factors.size + termsInRows)
        val readers = readers(work, indexed, rows.size, { rows[it]?.linear }) { id, coefficient ->
            if (coefficient == 0L) 0 else rows[id]?.terms?.size ?: 0
        } ?: return PassDelta()
        work.boundScan(termsInRows, SPARSE_WORK_PER_TERM)
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val rewritten = HashSet<Int>()
        val retained = HashSet<Int>()
        for (e in 0 until equalities.size) {
            if (!work.visit()) break
            val premise = equalities[e]
            if (premise in rewritten) continue
            val equality = checkNotNull(rows[premise])
            val estimate = sparseScanEstimate(equality, readers, work) ?: break
            if (!work.canScan(estimate)) continue
            val seen = HashSet<Int>()
            for (variable in equality.terms.keys) {
                if (!work.visit()) break
                val candidates = checkNotNull(readers.column(variable, work)).rows
                for (id in 0 until candidates.size) {
                    if (!work.visit()) break
                    val target = candidates[id]
                    if (target == premise || target in rewritten || target in retained || !seen.add(target)) continue
                    val row = checkNotNull(rows[target])
                    val replacement = sparsify(row, equality, work) ?: continue
                    dropped.add(target)
                    added.add(replacement)
                    rewritten.add(target)
                    // A premise used by any completed replacement must survive unchanged.
                    retained.add(premise)
                }
            }
        }
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = added)
    }

    private fun sparseScanEstimate(equality: SparseRow, readers: RowReaders, work: Work): Long? {
        var estimate = 0L
        for (variable in equality.terms.keys) {
            if (!work.visit()) return null
            val bucket = readers.column(variable, work) ?: return null
            estimate += (MAX_RATIOS + 2L) *
                (bucket.termVisits + bucket.rows.size.toLong() * equality.terms.size)
        }
        return estimate
    }

    private fun sparsify(row: SparseRow, equality: SparseRow, work: Work): Linear? {
        val ratios = LinkedHashSet<Pair<Long, Long>>()
        for ((variable, coefficient) in row.terms) {
            if (!work.visit()) return null
            val pivot = equality.terms[variable] ?: continue
            var a = abs(coefficient)
            var b = abs(pivot)
            while (b != 0L) {
                val remainder = a % b
                a = b
                b = remainder
            }
            val scale = abs(pivot) / a
            if (scale > MAX_SCALE) continue
            val multiplier = (coefficient / a) * if (pivot < 0L) -1L else 1L
            ratios.add(scale to multiplier)
            if (ratios.size == MAX_RATIOS) break
        }
        for ((scale, multiplier) in ratios) {
            if (!work.visit()) return null
            subtractEquality(row, equality, scale, multiplier, work)?.let { return it }
        }
        return null
    }

    // Positive scaling preserves every comparison, including disequality. No column is eliminated.
    private fun subtractEquality(
        row: SparseRow,
        equality: SparseRow,
        scale: Long,
        multiplier: Long,
        work: Work,
    ): Linear? {
        return try {
            val terms = LinkedHashMap<Int, Long>()
            for ((variable, coefficient) in row.terms) {
                if (!work.visit()) return null
                terms[variable] = mulExact(scale, coefficient)
            }
            for ((variable, coefficient) in equality.terms) {
                if (!work.visit()) return null
                val difference = subExact(terms[variable] ?: 0L, mulExact(multiplier, coefficient))
                if (difference == 0L) terms.remove(variable) else terms[variable] = difference
            }
            if (terms.size >= row.terms.size) {
                null
            } else {
                val growthLimit = minOf(OVERFLOW_GUARD, MAX_SCALE * maxOf(row.magnitude, equality.magnitude))
                for (coefficient in terms.values) {
                    if (!work.visit()) return null
                    if (coefficient !in -growthLimit..growthLimit) return null
                }
                val bound = subExact(
                    mulExact(scale, checkNotNull(row.linear.integerConstants).bound),
                    mulExact(multiplier, checkNotNull(equality.linear.integerConstants).bound),
                )
                if (bound !in -OVERFLOW_GUARD..OVERFLOW_GUARD || !work.visit()) {
                    null
                } else {
                    // Linear retains one zero term to represent a constant comparison.
                    if (terms.isEmpty()) terms[row.linear.vars[0]] = 0L
                    Linear(terms.values.toLongArray(), terms.keys.toIntArray(), row.linear.op, bound)
                }
            }
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }

    fun aggregateSubSums(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        occurrences: PresolveOccurrenceIndex? = null,
    ): PassDelta {
        // Independent tolerance bands do not admit exact substitution through an equality.
        if (problem.semantics.relaxesRows(0)) return PassDelta()
        val factors = problem.factors
        if (factors.size > MAX_FACTORS || cancellation()) return PassDelta()
        val work = Work(cancellation)
        val indexedCost = occurrences?.retainedIntegerRows(factors)?.let(::IndexedReaderCost)

        val rows = arrayOfNulls<Linear>(factors.size)
        var indexedTerms = 0L
        for (i in factors.indices) {
            if (!work.visit()) return PassDelta()
            val row = factors[i].equivalentLinear()?.takeIf { it.integerConstants != null } ?: continue
            rows[i] = row
            indexedTerms += row.vars.size
        }
        val definitions = collectDefinitions(rows, work, indexedCost)
        if (definitions.isEmpty()) return PassDelta()

        // A definition is matched only against rows mentioning its rarest partner.
        val indexed = indexedCost?.within(factors.size + indexedTerms)
        val readers = readers(work, indexed, rows.size, { rows[it] }) { id, _ -> checkNotNull(rows[id]).vars.size }
            ?: return PassDelta()
        work.boundScan(indexedTerms)

        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val rewritten = HashSet<Int>() // one substitution per row per pass; the round engine re-runs it
        val retainedDefinitions = HashSet<Int>()
        for (def in definitions) {
            if (!work.visit()) break
            if (def.defIndex in rewritten) continue
            val anchor = rarestPartner(def.form, readers, work)
            if (anchor < 0) break
            val column = readers.column(anchor, work) ?: break
            // Matching reads a candidate and its partners; a successful rewrite reads the row again.
            val estimate = column.termVisits + column.rows.size.toLong() * def.form.size
            if (!work.canScan(estimate)) continue
            for (id in 0 until column.rows.size) {
                if (!work.visit()) break
                val i = column.rows[id]
                if (i == def.defIndex || i in rewritten || i in retainedDefinitions) continue
                val row = checkNotNull(rows[i])
                val constants = checkNotNull(row.integerConstants)
                val k = matchMultiplier(row, constants, def, work) ?: continue
                val replacement = rewrite(row, constants, def, k, work) ?: continue
                added.add(replacement)
                dropped.add(i)
                rewritten.add(i)
                // Every substitution keeps its defining equality as an unchanged premise.
                retainedDefinitions.add(def.defIndex)
            }
        }
        if (dropped.isEmpty()) return PassDelta()
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = added)
    }

    private fun readers(
        work: Work,
        indexed: IndexedIntegerRows?,
        rowCount: Int,
        standaloneRowAt: (Int) -> Linear?,
        width: (Int, Long) -> Int,
    ): RowReaders? = RowReaders(indexed, width).takeIf { indexed != null || it.record(rowCount, standaloneRowAt, work) }

    // An equality `Σ c_j·v_j = b` with a unit `c_p` and at least two other terms gives
    // `v_p = c_p·b + Σ_{j≠p} (−c_p·c_j)·v_j`.
    private fun collectDefinitions(
        factors: Array<Linear?>,
        work: Work,
        indexedCost: IndexedReaderCost?,
    ): List<Definition> {
        val out = ArrayList<Definition>()
        for (i in factors.indices) {
            if (!work.visit()) return emptyList()
            val f = factors[i] ?: continue
            if (f.op != LinearOp.EQ || f.vars.size < 3) continue
            val c = f.integerConstants ?: continue
            val p = unitPivotIndex(f.vars, c, work) ?: continue
            val sign = c.coeff(p) // ±1
            val definition = try {
                val form = HashMap<Int, Long>(f.vars.size)
                // A zero coefficient names no partner and cannot determine a multiplier.
                for (j in f.vars.indices) {
                    if (!work.visit()) return emptyList()
                    if (j != p && c.coeff(j) != 0L) {
                        val variable = f.vars[j]
                        form[variable] = mulExact(-sign, c.coeff(j))
                        indexedCost?.include(variable)
                    }
                }
                if (form.size < 2) continue
                Definition(i, f.vars[p], mulExact(sign, c.bound), form)
            } catch (_: CheckedLongOverflowException) {
                continue
            }
            out.add(definition)
        }
        return out
    }

    // A unit pivot keeps every folded coefficient integral; the lowest id makes the choice deterministic.
    private fun unitPivotIndex(vars: IntArray, constants: IntegerConstants, work: Work): Int? {
        var best = -1
        for (j in vars.indices) {
            if (!work.visit()) return null
            if (constants.coeff(j) != 1L && constants.coeff(j) != -1L) continue
            if (best < 0 || vars[j] < vars[best]) best = j
        }
        return if (best < 0) null else best
    }

    private fun rarestPartner(form: Map<Int, Long>, readers: RowReaders, work: Work): Int {
        var best = -1
        var fewestReaders = Int.MAX_VALUE
        for (v in form.keys) {
            if (!work.visit()) return -1
            val count = readers.column(v, work)?.rows?.size ?: return -1
            if (count < fewestReaders) {
                best = v
                fewestReaders = count
            }
        }
        return best
    }

    // The one nonzero `k` with every partner present at `k·A_j`, or null when the form is partial or uneven.
    private fun matchMultiplier(row: Linear, constants: IntegerConstants, def: Definition, work: Work): Long? {
        val coeffByVar = MutableIntLongMap(row.vars.size)
        for (j in row.vars.indices) {
            if (!work.visit()) return null
            coeffByVar.put(row.vars[j], constants.coeff(j))
        }
        var k = 0L
        for ((x, a) in def.form) {
            if (!work.visit()) return null
            if (!coeffByVar.containsKey(x)) return null
            val c = coeffByVar.getOrDefault(x, 0L)
            if (a == 0L) return null
            if (c == Long.MIN_VALUE && a == -1L) return null
            if (c % a != 0L) return null
            val ratio = c / a
            if (ratio == 0L) return null
            if (k == 0L) {
                k = ratio
            } else if (k != ratio) {
                return null
            }
        }
        return if (k == 0L) null else k
    }

    // A `k·B` shift past this magnitude declines the fold as overflow-risky.
    private const val OVERFLOW_GUARD = 1_000_000_000_000_000L

    // Drops every partner term, adds `k` to `y`'s coefficient and shifts the bound by `k·B`.
    private fun rewrite(row: Linear, constants: IntegerConstants, def: Definition, k: Long, work: Work): Linear? {
        return try {
            val shift = mulExact(k, def.b)
            if (shift !in -OVERFLOW_GUARD..OVERFLOW_GUARD || constants.bound !in -OVERFLOW_GUARD..OVERFLOW_GUARD) {
                null
            } else {
                val vars = IntArrayList(row.vars.size)
                val coeffs = ArrayList<Long>(row.vars.size)
                for (j in row.vars.indices) {
                    if (!work.visit()) return null
                    if (def.form.containsKey(row.vars[j])) continue
                    if (row.vars[j] == def.y) addExact(constants.coeff(j), k)
                    vars.add(row.vars[j])
                    coeffs.add(constants.coeff(j))
                }
                vars.add(def.y)
                coeffs.add(k)
                Linear(coeffs.toLongArray(), vars.toIntArray(), row.op, addExact(constants.bound, shift))
            }
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }
}
