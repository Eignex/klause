package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.equivalentLinear
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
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

    private class Work(private val cancellation: ExecutionControl) {
        var visits = 0L
            private set
        private var limit = Long.MAX_VALUE
        private var stopped = false

        fun visit(): Boolean {
            if (stopped) return false
            if (visits >= limit || ((visits and CANCEL_POLL_MASK) == 0L && cancellation())) {
                stopped = true
                return false
            }
            visits++
            cancellation.charge(1L)
            return true
        }

        fun boundScan(terms: Long, workPerTerm: Long = SCAN_WORK_PER_TERM) {
            limit = visits + minOf(MAX_SCAN_WORK, workPerTerm * terms)
        }

        fun canScan(estimate: Long): Boolean = estimate <= limit - visits
    }

    private class Incidence {
        val rows = IntArrayList()
        var termVisits = 0L

        fun add(index: Int, width: Int) {
            rows.add(index)
            termVisits += 1L + 2L * width
        }
    }

    // `y = b + Σ form(x_j)·x_j`; [defIndex] keeps the equality from being rewritten against itself.
    private class Definition(
        val defIndex: Int,
        val y: Int,
        val b: Long,
        val form: SparseLongRow,
        // Anchor ties and failed multiplier checks consume work in partner order.
        val partnerOrder: IntArray,
    )

    private const val MAX_SPARSE_WIDTH = 4096
    private const val MAX_RATIOS = 8
    private const val MAX_SCALE = 4L
    private const val SPARSE_WORK_PER_TERM = 128L

    private class SparseRow(val linear: Linear, val terms: SparseLongRow, val magnitude: Long) {
        val bound: Long get() = terms.upper ?: terms.lower ?: linear.bound
    }

    fun sparsificationEligible(factorCount: Int): Boolean = factorCount <= MAX_FACTORS

    fun sparsifyRows(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): PassDelta {
        if (problem.semantics.relaxesRows(0)) return PassDelta()
        if (!sparsificationEligible(problem.factors.size) || cancellation()) return PassDelta()
        val work = Work(cancellation)
        val rows = arrayOfNulls<SparseRow>(problem.factors.size)
        val equalities = IntArrayList()
        for (i in rows.indices) {
            if (!work.visit()) return PassDelta()
            val linear = problem.factors[i].equivalentLinear() ?: continue
            val constants = linear.integerConstants ?: continue
            if (linear.vars.size > MAX_SPARSE_WIDTH || constants.bound !in -OVERFLOW_GUARD..OVERFLOW_GUARD) continue
            val columns = IntArrayList()
            val coefficients = LongArrayList()
            var magnitude = 0L
            var safe = true
            for (j in linear.vars.indices) {
                if (!work.visit()) return PassDelta()
                val coefficient = constants.coeff(j)
                if (coefficient !in -OVERFLOW_GUARD..OVERFLOW_GUARD) safe = false
                if (coefficient != 0L) {
                    columns.add(linear.vars[j])
                    coefficients.add(coefficient)
                }
                if (safe) magnitude = maxOf(magnitude, abs(coefficient))
            }
            if (!safe || columns.size == 0) continue
            val terms = SparseLongRow.takeSorted(
                columns.toIntArray(),
                coefficients.toLongArray(),
                lower = constants.bound.takeIf { linear.op == LinearOp.EQ || linear.op == LinearOp.GE },
                upper = constants.bound.takeIf { linear.op == LinearOp.EQ || linear.op == LinearOp.LE },
            )
            rows[i] = SparseRow(linear, terms, magnitude)
            if (linear.op == LinearOp.EQ) equalities.add(i)
        }
        if (equalities.isEmpty()) return PassDelta()

        val incidence = MutableIntObjectMap<Incidence>()
        var indexedTerms = 0L
        for (i in rows.indices) {
            if (!work.visit()) return PassDelta()
            val row = rows[i] ?: continue
            for (term in 0 until row.terms.size) {
                if (!work.visit()) return PassDelta()
                val variable = row.terms.columnAt(term)
                incidence.getOrPut(variable) { Incidence() }.add(i, row.terms.size)
                indexedTerms++
            }
        }
        work.boundScan(indexedTerms, SPARSE_WORK_PER_TERM)
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val rewritten = HashSet<Int>()
        val retained = HashSet<Int>()
        for (e in 0 until equalities.size) {
            if (!work.visit()) break
            val premise = equalities[e]
            if (premise in rewritten) continue
            val equality = checkNotNull(rows[premise])
            val pivots = MutableIntLongMap(equality.terms.size)
            val estimate = sparseScanEstimate(equality.terms, incidence, pivots, work) ?: break
            if (!work.canScan(estimate)) continue
            val seen = HashSet<Int>()
            for (term in 0 until equality.terms.size) {
                if (!work.visit()) break
                val variable = equality.terms.columnAt(term)
                val candidates = checkNotNull(incidence[variable]).rows
                for (r in 0 until candidates.size) {
                    if (!work.visit()) break
                    val target = candidates[r]
                    if (target == premise || target in rewritten || target in retained || !seen.add(target)) continue
                    val row = checkNotNull(rows[target])
                    val replacement = sparsify(row, equality, pivots, work) ?: continue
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

    private fun sparseScanEstimate(
        terms: SparseLongRow,
        incidence: MutableIntObjectMap<Incidence>,
        pivots: MutableIntLongMap,
        work: Work,
    ): Long? {
        var estimate = 0L
        for (term in 0 until terms.size) {
            if (!work.visit()) return null
            val variable = terms.columnAt(term)
            pivots.put(variable, terms.coefficientAt(term))
            val bucket = checkNotNull(incidence[variable])
            estimate += (MAX_RATIOS + 2L) * (bucket.termVisits + bucket.rows.size.toLong() * terms.size)
        }
        return estimate
    }

    private fun sparsify(row: SparseRow, equality: SparseRow, pivots: MutableIntLongMap, work: Work): Linear? {
        val ratios = LinkedHashSet<Pair<Long, Long>>()
        for (term in 0 until row.terms.size) {
            if (!work.visit()) return null
            val variable = row.terms.columnAt(term)
            val pivot = pivots.getOrDefault(variable, 0L)
            if (pivot == 0L) continue
            val coefficient = row.terms.coefficientAt(term)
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
            for (term in 0 until row.terms.size) {
                if (!work.visit()) return null
                val variable = row.terms.columnAt(term)
                val coefficient = row.terms.coefficientAt(term)
                terms[variable] = mulExact(scale, coefficient)
            }
            for (term in 0 until equality.terms.size) {
                if (!work.visit()) return null
                val variable = equality.terms.columnAt(term)
                val coefficient = equality.terms.coefficientAt(term)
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
                    mulExact(scale, row.bound),
                    mulExact(multiplier, equality.bound),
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

    fun aggregateSubSums(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): PassDelta {
        // Independent tolerance bands do not admit exact substitution through an equality.
        if (problem.semantics.relaxesRows(0)) return PassDelta()
        val factors = problem.factors
        if (factors.size > MAX_FACTORS || cancellation()) return PassDelta()
        val work = Work(cancellation)

        val rows = arrayOfNulls<Linear>(factors.size)
        for (i in factors.indices) {
            if (!work.visit()) return PassDelta()
            rows[i] = factors[i].equivalentLinear()
        }
        val definitions = collectDefinitions(rows, work)
        if (definitions.isEmpty()) return PassDelta()

        // A definition is matched only against rows mentioning its rarest partner.
        val rowsByVar = MutableIntObjectMap<Incidence>()
        var indexedTerms = 0L
        for (i in factors.indices) {
            if (!work.visit()) return PassDelta()
            val f = rows[i]
            if (f != null && f.integerConstants != null) {
                for (v in f.vars) {
                    if (!work.visit()) return PassDelta()
                    rowsByVar.getOrPut(v) { Incidence() }.add(i, f.vars.size)
                    indexedTerms++
                }
            }
        }
        work.boundScan(indexedTerms)

        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val rewritten = HashSet<Int>() // one substitution per row per pass; the round engine re-runs it
        val retainedDefinitions = HashSet<Int>()
        for (def in definitions) {
            if (!work.visit()) break
            if (def.defIndex in rewritten) continue
            val anchor = rarestPartner(def, rowsByVar, work) ?: continue
            // Matching reads a candidate and its partners; a successful rewrite reads the row again.
            val estimate = anchor.termVisits + anchor.rows.size.toLong() * def.form.size
            if (!work.canScan(estimate)) continue
            for (r in 0 until anchor.rows.size) {
                if (!work.visit()) break
                val i = anchor.rows[r]
                if (i == def.defIndex || i in rewritten || i in retainedDefinitions) continue
                val row = rows[i] ?: continue
                val constants = row.integerConstants ?: continue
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

    // An equality `Σ c_j·v_j = b` with a unit `c_p` and at least two other terms gives
    // `v_p = c_p·b + Σ_{j≠p} (−c_p·c_j)·v_j`.
    private fun collectDefinitions(factors: Array<Linear?>, work: Work): List<Definition> {
        val out = ArrayList<Definition>()
        for (i in factors.indices) {
            if (!work.visit()) return emptyList()
            val f = factors[i] ?: continue
            if (f.op != LinearOp.EQ || f.vars.size < 3) continue
            val c = f.integerConstants ?: continue
            val p = unitPivotIndex(f.vars, c, work) ?: continue
            val sign = c.coeff(p) // ±1
            val definition = try {
                val columns = IntArrayList()
                val coefficients = LongArrayList()
                val positions = HashMap<Int, Int>(f.vars.size)
                // A zero coefficient names no partner and cannot determine a multiplier.
                for (j in f.vars.indices) {
                    if (!work.visit()) return emptyList()
                    if (j == p) continue
                    val coefficient = c.coeff(j)
                    if (coefficient == 0L) continue
                    val variable = f.vars[j]
                    positions[variable] = columns.size
                    columns.add(variable)
                    coefficients.add(mulExact(-sign, coefficient))
                }
                if (columns.size < 2) continue
                Definition(
                    i,
                    f.vars[p],
                    mulExact(sign, c.bound),
                    SparseLongRow.takeSorted(columns.toIntArray(), coefficients.toLongArray()),
                    positions.values.toIntArray(),
                )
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

    private fun rarestPartner(def: Definition, rowsByVar: MutableIntObjectMap<Incidence>, work: Work): Incidence? {
        var best: Incidence? = null
        for (position in def.partnerOrder) {
            if (!work.visit()) return null
            val v = def.form.columnAt(position)
            val rows = rowsByVar[v] ?: return null
            if (best == null || rows.rows.size < best.rows.size) best = rows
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
        for (position in def.partnerOrder) {
            if (!work.visit()) return null
            val x = def.form.columnAt(position)
            val a = def.form.coefficientAt(position)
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
                val coeffs = LongArrayList(row.vars.size)
                var partner = 0
                for (j in row.vars.indices) {
                    if (!work.visit()) return null
                    val variable = row.vars[j]
                    if (partner < def.form.size && def.form.columnAt(partner) == variable) {
                        partner++
                        continue
                    }
                    if (variable == def.y) addExact(constants.coeff(j), k)
                    vars.add(variable)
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
