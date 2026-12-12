package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliques
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.SubsumeState
import com.eignex.klause.presolve.asSourceDelta
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.hash.splitmix64
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact

private const val BOOL_VAR_MARK = 1L shl 40

internal object RedundantConstraints {
    private class Interrupted : RuntimeException()

    private fun visit(scan: ScanMeter, units: Long = SUBSUME_WORK_WEIGHT) {
        if (!scan.visit(units)) throw Interrupted()
    }

    fun removeRedundantConstraints(
        problem: Problem,
        ranges: ColumnRanges,
        incremental: SubsumeIncremental? = null,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): PassDelta = reduce(problem, ranges, cancellation, incremental?.memo?.subsets, incremental)

    fun removeRedundantSourceConstraints(
        problem: Problem,
        cancellation: ExecutionControl,
        memo: SubsumeMemo? = null,
    ): SourceDelta = reduce(
        problem, ColumnRanges.of(problem.declaredIntDomains), cancellation, memo?.subsets,
    ).asSourceDelta()

    fun intersectLinearRows(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): PassDelta =
        SubsumeMemo(linearOnly = true).reconcile(problem, null, cancellation) ?: PassDelta()

    private fun reduce(
        problem: Problem,
        ranges: ColumnRanges,
        cancellation: ExecutionControl,
        subsets: SubsetDomination?,
        incremental: SubsumeIncremental? = null,
    ): PassDelta {
        val exact = !problem.semantics.relaxesRows(0) || problem.semantics.usesFeasibilityEnvelope
        val memo = incremental?.memo ?: SubsumeMemo()
        val quick = memo.reconcile(problem, incremental, cancellation) ?: return PassDelta()
        if (quick.infeasible || problem.impliedFactorMask != null) return quick
        val retained = if (quick.droppedIndices.isEmpty()) problem.factors.asList() else {
            val removed = IntHashSet()
            for (index in quick.droppedIndices) removed.add(index)
            problem.factors.filterIndexed { i, _ -> i !in removed }
        }
        val afterSubsets = if (exact) {
            (subsets ?: memo.subsets).removeDominated(problem, ranges, retained, cancellation)
        } else retained
        val afterCliques = if (exact) dropCliqueImpliedKnapsacks(afterSubsets, cancellation) else afterSubsets
        val survivors = afterCliques.filterNot { isVacuousGlobal(it, ranges) }
        if (retained.size == survivors.size) return quick

        val dropped = IntArrayList(problem.factors.size - survivors.size)
        var next = 0
        for (index in problem.factors.indices) {
            if (next < survivors.size && problem.factors[index] === survivors[next]) next++ else dropped.add(index)
        }
        return PassDelta(dropped.toIntArray(), quick.addedFactors)
    }

    internal class SubsumeIncremental(
        val rebuild: Boolean,
        val liveIds: IntArray,
        val addedFactors: List<SubsumeFactor>,
        val droppedIds: IntArray,
        val memo: SubsumeMemo,
    ) : SubsumeState

    internal class SubsumeFactor(val id: Int, val factor: Factor)

    internal class SubsumeMemo(private val linearOnly: Boolean = false) : SubsumeState {
        val subsets = SubsetDomination()

        private val duplicateBuckets = MutableLongObjectMap<MutableList<DuplicateGroup>>()
        private val parallelBuckets = MutableLongObjectMap<MutableList<RowGroup>>()
        private val occurrences = MutableIntObjectMap<List<Group>>()
        private val dirtyGroups = LinkedHashSet<Group>()
        private var invalid = true
        private var exactDiscrete = true
        private var exactReal = true
        private var trackOccurrences = false

        fun reconcile(
            problem: Problem,
            incremental: SubsumeIncremental?,
            cancellation: ExecutionControl,
        ): PassDelta? {
            val scan = ScanMeter(cancellation)
            val annotations = problem.impliedFactorMask
            val changes = incremental.takeIf { annotations == null }
            val envelope = problem.semantics.usesFeasibilityEnvelope
            val discrete = envelope || !problem.semantics.relaxesRows(0)
            val real = envelope || !problem.semantics.relaxesRows(1)
            return try {
                if (!scan.check()) throw Interrupted()
                trackOccurrences = changes != null
                if (changes == null || changes.rebuild || invalid || discrete != exactDiscrete || real != exactReal) {
                    reset(discrete, real)
                    for (index in problem.factors.indices) {
                        if (annotations?.get(index) == true) visit(scan) else {
                            register(changes?.liveIds?.get(index) ?: index, problem.factors[index], scan)
                        }
                    }
                    invalid = changes == null
                } else {
                    for (id in changes.droppedIds) retract(id, scan)
                    for (entry in changes.addedFactors) register(entry.id, entry.factor, scan)
                }
                val result = resolve(changes?.liveIds, scan)
                if (!scan.check()) throw Interrupted()
                result
            } catch (_: Interrupted) {
                invalid = true
                null
            } finally {
                scan.flush()
            }
        }

        private fun reset(discrete: Boolean, real: Boolean) {
            occurrences.clear()
            duplicateBuckets.clear()
            parallelBuckets.clear()
            dirtyGroups.clear()
            exactDiscrete = discrete
            exactReal = real
            invalid = false
        }

        private fun register(id: Int, factor: Factor, scan: ScanMeter) {
            visit(scan)
            val form = if (factor is Clause) null else factor.linearForm
            // Nominal scaling, division and intersection can change the accepted set under source slack.
            if (form != null && (!exactDiscrete || (!exactReal && factor.variables.reals.isNotEmpty()))) return
            if (form == null || form is LinearForm.Disjunction) {
                registerOnlyDuplicate(id, factor, scan)
                return
            }
            val rows = form.rows
            if (form is LinearForm.Conjunction && rows.size == 1) {
                visit(scan)
                val parallel = ParallelVector.of(rows.single()) { visit(scan) }
                if (parallel == null) {
                    registerOnlyDuplicate(id, factor, scan)
                    return
                }
                val group = rowGroup(parallel.vector, scan)
                offer(group, id, parallel.interval, true)
                if (trackOccurrences) occurrences.put(id, listOf(group))
                return
            }
            val offers = LinkedHashMap<RowGroup, ParallelInterval>()
            var complete = form is LinearForm.Conjunction && rows.isNotEmpty()
            for (row in rows) {
                visit(scan)
                val parallel = ParallelVector.of(row) { visit(scan) }
                if (parallel == null) {
                    complete = false
                    continue
                }
                val group = rowGroup(parallel.vector, scan)
                offers[group] = offers[group]?.intersect(parallel.interval) ?: parallel.interval
            }
            val interchangeable = complete && offers.size == 1
            val groups = if (trackOccurrences) ArrayList<Group>(offers.size + 1) else null
            if (!interchangeable && !linearOnly) {
                val group = registerDuplicate(id, factor, scan)
                groups?.add(group)
            }
            for ((group, interval) in offers) {
                offer(group, id, interval, interchangeable)
                groups?.add(group)
            }
            if (!groups.isNullOrEmpty()) occurrences.put(id, groups)
        }

        private fun registerOnlyDuplicate(id: Int, factor: Factor, scan: ScanMeter) {
            if (!linearOnly) {
                val group = registerDuplicate(id, factor, scan)
                if (trackOccurrences) occurrences.put(id, listOf(group))
            }
        }

        private fun offer(group: RowGroup, id: Int, interval: ParallelInterval, interchangeable: Boolean) {
            group.register(id, RowOffer(interval, interchangeable))
            if (group.hasPeers || interval.infeasible) dirtyGroups.add(group)
        }

        private fun registerDuplicate(id: Int, factor: Factor, scan: ScanMeter): Group {
            val hash = shallowKey(factor, scan)
            val bucket = duplicateBuckets[hash] ?: ArrayList<DuplicateGroup>(1).also {
                duplicateBuckets.put(hash, it)
            }
            var key: StructuralKey? = null
            val group = bucket.firstOrNull { candidate ->
                visit(scan)
                when {
                    candidate.factor === factor -> true
                    candidate.factor is Clause && factor is Clause -> sameClause(candidate.factor, factor, scan)
                    candidate.factor is Clause || factor is Clause -> false
                    else -> {
                        val comparison = key ?: fullKey(factor, scan).also { key = it }
                        candidate.structuralKey(scan) == comparison
                    }
                }
            } ?: DuplicateGroup(hash, factor, key).also { bucket.add(it) }
            group.register(id, Unit)
            if (group.hasPeers) dirtyGroups.add(group)
            return group
        }

        private fun rowGroup(vector: ParallelVector, scan: ScanMeter): RowGroup {
            val hash = vector.hash { visit(scan) }
            val bucket = parallelBuckets[hash] ?: ArrayList<RowGroup>(1).also {
                parallelBuckets.put(hash, it)
            }
            return bucket.firstOrNull {
                visit(scan)
                it.vector.matches(vector) { visit(scan) }
            } ?: RowGroup(hash, vector).also { bucket.add(it) }
        }

        private fun retract(id: Int, scan: ScanMeter) {
            val groups = occurrences[id] ?: return
            occurrences.remove(id)
            for (group in groups) {
                visit(scan)
                group.remove(id)
                if (group.empty) {
                    dirtyGroups.remove(group)
                    when (group) {
                        is DuplicateGroup -> remove(duplicateBuckets, group)
                        is RowGroup -> remove(parallelBuckets, group)
                    }
                } else dirtyGroups.add(group)
            }
        }

        private fun <G : Group> remove(buckets: MutableLongObjectMap<MutableList<G>>, group: G) {
            val bucket = checkNotNull(buckets[group.hash])
            bucket.remove(group)
            if (bucket.isEmpty()) buckets.remove(group.hash)
        }

        private fun resolve(ids: IntArray?, scan: ScanMeter): PassDelta {
            val dropped = IntHashSet()
            val added = ArrayList<Factor>()
            for (group in dirtyGroups) {
                visit(scan)
                if (!group.resolve(dropped, added, scan)) return PassDelta(infeasible = true)
            }
            dirtyGroups.clear()
            if (dropped.isEmpty()) return PassDelta(addedFactors = added)
            val indices = if (ids == null) {
                dropped.toIntArray().apply { sort() }
            } else {
                val out = IntArrayList()
                for (i in ids.indices) {
                    visit(scan)
                    if (ids[i] in dropped) out.add(i)
                }
                out.toIntArray()
            }
            return PassDelta(indices, added)
        }
    }

    private sealed interface Group {
        val hash: Long
        val empty: Boolean
        fun remove(id: Int)
        fun resolve(dropped: IntHashSet, added: MutableList<Factor>, scan: ScanMeter): Boolean
    }

    private sealed class Members<T : Any> : Group {
        private var firstId = -1
        private var first: T? = null
        private var rest: MutableIntObjectMap<T>? = null
        override val empty: Boolean get() = first == null && rest?.isEmpty() != false
        protected val single: T? get() = first.takeIf { rest?.isEmpty() != false }
        val hasPeers: Boolean get() = first != null && rest?.isEmpty() == false

        fun register(id: Int, member: T) {
            if (first == null) {
                firstId = id
                first = member
            } else {
                val others = rest ?: MutableIntObjectMap<T>().also { rest = it }
                others.put(id, member)
            }
        }

        override fun remove(id: Int) {
            if (firstId == id) first = null else rest?.remove(id)
        }

        fun forEach(action: (Int, T) -> Unit) {
            first?.let { action(firstId, it) }
            rest?.forEach(action)
        }
    }

    private class DuplicateGroup(override val hash: Long, val factor: Factor, key: StructuralKey?) : Members<Unit>() {
        private var cached = key

        fun structuralKey(scan: ScanMeter): StructuralKey = cached ?: fullKey(factor, scan).also { cached = it }

        override fun resolve(dropped: IntHashSet, added: MutableList<Factor>, scan: ScanMeter): Boolean {
            if (single != null) return true
            var keeper = Int.MAX_VALUE
            forEach { id, _ ->
                visit(scan)
                if (id < keeper) {
                    if (keeper != Int.MAX_VALUE) dropped.add(keeper)
                    keeper = id
                } else dropped.add(id)
            }
            return true
        }
    }

    private class RowOffer(val interval: ParallelInterval, val droppable: Boolean)

    private class RowGroup(override val hash: Long, val vector: ParallelVector) : Members<RowOffer>() {
        override fun resolve(dropped: IntHashSet, added: MutableList<Factor>, scan: ScanMeter): Boolean {
            single?.let { return !it.interval.infeasible }
            var lower: ParallelSide? = null
            var upper: ParallelSide? = null
            var lowerKeeper = Int.MAX_VALUE
            var upperKeeper = Int.MAX_VALUE
            var interchangeable = 0
            forEach { id, row ->
                visit(scan)
                val interval = row.interval
                if (row.droppable) interchangeable++
                val rank = if (row.droppable) id else -1
                if (interval.lower?.tighterThan(lower, lower = true) == true ||
                    (interval.lower != null && interval.lower == lower && rank < lowerKeeper)
                ) {
                    lower = interval.lower
                    lowerKeeper = rank
                }
                if (interval.upper?.tighterThan(upper, lower = false) == true ||
                    (interval.upper != null && interval.upper == upper && rank < upperKeeper)
                ) {
                    upper = interval.upper
                    upperKeeper = rank
                }
            }
            val merged = ParallelInterval(lower, upper)
            if (merged.infeasible) return false
            var wholeKeeper = Int.MAX_VALUE
            forEach { id, row ->
                visit(scan)
                val rank = if (row.droppable) id else -1
                if (row.interval == merged && rank < wholeKeeper) wholeKeeper = rank
            }
            if (wholeKeeper == Int.MAX_VALUE && lower != null && upper != null &&
                (interchangeable > 1 || lower?.bound == upper?.bound)
            ) {
                val replacement = vector.replacement(merged) { visit(scan) }
                if (replacement != null) {
                    added.add(replacement)
                    wholeKeeper = -1
                }
            }
            forEach { id, row ->
                visit(scan)
                val keep = if (wholeKeeper == Int.MAX_VALUE) {
                    id == lowerKeeper || id == upperKeeper
                } else id == wholeKeeper
                if (row.droppable && !keep) dropped.add(id)
            }
            return true
        }
    }

    private fun sameClause(a: Clause, b: Clause, scan: ScanMeter): Boolean {
        if (a.literals.size != b.literals.size) return false
        for (index in a.literals.indices) {
            visit(scan)
            if (a.literals[index] != b.literals[index]) return false
        }
        return true
    }

    // An AllDifferent over pairwise-disjoint `[min, max]` intervals can never prune, for every variant:
    // absence and excepted values only relax it. Hole-induced disjointness is not claimed.
    private fun isVacuousGlobal(factor: Factor, ranges: ColumnRanges): Boolean {
        if (factor !is AllDifferent || factor.vars.size < 2) return false
        // Disjointness is a claim about where each column can sit, so a column with an open side leaves
        // it unmade rather than tested against an invented endpoint.
        if (!ranges.allClosed(factor.vars)) return false
        var prevMax = Long.MIN_VALUE
        for (v in factor.vars.sortedBy { ranges.min(it) }) {
            if (ranges.min(v) <= prevMax) return false
            if (ranges.max(v) > prevMax) prevMax = ranges.max(v)
        }
        return true
    }

    /**
     * Drops a knapsack `Σ wⱼ·lⱼ ≤ b` (positive weights) whose maximal activity, with each at-most-one clique
     * contributing only its largest weight, is already `≤ b`. A greedy cover gives a valid upper bound; a
     * looser one only misses drops.
     *
     * Only [maximalPersistentAmoCliques] (backed by [Cardinality] / [Clause], never a knapsack) are used: a
     * clique implied by a knapsack could justify dropping the very constraint it rests on.
     */
    private fun dropCliqueImpliedKnapsacks(factors: List<Factor>, cancellation: ExecutionControl): List<Factor> {
        val candidates = ArrayList<Pair<Int, LinearRow>>()
        for ((i, f) in factors.withIndex()) {
            // Clauses declare >= rows, so none can be a <= knapsack drop candidate.
            if (f is Clause) continue
            val row = (f.linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull() ?: continue
            if (row.relation == LinearOp.LE && row.isLongUnconditional &&
                (0 until row.size).all { Term.isBool(row.ref(it)) && row.coeff(it) > 0L }
            ) {
                candidates.add(i to row)
            }
        }
        if (candidates.isEmpty()) return factors
        val cliques = maximalPersistentAmoCliques(factors, cancellation)
        if (cliques.isEmpty()) return factors
        val dropped = IntHashSet()
        for ((i, row) in candidates) {
            if (cliqueImpliesKnapsack(row, cliques)) dropped.add(i)
        }
        if (dropped.isEmpty()) return factors
        return factors.filterIndexed { i, _ -> i !in dropped }
    }

    private fun cliqueImpliesKnapsack(knapsack: LinearRow, cliques: List<Set<Int>>): Boolean = try {
        cliqueActivityWithinBound(knapsack, cliques)
    } catch (_: CheckedLongOverflowException) {
        false
    }

    private fun cliqueActivityWithinBound(knapsack: LinearRow, cliques: List<Set<Int>>): Boolean {
        // Candidate weights are > 0, so 0 doubles as the "literal not in the knapsack"
        // sentinel for [MutableIntLongMap.getOrDefault].
        val weightByLit = MutableIntLongMap(knapsack.size)
        for (i in 0 until knapsack.size) {
            val literal = Term.lit(knapsack.ref(i))
            weightByLit.put(literal, addExact(weightByLit.getOrDefault(literal, 0L), knapsack.coeff(i)))
        }
        val assigned = IntHashSet()
        var activity = 0L
        for (clique in cliques) {
            var maxW = 0L
            var any = false
            for (lit in clique) {
                if (lit in assigned) continue
                val w = weightByLit.getOrDefault(lit, 0L)
                if (w == 0L) continue
                any = true
                assigned.add(lit)
                if (w > maxW) maxW = w
            }
            if (any) activity = addExact(activity, maxW)
        }
        weightByLit.forEach { lit, weight -> if (lit !in assigned) activity = addExact(activity, weight) }
        return activity <= knapsack.bound
    }

    // Order-invariant so full structural-key equality implies it: a Linear's key compares its terms as a
    // var→coeff map, not positionally. Collisions only fall through to the full-key comparison.
    private fun shallowKey(f: Factor, scan: ScanMeter): Long {
        var vsum = 0L
        for (v in f.intVars) {
            visit(scan)
            vsum += splitmix64(v.toLong())
        }
        for (v in f.boolVars) {
            visit(scan)
            vsum += splitmix64(v.toLong() or BOOL_VAR_MARK)
        }
        return vsum * 31 + f.structuralKeyWeight
    }

    private fun fullKey(factor: Factor, scan: ScanMeter): StructuralKey {
        visit(scan, SUBSUME_WORK_WEIGHT * factor.structuralKeyWeight)
        return factor.structuralKey()
    }
}

// Work units per factor, term, key visit or domination test, relative to one simplex operation.
private const val SUBSUME_WORK_WEIGHT = 10L
