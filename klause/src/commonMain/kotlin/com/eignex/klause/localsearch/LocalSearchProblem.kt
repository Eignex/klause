package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClauseInvariant
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.util.arrays.emptyIntArray

internal const val PROJECTION_BATCH = 256

/** Local-search-engine projection of an immutable `Problem`. */
class LocalSearchProblem private constructor(
    /** Immutable model data compiled by this projection. */
    val problem: Problem,
    private val denseInvariants: Array<out Invariant>?,
    internal val clauseScoring: ClauseScoring?,
    internal val selection: PreparedFactorProjections?,
    internal val booleanOccurrences: BooleanOccurrenceIndex,
    /** Invariant occurrences indexed by integer variable. */
    val intOccurrences: Array<IntArray>,
    /** Invariant occurrences indexed by real variable; empty for a model with no continuous column. */
    val realOccurrences: Array<IntArray>,
    internal val partitions: List<PartitionSequence>,
) {
    private constructor(compiled: LocalSearchProblem) : this(
        compiled.problem, compiled.denseInvariants, compiled.clauseScoring, compiled.selection,
        compiled.booleanOccurrences,
        compiled.intOccurrences, compiled.realOccurrences, compiled.partitions,
    )

    /** One local-search invariant per model factor, materialized on request for clause-only scoring. */
    val invariants: Array<out Invariant> by lazy {
        denseInvariants ?: Array(problem.numFactors) { invariant(it) }
    }

    internal fun invariant(id: Int): Invariant = denseInvariants?.get(id) ?: checkNotNull(clauseScoring)[id]

    internal val hasSteppedInvariants: Boolean get() = denseInvariants?.any { it is SteppedIntInvariant } == true

    /** Read-only invariant occurrences indexed by Boolean variable, materialized on first request. */
    val boolOccurrences: Array<IntArray> get() = booleanOccurrences.arrays

    /** Compile [problem], retaining exact linear rows when sums over [domains] can leave the 64-bit range. */
    constructor(problem: Problem, domains: Array<IntDomain>? = null) :
        this(preparation(problem, domains).asSequence().filterNotNull().first())

    /** Compile private scoring mechanisms from the selected canonical source. */
    constructor(problem: Problem, selection: PreparedFactorProjections, domains: Array<IntDomain>? = null) :
        this(preparation(problem, domains, selection).asSequence().filterNotNull().first())

    internal companion object {
        fun preparation(
            problem: Problem,
            domains: Array<IntDomain>?,
            selection: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
        ): Iterator<LocalSearchProblem?> =
            sequence<LocalSearchProblem?> {
                selection?.requireSource(problem)
                val clauses = if (isBuiltInClauseModel(problem, selection)) ClauseScoring(problem.numFactors) else null
                val invariants = if (clauses == null) arrayOfNulls<Invariant>(problem.numFactors) else null
                val tableCaches = HashMap<Int, MutableMap<LongArray, TableGroupCache>>()
                yield(null)
                val boolOccurrences = booleanOccurrenceBuilder(
                    problem.numBoolVars, problem.numFactors.takeIf { clauses != null },
                )
                val intCounts = IntArray(problem.numIntVars)
                yield(null)
                val realCounts = IntArray(problem.numRealVars)
                yield(null)
                val intSeen = IntArray(problem.numIntVars)
                yield(null)
                val realSeen = IntArray(problem.numRealVars)
                yield(null)
                for (from in 0 until problem.numFactors step PROJECTION_BATCH) {
                    for (fid in from until minOf(from + PROJECTION_BATCH, problem.numFactors)) {
                        val factor = problem.factors[fid]
                        if (clauses != null) {
                            clauses.add(fid, ClauseInvariant.of(factor as Clause))
                            for (variable in factor.boolVars) boolOccurrences.count(variable, fid)
                            continue
                        }
                        val invariant = if (factor is Table && factor.hi == null &&
                            (selection == null || selection.usesBuiltInScoring(fid))
                        ) {
                            val cache = tableCaches.getOrPut(factor.arity) { HashMap() }.getOrPut(factor.tuples) {
                                TableGroupCache(factor.arity, factor.tuples, null)
                            }
                            factor.tableInvariantProjection(cache)
                        } else {
                            selection?.invariant(fid, domains) ?: factor.invariantProjection(domains)
                        }
                        checkNotNull(invariants)[fid] = invariant
                        if (invariant === NoInvariant) continue
                        for (variable in factor.boolVars) boolOccurrences.count(variable, fid)
                        factor.intVars.forEachVariableOnce(intSeen, fid) { intCounts[it]++ }
                        factor.variables.reals.forEachVariableOnce(realSeen, fid) { realCounts[it]++ }
                    }
                    yield(null)
                }
                with(boolOccurrences) { allocate() }
                val intOccurrences = allocateOccurrences(intCounts)
                val realOccurrences = allocateOccurrences(realCounts)
                for (counts in listOf(intCounts, realCounts, intSeen, realSeen)) {
                    for (from in counts.indices step PROJECTION_BATCH) {
                        counts.fill(0, from, minOf(from + PROJECTION_BATCH, counts.size))
                        yield(null)
                    }
                }
                for (from in 0 until problem.numFactors step PROJECTION_BATCH) {
                    for (fid in from until minOf(from + PROJECTION_BATCH, problem.numFactors)) {
                        if (invariants?.get(fid) === NoInvariant) continue
                        val factor = problem.factors[fid]
                        for (variable in factor.boolVars) boolOccurrences.append(variable, fid)
                        factor.intVars.forEachVariableOnce(intSeen, fid) { intOccurrences[it][intCounts[it]++] = fid }
                        factor.variables.reals.forEachVariableOnce(realSeen, fid) {
                            realOccurrences[it][realCounts[it]++] = fid
                        }
                    }
                    yield(null)
                }
                val partitions = ArrayList<PartitionSequence>()
                for (partition in partitionSequencePreparation(problem, domains, intOccurrences)) {
                    if (partition == null) yield(null) else partitions.add(partition)
                }
                val publishedOccurrences = boolOccurrences.build()
                projectionHeapCensus("scoring publish factors=${problem.numFactors} vars=${problem.numBoolVars} " +
                    "clauseScoring=${clauses != null} indexedClauses=${clauses?.indexedCount} " +
                    publishedOccurrences.backingCensus())
                @Suppress("UNCHECKED_CAST")
                yield(LocalSearchProblem(
                    problem, invariants as Array<Invariant>?, clauses, selection,
                    publishedOccurrences, intOccurrences, realOccurrences, partitions,
                ))
            }.iterator()

        private suspend fun SequenceScope<LocalSearchProblem?>.isBuiltInClauseModel(
            problem: Problem,
            selection: PreparedFactorProjections?,
        ): Boolean {
            if (problem.numIntVars != 0 || problem.numRealVars != 0 || selection?.builtInScoring == false) return false
            for (id in 0 until problem.numFactors) {
                if (problem.factors[id] !is Clause) return false
                if ((id + 1) % PROJECTION_BATCH == 0) yield(null)
            }
            return true
        }

        private inline fun IntArray.forEachVariableOnce(seen: IntArray, factorId: Int, action: (Int) -> Unit) {
            // The invariant updates all repeated positions itself; a move dispatches to it once.
            val stamp = factorId + 1
            for (v in this) {
                if (seen[v] == stamp) continue
                seen[v] = stamp
                action(v)
            }
        }

        private suspend fun SequenceScope<LocalSearchProblem?>.booleanOccurrenceBuilder(
            variableCount: Int,
            clauseFactorCount: Int?,
        ): BooleanOccurrenceIndex.Builder {
            val positions = IntArray(variableCount)
            yield(null)
            val counts = IntArray(variableCount)
            yield(null)
            return BooleanOccurrenceIndex.Builder(positions, counts, clauseFactorCount)
        }

        private suspend fun SequenceScope<LocalSearchProblem?>.allocateOccurrences(counts: IntArray): Array<IntArray> {
            val out = arrayOfNulls<IntArray>(counts.size)
            yield(null)
            for (from in counts.indices step PROJECTION_BATCH) {
                for (v in from until minOf(from + PROJECTION_BATCH, counts.size)) {
                    out[v] = if (counts[v] == 0) emptyIntArray() else IntArray(counts[v])
                }
                yield(null)
            }
            @Suppress("UNCHECKED_CAST")
            return out as Array<IntArray>
        }
    }
}
