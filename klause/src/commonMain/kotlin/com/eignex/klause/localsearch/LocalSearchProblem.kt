package com.eignex.klause.localsearch

import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.util.arrays.emptyIntArray

private const val PROJECTION_BATCH = 256

/** Local-search-engine projection of an immutable `Problem`. */
class LocalSearchProblem private constructor(
    /** Immutable model data compiled by this projection. */
    val problem: Problem,
    /** One local-search invariant per model factor. */
    val invariants: Array<out Invariant>,
    internal val selection: PreparedFactorProjections?,
    /** Borrowed read-only invariant occurrences indexed by Boolean variable. */
    val boolOccurrences: Array<IntArray>,
    /** Borrowed read-only invariant occurrences indexed by integer variable. */
    val intOccurrences: Array<IntArray>,
    /** Borrowed read-only invariant occurrences indexed by real variable, empty without continuous columns. */
    val realOccurrences: Array<IntArray>,
    internal val partitions: List<PartitionSequence>,
) {
    private constructor(compiled: LocalSearchProblem) : this(
        compiled.problem, compiled.invariants, compiled.selection, compiled.boolOccurrences,
        compiled.intOccurrences, compiled.realOccurrences, compiled.partitions,
    )

    /** Compile [problem], retaining exact linear rows when sums over [domains] can leave the 64-bit range. */
    constructor(problem: Problem, domains: Array<IntDomain>? = null) :
        this(preparation(problem, domains).asSequence().filterNotNull().first())

    /** Compile private scoring mechanisms from the selected canonical source. */
    constructor(problem: Problem, selection: PreparedFactorProjections, domains: Array<IntDomain>? = null) :
        this(preparation(problem, domains, selection).asSequence().filterNotNull().first())

    internal companion object {
        fun objectiveBoundPreparation(
            overlay: LocalSearchModel,
            advanceBase: () -> LocalSearchProblem?,
        ): Iterator<LocalSearchProblem?> = sequence<LocalSearchProblem?> {
            var base = advanceBase()
            while (base == null) {
                yield(null)
                base = advanceBase()
            }
            val problem = overlay.problem
            val id = base.problem.numFactors
            require(problem.numFactors == id + 1)
            val bound = problem.factors[id] as ObjectiveBoundFactor
            val invariants = arrayOfNulls<Invariant>(problem.numFactors)
            yield(null)
            for (factorId in 0 until id) {
                require(problem.factors[factorId] === base.problem.factors[factorId])
                invariants[factorId] = base.invariants[factorId]
                if ((factorId + 1) % PROJECTION_BATCH == 0) yield(null)
            }
            invariants[id] = overlay.selection?.invariant(id, overlay.domains)
                ?: bound.invariantProjection(overlay.domains)
            yield(null)
            val boolOccurrences = appendOccurrence(base.boolOccurrences, bound.boolVars, id)
            val intOccurrences = appendOccurrence(base.intOccurrences, bound.intVars, id)
            val realOccurrences = appendOccurrence(base.realOccurrences, bound.realVars, id)
            @Suppress("UNCHECKED_CAST")
            yield(LocalSearchProblem(
                problem, invariants as Array<Invariant>, overlay.selection,
                boolOccurrences, intOccurrences, realOccurrences, base.partitions,
            ))
        }.iterator()

        private suspend fun SequenceScope<LocalSearchProblem?>.appendOccurrence(
            rows: Array<IntArray>,
            variables: IntArray,
            factorId: Int,
        ): Array<IntArray> {
            if (variables.isEmpty()) return rows
            val appended = rows.copyOf()
            yield(null)
            for (index in variables.indices) {
                val variable = variables[index]
                appended[variable] = rows[variable] + factorId
                if ((index + 1) % PROJECTION_BATCH == 0) yield(null)
            }
            return appended
        }

        fun preparation(
            problem: Problem,
            domains: Array<IntDomain>?,
            selection: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
        ): Iterator<LocalSearchProblem?> =
            sequence<LocalSearchProblem?> {
                selection?.requireSource(problem)
                val invariants = arrayOfNulls<Invariant>(problem.numFactors)
                val tableCaches = HashMap<Int, MutableMap<LongArray, TableGroupCache>>()
                yield(null)
                val boolCounts = IntArray(problem.numBoolVars)
                yield(null)
                val intCounts = IntArray(problem.numIntVars)
                yield(null)
                val realCounts = IntArray(problem.numRealVars)
                yield(null)
                val boolSeen = IntArray(problem.numBoolVars)
                yield(null)
                val intSeen = IntArray(problem.numIntVars)
                yield(null)
                val realSeen = IntArray(problem.numRealVars)
                yield(null)
                for (from in 0 until problem.numFactors step PROJECTION_BATCH) {
                    for (fid in from until minOf(from + PROJECTION_BATCH, problem.numFactors)) {
                        val factor = problem.factors[fid]
                        invariants[fid] = if (factor is Table && factor.hi == null &&
                            (selection == null || selection.usesBuiltInScoring(fid))
                        ) {
                            val cache = tableCaches.getOrPut(factor.arity) { HashMap() }.getOrPut(factor.tuples) {
                                TableGroupCache(factor.arity, factor.tuples, null)
                            }
                            factor.tableInvariantProjection(cache)
                        } else {
                            selection?.invariant(fid, domains) ?: factor.invariantProjection(domains)
                        }
                        if (invariants[fid] === NoInvariant) continue
                        factor.boolVars.forEachVariableOnce(boolSeen, fid) { boolCounts[it]++ }
                        factor.intVars.forEachVariableOnce(intSeen, fid) { intCounts[it]++ }
                        factor.variables.reals.forEachVariableOnce(realSeen, fid) { realCounts[it]++ }
                    }
                    yield(null)
                }
                val boolOccurrences = allocateOccurrences(boolCounts)
                val intOccurrences = allocateOccurrences(intCounts)
                val realOccurrences = allocateOccurrences(realCounts)
                for (counts in listOf(boolCounts, intCounts, realCounts, boolSeen, intSeen, realSeen)) {
                    for (from in counts.indices step PROJECTION_BATCH) {
                        counts.fill(0, from, minOf(from + PROJECTION_BATCH, counts.size))
                        yield(null)
                    }
                }
                for (from in 0 until problem.numFactors step PROJECTION_BATCH) {
                    for (fid in from until minOf(from + PROJECTION_BATCH, problem.numFactors)) {
                        if (invariants[fid] === NoInvariant) continue
                        val factor = problem.factors[fid]
                        factor.boolVars.forEachVariableOnce(boolSeen, fid) {
                            boolOccurrences[it][boolCounts[it]++] = fid
                        }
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
                @Suppress("UNCHECKED_CAST")
                yield(LocalSearchProblem(
                    problem, invariants as Array<Invariant>, selection,
                    boolOccurrences, intOccurrences, realOccurrences, partitions,
                ))
            }.iterator()

        private inline fun IntArray.forEachVariableOnce(seen: IntArray, factorId: Int, action: (Int) -> Unit) {
            // The invariant updates all repeated positions itself; a move dispatches to it once.
            val stamp = factorId + 1
            for (v in this) {
                if (seen[v] == stamp) continue
                seen[v] = stamp
                action(v)
            }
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
