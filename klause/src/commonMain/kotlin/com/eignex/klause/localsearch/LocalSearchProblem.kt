package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.Factor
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
    internal val scoring: LocalSearchInvariantIndex,
    internal val selection: PreparedFactorProjections?,
    internal val booleanOccurrences: BooleanOccurrenceIndex,
    /** Invariant occurrences indexed by integer variable. */
    val intOccurrences: Array<IntArray>,
    /** Invariant occurrences indexed by real variable; empty for a model with no continuous column. */
    val realOccurrences: Array<IntArray>,
    internal val partitions: List<PartitionSequence>,
) {
    private constructor(compiled: LocalSearchProblem) : this(
        compiled.problem, compiled.scoring, compiled.selection, compiled.booleanOccurrences,
        compiled.intOccurrences, compiled.realOccurrences, compiled.partitions,
    )

    /** One local-search invariant per model factor. */
    val invariants: Array<out Invariant> get() = scoring.array

    /** Invariant occurrences indexed by Boolean variable. */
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
                val scoring = LocalSearchInvariantIndex(problem.numFactors)
                val tableCaches = HashMap<Int, MutableMap<LongArray, TableGroupCache>>()
                yield(null)
                val booleanIndex = BooleanOccurrenceIndex.Builder(problem.numBoolVars)
                yield(null)
                val intCounts = IntArray(problem.numIntVars)
                yield(null)
                val realCounts = IntArray(problem.numRealVars)
                yield(null)
                val boolSeen = SeenBooleans(problem.numBoolVars)
                yield(null)
                val intSeen = IntArray(problem.numIntVars)
                yield(null)
                val realSeen = IntArray(problem.numRealVars)
                yield(null)
                for (from in 0 until problem.numFactors step PROJECTION_BATCH) {
                    if (from % 2_097_152 == 0) println("% 5378 projection scan next=$from")
                    for (fid in from until minOf(from + PROJECTION_BATCH, problem.numFactors)) {
                        val factor = problem.factors[fid]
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
                        scoring.append(fid, factor, invariant)
                        if (invariant === NoInvariant) continue
                        boolSeen.forEachVariableOnce(factor, fid) { booleanIndex.count(it, fid) }
                        factor.intVars.forEachVariableOnce(intSeen, fid) { intCounts[it]++ }
                        factor.variables.reals.forEachVariableOnce(realSeen, fid) { realCounts[it]++ }
                    }
                    yield(null)
                }
                println("% 5378 projection allocate occurrence rows")
                val boolOccurrences = with(booleanIndex) { allocate() }
                val intOccurrences = allocateOccurrences(intCounts)
                val realOccurrences = allocateOccurrences(realCounts)
                for (counts in listOfNotNull(intCounts, realCounts, boolSeen.stamps, intSeen, realSeen)) {
                    for (from in counts.indices step PROJECTION_BATCH) {
                        counts.fill(0, from, minOf(from + PROJECTION_BATCH, counts.size))
                        yield(null)
                    }
                }
                for (from in 0 until problem.numFactors step PROJECTION_BATCH) {
                    if (from % 2_097_152 == 0) println("% 5378 projection scan next=$from")
                    for (fid in from until minOf(from + PROJECTION_BATCH, problem.numFactors)) {
                        if (scoring[fid] === NoInvariant) continue
                        val factor = problem.factors[fid]
                        boolSeen.forEachVariableOnce(factor, fid) { boolOccurrences.append(it, fid) }
                        factor.intVars.forEachVariableOnce(intSeen, fid) { intOccurrences[it][intCounts[it]++] = fid }
                        factor.variables.reals.forEachVariableOnce(realSeen, fid) {
                            realOccurrences[it][realCounts[it]++] = fid
                        }
                    }
                    yield(null)
                }
                println("% 5378 projection occurrence fill complete")
                val partitions = ArrayList<PartitionSequence>()
                for (partition in partitionSequencePreparation(problem, domains, intOccurrences)) {
                    if (partition == null) yield(null) else partitions.add(partition)
                }
                yield(LocalSearchProblem(
                    problem, scoring, selection,
                    boolOccurrences, intOccurrences, realOccurrences, partitions,
                ))
            }.iterator()

        private class SeenBooleans(private val size: Int) {
            var stamps: IntArray? = null
                private set

            inline fun forEachVariableOnce(factor: Factor, id: Int, action: (Int) -> Unit) {
                val vars = factor.boolVars
                if (factor is Clause || vars.size <= 1) {
                    for (v in vars) action(v)
                } else {
                    val seen = stamps ?: IntArray(size).also { stamps = it }
                    vars.forEachVariableOnce(seen, id, action)
                }
            }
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
