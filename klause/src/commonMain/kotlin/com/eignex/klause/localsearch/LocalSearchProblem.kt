package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.paused
import com.eignex.klause.util.pollStop
import com.eignex.util.arrays.emptyIntArray

internal class LocalSearchOccurrences(val bools: Array<IntArray>, val ints: Array<IntArray>, val reals: Array<IntArray>)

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
    internal val hasSteppedInvariants: Boolean,
) {
    private constructor(compiled: LocalSearchProblem) : this(
        compiled.problem, compiled.invariants, compiled.selection, compiled.boolOccurrences,
        compiled.intOccurrences, compiled.realOccurrences, compiled.partitions, compiled.hasSteppedInvariants,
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
            batch: ExecutionControl,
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
            val invariants = paused(arrayOfNulls<Invariant>(problem.numFactors))
            for (factorId in 0 until id) {
                require(problem.factors[factorId] === base.problem.factors[factorId])
                invariants[factorId] = base.invariants[factorId]
                batch.charge(1L)
                if ((factorId + 1) % LOCAL_SEARCH_PROJECTION_BATCH == 0) yield(null)
            }
            invariants[id] = overlay.selection?.invariant(id, overlay.domains)
                ?: bound.invariantProjection(overlay.domains)
            batch.charge(1L + bound.boolVars.size + bound.intVars.size + bound.realVars.size)
            yield(null)
            val boolOccurrences = appendOccurrence(base.boolOccurrences, bound.boolVars, id, batch)
            val intOccurrences = appendOccurrence(base.intOccurrences, bound.intVars, id, batch)
            val realOccurrences = appendOccurrence(base.realOccurrences, bound.realVars, id, batch)
            @Suppress("UNCHECKED_CAST")
            yield(LocalSearchProblem(
                problem, invariants as Array<Invariant>, overlay.selection,
                boolOccurrences, intOccurrences, realOccurrences, base.partitions,
                base.hasSteppedInvariants || invariants[id] is SteppedIntInvariant,
            ))
        }.iterator()

        private suspend fun SequenceScope<LocalSearchProblem?>.appendOccurrence(
            rows: Array<IntArray>,
            variables: IntArray,
            factorId: Int,
            batch: ExecutionControl,
        ): Array<IntArray> {
            if (variables.isEmpty()) return rows
            val appended = rows.copyOf()
            batch.charge(rows.size.toLong())
            yield(null)
            for (index in variables.indices) {
                val variable = variables[index]
                appended[variable] = rows[variable] + factorId
                batch.charge(appended[variable].size.toLong())
                if ((index + 1) % LOCAL_SEARCH_PROJECTION_BATCH == 0) yield(null)
            }
            return appended
        }

        fun preparation(
            problem: Problem,
            domains: Array<IntDomain>?,
            selection: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
            batch: ExecutionControl = ExecutionControl.Never,
        ): Iterator<LocalSearchProblem?> =
            sequence<LocalSearchProblem?> {
                selection?.requireSource(problem)
                val invariants = arrayOfNulls<Invariant>(problem.numFactors)
                val tableCaches = paused(HashMap<Int, MutableMap<LongArray, TableGroupCache>>())
                var stepped = false
                val occurrences = checkNotNull(collectOccurrences(problem, batch) { fid, build ->
                    if (build) {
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
                        if (invariants[fid] is SteppedIntInvariant) stepped = true
                    }
                    invariants[fid] !== NoInvariant
                })
                val partitions = ArrayList<PartitionSequence>()
                for (partition in partitionSequencePreparation(problem, domains, occurrences.ints)) {
                    if (partition == null) yield(null) else partitions.add(partition)
                }
                @Suppress("UNCHECKED_CAST")
                yield(LocalSearchProblem(
                    problem, invariants as Array<Invariant>, selection,
                    occurrences.bools, occurrences.ints, occurrences.reals, partitions, stepped,
                ))
            }.iterator()

        fun adjacencyOccurrences(problem: BakedProblem, cancellation: ExecutionControl): LocalSearchOccurrences? {
            val selection = problem.factorProjections
            val steps = sequence<LocalSearchOccurrences?> {
                val occurrences = collectOccurrences(problem, cancellation) { fid, _ ->
                    val scoring = selection?.capabilities(fid)?.scoring
                        ?: BuiltInScoringProjectionProvider.select(problem.factors[fid])?.capability
                        ?: ScoringCapability.UNSUPPORTED
                    check(scoring != ScoringCapability.UNSUPPORTED) { "unsupported local-search route for factor $fid" }
                    scoring != ScoringCapability.INERT
                }
                if (occurrences != null) yield(occurrences)
            }.iterator()
            while (!cancellation() && steps.hasNext()) steps.next()?.let { return it }
            return null
        }

        private fun interface OccurrenceFilter {
            operator fun invoke(factorId: Int, build: Boolean): Boolean
        }

        private suspend fun <T> SequenceScope<T?>.collectOccurrences(
            problem: Problem,
            cancellation: ExecutionControl,
            include: OccurrenceFilter,
        ): LocalSearchOccurrences? {
            val boolCounts = paused(IntArray(problem.numBoolVars))
            val intCounts = paused(IntArray(problem.numIntVars))
            val realCounts = paused(IntArray(problem.numRealVars))
            val boolSeen = paused(IntArray(problem.numBoolVars))
            val intSeen = paused(IntArray(problem.numIntVars))
            val realSeen = paused(IntArray(problem.numRealVars))
            for (from in 0 until problem.numFactors step LOCAL_SEARCH_PROJECTION_BATCH) {
                for (fid in from until minOf(from + LOCAL_SEARCH_PROJECTION_BATCH, problem.numFactors)) {
                    if (!cancellation.visitOccurrence()) return null
                    if (!include(fid, true)) continue
                    val factor = problem.factors[fid]
                    if (!visitBooleans(problem, fid, boolSeen, cancellation) { boolCounts[it]++ }) {
                        return null
                    }
                    if (!visitVariables(factor.intVars, intSeen, fid, cancellation) { intCounts[it]++ }) return null
                    if (realSeen.isNotEmpty() && !visitVariables(factor.variables.reals, realSeen, fid, cancellation) {
                            realCounts[it]++
                        }) return null
                }
                yield(null)
            }
            val bools = allocateOccurrences(boolCounts, cancellation) ?: return null
            val ints = allocateOccurrences(intCounts, cancellation) ?: return null
            val reals = allocateOccurrences(realCounts, cancellation) ?: return null
            for (counts in listOf(boolCounts, intCounts, realCounts, boolSeen, intSeen, realSeen)) {
                for (from in counts.indices step LOCAL_SEARCH_PROJECTION_BATCH) {
                    val until = minOf(from + LOCAL_SEARCH_PROJECTION_BATCH, counts.size)
                    if (!cancellation.visitOccurrence(until - from)) return null
                    counts.fill(0, from, until)
                    yield(null)
                }
            }
            for (from in 0 until problem.numFactors step LOCAL_SEARCH_PROJECTION_BATCH) {
                for (fid in from until minOf(from + LOCAL_SEARCH_PROJECTION_BATCH, problem.numFactors)) {
                    if (!cancellation.visitOccurrence()) return null
                    if (!include(fid, false)) continue
                    val factor = problem.factors[fid]
                    if (!visitBooleans(problem, fid, boolSeen, cancellation) {
                            bools[it][boolCounts[it]++] = fid
                        }) return null
                    if (!visitVariables(factor.intVars, intSeen, fid, cancellation) {
                            ints[it][intCounts[it]++] = fid
                        }) return null
                    if (realSeen.isNotEmpty() && !visitVariables(factor.variables.reals, realSeen, fid, cancellation) {
                            reals[it][realCounts[it]++] = fid
                        }) return null
                }
                yield(null)
            }
            return LocalSearchOccurrences(bools, ints, reals)
        }

        private fun ExecutionControl.visitOccurrence(units: Int = 1): Boolean {
            if (this === ExecutionControl.Never) return true
            if (pollStop(units)) return false
            charge(units.toLong())
            return true
        }

        private suspend inline fun <T> SequenceScope<T?>.visitBooleans(
            problem: Problem,
            id: Int,
            seen: IntArray,
            cancellation: ExecutionControl,
            action: (Int) -> Unit,
        ): Boolean {
            val factor = problem.factors[id]
            // Clause scopes are decoded on access. Read the stored literals directly in both passes.
            return if (factor is Clause) {
                visitVariables(factor.literals, seen, id, cancellation, literals = true, action = action)
            } else {
                visitVariables(factor.boolVars, seen, id, cancellation, action = action)
            }
        }

        private suspend inline fun <T> SequenceScope<T?>.visitVariables(
            variables: IntArray,
            seen: IntArray,
            factorId: Int,
            cancellation: ExecutionControl,
            literals: Boolean = false,
            action: (Int) -> Unit,
        ): Boolean {
            // The invariant updates all repeated positions itself; a move dispatches to it once.
            val stamp = factorId + 1
            for (index in variables.indices) {
                if (index > 0 && index % LOCAL_SEARCH_PROJECTION_BATCH == 0) yield(null)
                if (!cancellation.visitOccurrence()) return false
                val v = if (literals) Lit.variable(variables[index]) else variables[index]
                if (seen[v] == stamp) continue
                seen[v] = stamp
                action(v)
            }
            return true
        }

        private suspend fun <T> SequenceScope<T?>.allocateOccurrences(
            counts: IntArray,
            cancellation: ExecutionControl,
        ): Array<IntArray>? {
            val out = paused(arrayOfNulls<IntArray>(counts.size))
            for (from in counts.indices step LOCAL_SEARCH_PROJECTION_BATCH) {
                for (v in from until minOf(from + LOCAL_SEARCH_PROJECTION_BATCH, counts.size)) {
                    if (!cancellation.visitOccurrence()) return null
                    out[v] = if (counts[v] == 0) emptyIntArray() else IntArray(counts[v])
                }
                yield(null)
            }
            @Suppress("UNCHECKED_CAST")
            return out as Array<IntArray>
        }
    }
}
