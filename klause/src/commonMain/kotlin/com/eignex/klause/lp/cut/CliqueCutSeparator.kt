package com.eignex.klause.lp.cut

import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutExpression
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutProofFact
import com.eignex.klause.lp.engine.CutProvenance
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutSourceKind
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CutSourceMap
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

// Greedy weighted clique growth as in Atamtürk, Nemhauser and Savelsbergh, "Conflict graphs in
// solving integer programming problems", Eur. J. Oper. Res. 2000, https://doi.org/10.1016/S0377-2217(99)00015-6.
internal class CliqueCutSeparator(private val proofTerms: Int = CutMappingLimits().terms) : CutSeparator {
    override val family: CutFamily = CutFamily.CLIQUE

    override fun separate(ctx: CutContext): List<Cut> {
        val source = ctx.relaxation.sourceMap ?: return emptyList()
        if (source.model !== ctx.problem || ctx.relaxation.model.n > proofTerms) return emptyList()
        val work = CliqueSeparationWork(ctx.cancellation, ctx.onWork, ctx.tuning.separatorWorkLimit)
        val cuts = ArrayList<Cut>()
        try {
            work.checkpoint()
            CliqueCutSearch(ctx, source, work, proofTerms).findCuts(cuts)
        } catch (_: CliqueSeparationStopped) {
            // Only complete cliques can reach the output.
        } finally {
            work.flush()
        }
        return cuts
    }
}

private class CliqueCutSearch(
    private val ctx: CutContext,
    private val source: CutSourceMap,
    private val work: CliqueSeparationWork,
    private val proofTerms: Int,
) {
    private val graph = SignedConflictGraph(ctx.problem, work) { weight(it) > 0.0 }
    private val emitted = HashSet<String>()
    private val premises = MutableIntObjectMap<CutProofFact>()

    fun findCuts(cuts: MutableList<Cut>) {
        val shared = graph.sharedLiterals()
        for (index in rank(shared)) {
            separateFrom(intArrayOf(shared[index]), SignedConflictGraph.NO_EDGE)?.let(cuts::add)
        }
        for (seed in 0 until graph.groupCount) {
            separateFrom(graph.group(seed).members, seed)?.let(cuts::add)
        }
    }

    private fun separateFrom(base: IntArray, seed: Int): Cut? {
        val candidates = graph.candidates(base, seed)
        if (candidates.isEmpty()) return null
        val witnesses = IntHashSet()
        if (seed != SignedConflictGraph.NO_EDGE) witnesses.add(seed)
        val clique = extend(base, candidates, witnesses)
        val violation = 1.0 + cutViolationTolerance(ctx.feasibilityTolerance)
        if (clique.size == base.size || clique.sumOf(::weight) <= violation || graph.containsClique(clique)) {
            return null
        }
        return toCut(clique, witnesses)
    }

    private fun rank(literals: IntArray): IntArray {
        work.visit(literals.size.toLong() * searchCost(literals.size))
        val weights = DoubleArray(literals.size) { weight(literals[it]) }
        return argsortBy(literals.size) { a, b ->
            val byWeight = weights[b].compareTo(weights[a])
            if (byWeight == 0) literals[a].compareTo(literals[b]) else byWeight
        }
    }

    private fun extend(base: IntArray, candidates: IntArray, witnesses: IntHashSet): IntArray {
        val clique = IntArrayList(base.size).apply { addAll(base) }
        val candidateSources = IntHashSet()
        var extent = base.size + 1L
        witnesses.forEach { extent += proofExtent(it) }
        for (index in rank(candidates)) {
            val literal = candidates[index]
            candidateSources.clear()
            var extra = 1L
            var adjacent = true
            for (i in 0 until clique.size) {
                val edge = graph.edgeSource(literal, clique[i], witnesses, candidateSources)
                if (edge == SignedConflictGraph.NO_EDGE) {
                    adjacent = false
                    break
                }
                if (edge !in witnesses && candidateSources.add(edge)) extra += proofExtent(edge)
            }
            // Grow only while the existing source mapper can carry the complete proof.
            if (!adjacent || extent + extra > proofTerms) continue
            candidateSources.forEach { witnesses.add(it) }
            extent += extra
            clique.add(literal)
        }
        return clique.toIntArray()
    }

    // A source fact has one slot plus its expression header and at most one term per literal.
    private fun proofExtent(group: Int): Long = graph.group(group).source.size + 2L

    private fun weight(literal: Int): Double {
        val col = column(literal)
        if (col !in ctx.primal.indices || ctx.relaxation.model.colContinuous[col]) return 0.0
        val value = ctx.primal[col]
        if (!value.isFinite()) return 0.0
        return if (Lit.isPositive(literal)) value else 1.0 - value
    }

    private fun column(literal: Int): Int = ctx.relaxation.boolColOf[Lit.variable(literal)]

    private fun toCut(clique: IntArray, witnesses: IntHashSet): Cut? {
        work.visit(clique.size.toLong() * searchCost(clique.size))
        clique.sort()
        val columns = IntArray(clique.size)
        val coefficients = LongArray(clique.size)
        var bound = 1L
        var size = 0
        var i = 0
        while (i < clique.size) {
            val literal = clique[i++]
            if (i < clique.size && Lit.negate(literal) == clique[i]) {
                i++
                bound--
            } else {
                val positive = Lit.isPositive(literal)
                columns[size] = column(literal)
                coefficients[size++] = if (positive) 1L else -1L
                if (!positive) bound--
            }
        }
        val key = buildString {
            append(bound)
            for (j in 0 until size) append(':').append(columns[j]).append(',').append(coefficients[j])
        }
        if (!emitted.add(key)) return null
        work.visit(witnesses.size.toLong() * searchCost(witnesses.size))
        val facts = witnesses.toIntArray().apply { sort() }.map { group ->
            work.visit()
            premises.getOrPut(group) { sourcePremise(graph.group(group).source) }
        }
        work.checkpoint()
        val proof = CutProvenance(source.model, source.epoch, facts, family = CutFamily.CLIQUE)
        return Cut(
            SparseLongRow.take(columns.copyOf(size), coefficients.copyOf(size)),
            Relation.LE,
            bound,
            global = true,
            provenance = proof,
        )
    }

    private fun sourcePremise(literals: IntArray): CutProofFact {
        val coefficients = MutableIntLongMap()
        var bound = 1L
        for (literal in literals) {
            work.visit()
            val positive = Lit.isPositive(literal)
            coefficients.addTo(Lit.variable(literal), if (positive) 1L else -1L)
            if (!positive) bound--
        }
        val terms = HashMap<CutSource, BigFraction>()
        coefficients.forEach { variable, coefficient ->
            work.visit()
            if (coefficient != 0L) terms[CutSource(CutSourceKind.BOOLEAN, variable)] = BigFraction.ofLong(coefficient)
        }
        val row = CutPremise.Row(CutExpression(terms), Relation.LE, BigFraction.ofLong(bound))
        return CutProofFact(row, global = true)
    }
}

internal class CliqueSeparationWork(
    private val cancellation: ExecutionControl,
    private val onWork: (Long) -> Unit,
    workLimit: Long = CutTuning.DEFAULT.separatorWorkLimit,
) {
    private var remaining = workLimit
    private var pending = 0L

    fun visit(units: Int = 1) = visit(units.toLong())

    fun visit(units: Long) {
        if (units > remaining) throw CliqueSeparationStopped()
        remaining -= units
        pending += units
        if (pending >= SEPARATOR_POLL_BATCH) checkpoint()
    }

    fun checkpoint() {
        flush()
        if (cancellation()) throw CliqueSeparationStopped()
    }

    fun flush() {
        if (pending == 0L) return
        val units = pending
        pending = 0L
        cancellation.charge(units)
        onWork(units)
    }
}

private class CliqueSeparationStopped : RuntimeException()
