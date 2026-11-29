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
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

// Greedy weighted clique growth as in Atamtürk, Nemhauser and Savelsbergh, "Conflict graphs in
// solving integer programming problems", Eur. J. Oper. Res. 2000, https://doi.org/10.1016/S0377-2217(99)00015-6.
internal class CliqueCutSeparator : CutSeparator {
    override val family: CutFamily = CutFamily.CLIQUE

    override fun separate(ctx: CutContext): List<Cut> {
        val source = ctx.relaxation.sourceMap ?: return emptyList()
        if (source.model !== ctx.problem) return emptyList()
        val work = CliqueSeparationWork(ctx.cancellation)
        val cuts = ArrayList<Cut>()
        try {
            work.checkpoint()
            CliqueCutSearch(ctx, source, work).findCuts(cuts)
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
) {
    private val graph = ConflictGraph(ctx.problem, work) { weight(it) > 0.0 }
    private val emitted = HashSet<String>()
    private val premises = MutableIntObjectMap<CutProofFact>()

    fun findCuts(cuts: MutableList<Cut>) {
        for (seed in 0 until graph.groupCount) {
            val candidates = graph.candidates(seed)
            if (candidates.isEmpty()) continue
            val base = graph.group(seed).members
            val witnesses = IntHashSet()
            val clique = extend(base, candidates, witnesses)
            if (clique.size == base.size || clique.sumOf(::weight) <= 1.0 + VIOLATION_TOLERANCE ||
                graph.containsClique(clique)
            ) {
                continue
            }
            witnesses.add(seed)
            toCut(clique, witnesses)?.let(cuts::add)
        }
    }

    private fun extend(base: IntArray, candidates: IntArray, witnesses: IntHashSet): IntArray {
        work.visit(candidates.size.toLong() * searchCost(candidates.size))
        val weights = DoubleArray(candidates.size) { weight(candidates[it]) }
        val ranked = argsortBy(candidates.size) { a, b ->
            val byWeight = weights[b].compareTo(weights[a])
            if (byWeight == 0) candidates[a].compareTo(candidates[b]) else byWeight
        }
        val clique = IntArrayList(base.size).apply { addAll(base) }
        val candidateSources = IntArrayList()
        for (index in ranked) {
            val literal = candidates[index]
            candidateSources.clear()
            for (i in 0 until clique.size) {
                val edge = graph.edgeSource(literal, clique[i])
                if (edge == ConflictGraph.NO_EDGE) break
                candidateSources.add(edge)
            }
            if (candidateSources.size != clique.size) continue
            for (i in 0 until candidateSources.size) {
                work.visit()
                witnesses.add(candidateSources[i])
            }
            clique.add(literal)
        }
        return clique.toIntArray()
    }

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
        return Cut(columns.copyOf(size), coefficients.copyOf(size), Relation.LE, bound, global = true, provenance = proof)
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

    companion object {
        private const val VIOLATION_TOLERANCE = 1e-6
    }
}

internal class CliqueSeparationWork(private val cancellation: ExecutionControl) {
    private var remaining = 1_000_000L
    private var pending = 0L

    fun visit(units: Int = 1) = visit(units.toLong())

    fun visit(units: Long) {
        if (units > remaining) throw CliqueSeparationStopped()
        remaining -= units
        pending += units
        if (pending >= 256L) checkpoint()
    }

    fun checkpoint() {
        flush()
        if (cancellation()) throw CliqueSeparationStopped()
    }

    fun flush() {
        if (pending == 0L) return
        cancellation.charge(pending)
        pending = 0L
    }
}

private class CliqueSeparationStopped : RuntimeException()
