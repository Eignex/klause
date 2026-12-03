package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpExactCitedSide
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpExactSupport
import com.eignex.klause.lp.engine.LpScopedRows
import com.eignex.klause.lp.engine.forEachRationalColumn
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.solver.result.SmtStatsSink
import com.eignex.klause.solver.search.SearchContext
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource.Monotonic

internal class ScopedRefutationCensus(private val stats: SmtStatsSink) {
    private val retained = ArrayDeque<Proof>()

    fun remember(result: CertifiedLpResult, support: LpExactSupport, margin: Boolean, context: SearchContext) {
        val mark = Monotonic.markNow()
        val state = support.state
        val combination = captureCombination(result, state.model, margin, context)?.takeIf { it.evaluate(state) != null }
        if (context.cancelled()) return
        if (retained.size == 24) retained.removeFirst()
        retained.addLast(Proof(state.baseModel, state.rows, support.rows, support.sides, combination, margin))
        stage(if (margin) "STORED_MARGIN" else "STORED_CONFLICT")
        if (combination != null) stage("STORED_COMBINATION")
        stage("CAPTURE_NS", mark.elapsedNow().inWholeNanoseconds)
    }

    fun inspect(lp: LpPropagator, context: SearchContext): Boolean {
        val state = lp.state ?: return false
        if (state.conflict != null || retained.isEmpty()) return false
        val mark = Monotonic.markNow()
        stage("LOOKUP")
        try {
            for (index in retained.indices.reversed()) {
                if (context.cancelled()) return false
                val proof = retained[index]
                if (proof.base !== state.baseModel || proof.layout !== state.rows) continue
                stage("SAME_LAYOUT")
                val rebound = unchangedOrStronger(proof, state)
                val cited = rebound ?: proof.combination?.evaluate(state) ?: continue
                val rows = if (rebound != null) proof.rows else checkNotNull(proof.combination).rows
                if (lp.explainConflict(LpExactSupport(state, rows, cited), context) == null) {
                    stage("WITHOUT_CURRENT_REASON")
                    continue
                }
                stage(if (rebound != null) "MONOTONE_HIT" else "COMBINATION_HIT")
                stage(if (proof.margin) "MARGIN_HIT" else "CONFLICT_HIT")
                return true
            }
            return false
        } finally {
            stage("LOOKUP_NS", mark.elapsedNow().inWholeNanoseconds)
        }
    }

    fun ordinaryResult(conflict: Boolean, positivePoint: Boolean, elapsedNs: Long) {
        stage(if (conflict) "ORDINARY_CONFLICT" else if (positivePoint) "ORDINARY_POINT" else "ORDINARY_OTHER")
        stage("ORDINARY_LP_NS", elapsedNs)
    }

    private fun stage(key: String, value: Long = 1L) = stats.observeCompleteSearchStage("REFUTATION_REPLAY_$key", value)

    private fun captureCombination(
        result: CertifiedLpResult, model: ExactLpModel, margin: Boolean, context: SearchContext,
    ): Combination? {
        val multipliers = HashMap<Int, BigFraction>()
        if (margin) {
            val dual = result.bound?.dualMultipliers ?: return null
            if (dual.size != model.m) return null
            for (row in dual.indices) if (!dual[row].isZero) multipliers[row] = dual[row]
        } else {
            val conflict = result.rationalConflict ?: return null
            for (entry in conflict.rows.indices) {
                val row = conflict.rows[entry]
                if (row !in 0 until model.m) return null
                val value = conflict.multipliers[entry]
                multipliers[row] = (multipliers[row] ?: BigFraction.ZERO) - value
            }
        }
        var constant = if (margin) model.objective.constant.value +
            model.objective.externalConstant.value * model.objective.scale.value else BigFraction.ZERO
        for ((row, multiplier) in multipliers) constant += multiplier * model.rhs(row).value
        val terms = ArrayList<Term>()
        for (column in 0 until model.numVars) {
            if (context.cancelled()) return null
            var coefficient = if (margin) model.objective.cost(column).value else BigFraction.ZERO
            model.forEachRationalColumn(column) { row, value ->
                multipliers[row]?.let { coefficient -= it * value }
            }
            if (!coefficient.isZero) terms += Term(column, coefficient, upper = coefficient.signum() < 0)
        }
        val rowIndices = multipliers.keys.filterTo(LinkedHashSet()) { !checkNotNull(multipliers[it]).isZero }
        terms.forEach { if (it.column >= model.n) rowIndices += it.column - model.n }
        return Combination(constant, terms, rowIndices.sorted().map { it to model.row(it) }, margin)
    }

    private fun unchangedOrStronger(proof: Proof, state: LpExactState): List<LpExactCitedSide>? {
        val cited = ArrayList<LpExactCitedSide>(proof.sides.size)
        for (old in proof.sides) {
            val live = state.activeSide(old.column, old.upper) ?: return null
            if (!sameEndpoint(live.side, old.side) && !live.side.strongerThan(old.side, old.upper)) return null
            cited += LpExactCitedSide(old.column, old.upper, live.side, live.witness)
        }
        return cited
    }

    private fun sameEndpoint(left: ExactLpSide, right: ExactLpSide): Boolean =
        left.number.value == right.number.value && left.strict == right.strict

    private data class Proof(
        val base: ExactLpModel,
        val layout: LpScopedRows,
        val rows: List<Pair<Int, ExactLpRow>>,
        val sides: List<LpExactCitedSide>,
        val combination: Combination?,
        val margin: Boolean,
    )

    private data class Term(val column: Int, val coefficient: BigFraction, val upper: Boolean)

    private class Combination(
        val constant: BigFraction, val terms: List<Term>, val rows: List<Pair<Int, ExactLpRow>>, val margin: Boolean,
    ) {
        fun evaluate(state: LpExactState): List<LpExactCitedSide>? {
            var minimum = constant
            var strict = false
            val sides = ArrayList<LpExactCitedSide>(terms.size)
            for (term in terms) {
                val live = state.activeSide(term.column, term.upper) ?: return null
                minimum += term.coefficient * live.side.number.value
                strict = strict || live.side.strict
                sides += LpExactCitedSide(term.column, term.upper, live.side, live.witness)
            }
            return sides.takeIf { minimum.signum() > 0 || (minimum.isZero && (margin || strict)) }
        }
    }
}
