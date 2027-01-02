package com.eignex.klause.lp.cut

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.CutAuxiliaryDefinition
import com.eignex.klause.lp.engine.CutExpression
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutProofFact
import com.eignex.klause.lp.engine.CutProvenance
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.Relation
import com.eignex.util.numbers.BigFraction

internal fun atMostOneCut(
    source: CutSource,
    model: Any,
    facts: List<CutProofFact> = emptyList(),
    assumptions: Set<String> = emptySet(),
    auxiliaryDefinitions: Map<CutSource, CutAuxiliaryDefinition> = emptyMap(),
): SourceCut {
    val expression = CutExpression(mapOf(source to BigFraction.ONE))
    return SourceCut(expression, Relation.LE, BigFraction.ONE, CutProvenance(model, 0, facts, assumptions,
        conclusion = CutPremise.Row(expression, Relation.LE, BigFraction.ONE),
        auxiliaryDefinitions = auxiliaryDefinitions))
}

// The cut `source <= 1` proved from the global bounds `0 <= source <= 1`.
internal fun zeroOneBoundCut(source: CutSource, model: Any, assumptions: Set<String> = emptySet()): SourceCut {
    val expression = CutExpression(mapOf(source to BigFraction.ONE))
    val bounds = listOf(CutPremise.Bound(expression, false, BigFraction.ZERO),
        CutPremise.Bound(expression, true, BigFraction.ONE))
    return atMostOneCut(source, model, bounds.map { CutProofFact(it, true) }, assumptions)
}

internal fun andClauses(target: Int, l1: Int, l2: Int): List<Clause> = listOf(
    Clause(intArrayOf(Lit.negate(target), l1)),
    Clause(intArrayOf(Lit.negate(target), l2)),
    Clause(intArrayOf(target, Lit.negate(l1), Lit.negate(l2))),
)
