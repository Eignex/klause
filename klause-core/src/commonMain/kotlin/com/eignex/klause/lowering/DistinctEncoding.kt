package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.TranscendentalDistinct
import com.eignex.klause.ir.TranscendentalFormula

@InternalKlauseApi
fun polynomialDistinctEncoding(distinct: PolynomialDistinct, checkpoint: () -> Unit): PolynomialRealFormula =
    PolynomialRealFormula.And(
        pairwise(distinct.operands, checkpoint) { left, right ->
            PolynomialRealFormula.Atom(left, PolynomialRelation.NE, right)
        },
    )

@InternalKlauseApi
fun transcendentalDistinctEncoding(
    distinct: TranscendentalDistinct,
    checkpoint: () -> Unit,
): TranscendentalFormula = TranscendentalFormula.And(
    pairwise(distinct.operands, checkpoint) { left, right ->
        TranscendentalFormula.Atom(left, PolynomialRelation.NE, right)
    },
)

private inline fun <T, R> pairwise(operands: List<T>, checkpoint: () -> Unit, relate: (T, T) -> R): List<R> {
    checkpoint()
    val relations = ArrayList<R>()
    for (first in operands.indices) {
        for (second in first + 1 until operands.size) {
            checkpoint()
            relations += relate(operands[first], operands[second])
        }
    }
    checkpoint()
    return relations
}
