package com.eignex.klause.formats

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun functionVariable(index: Int): TranscendentalExpression.Variable =
    TranscendentalExpression.Variable(SourceRealId(index))

@InternalKlauseApi
fun functionConstant(value: BigFraction): TranscendentalExpression.Constant =
    TranscendentalExpression.Constant(PolynomialExpression.Constant.of(value))

@InternalKlauseApi
fun functionEquality(
    left: TranscendentalExpression,
    right: TranscendentalExpression,
): TranscendentalFormula = TranscendentalFormula.Atom(left, PolynomialRelation.EQ, right)
