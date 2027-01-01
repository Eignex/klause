package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

internal fun smtPolynomialDeclarationBounds(
    semantics: EffectiveSourceSemantics,
    integers: Collection<Int>,
    reals: Collection<Int>,
    cancellation: ExecutionControl,
): List<PolynomialRealFormula> {
    val formulas = ArrayList<PolynomialRealFormula>()
    visitSmtDeclarationBounds(semantics, integers, reals, cancellation) { id, _, lower, value ->
        formulas.add(PolynomialRealFormula.Atom(
            PolynomialExpression.Variable(SourceRealId(id)),
            if (lower) PolynomialRelation.GE else PolynomialRelation.LE,
            PolynomialExpression.Constant.of(value.fraction()),
        ))
    }
    return formulas
}

internal inline fun visitSmtDeclarationBounds(
    semantics: EffectiveSourceSemantics,
    integers: Collection<Int>,
    reals: Collection<Int>,
    cancellation: ExecutionControl,
    bound: (Int, Boolean, Boolean, SemanticRational) -> Unit,
) {
    val integerBounds = requireNotNull(semantics.effective.undeclaredIntegers)
    val realBounds = requireNotNull(semantics.effective.undeclaredReals)
    for (id in integers) {
        cancellation.polynomialSourceCheckpoint()
        integerBounds.lower?.let { bound(id, false, true, SemanticRational.ofLong(it)) }
        integerBounds.upper?.let { bound(id, false, false, SemanticRational.ofLong(it)) }
    }
    for (id in reals) {
        cancellation.polynomialSourceCheckpoint()
        realBounds.lower?.let { bound(id, true, true, it) }
        realBounds.upper?.let { bound(id, true, false, it) }
    }
}
