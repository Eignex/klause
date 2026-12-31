package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

// Whether `accept` holds for every column the definition reads; its own result is not one of them.
@InternalKlauseApi
fun QuadraticSourceDefinition.allOperands(accept: (Int) -> Boolean): Boolean = when (this) {
    is QuadraticSourceDefinition.Product -> accept(left) && accept(right)
    is QuadraticSourceDefinition.Affine -> terms.all { accept(it.column) }
    is QuadraticSourceDefinition.PrincipalRoot -> accept(radicand)
    is QuadraticSourceDefinition.Reciprocal -> accept(argument)
    is QuadraticSourceDefinition.Exponential -> accept(argument)
    is QuadraticSourceDefinition.Logarithm -> accept(argument)
    is QuadraticSourceDefinition.Circular -> accept(argument)
    is QuadraticSourceDefinition.Elementary -> accept(argument)
    is QuadraticSourceDefinition.Atan2 -> accept(ordinate) && accept(abscissa) &&
        negativeZeroOrdinate?.let(accept) != false && negativeZeroAbscissa?.let(accept) != false
    is QuadraticSourceDefinition.Selection ->
        accept(whenTrue) && accept(whenFalse) && condition.allColumns(accept)
    is QuadraticSourceDefinition.Extremum -> operands.all(accept)
}

// Whether `accept` holds for every column the extension relates.
@InternalKlauseApi
fun LinearSourceExtension.allColumns(accept: (Int) -> Boolean): Boolean = when (this) {
    is LinearSourceExtension.OrderedSet -> columns.all(accept)
    is LinearSourceExtension.SemiRange -> accept(column)
    is LinearSourceExtension.Complementarity -> accept(column) && accept(body)
    is LinearSourceExtension.Logical -> nodes.all { node ->
        when (node) {
            is LinearSourcePredicate.Comparison -> node.difference.terms.all { accept(it.column) }
            is LinearSourcePredicate.Distinct ->
                node.operands.all { operand -> operand.terms.all { accept(it.column) } }
            is LinearSourcePredicate.Fixed, is LinearSourcePredicate.Not, is LinearSourcePredicate.Junction -> true
        }
    }
    is LinearSourceExtension.Extremum -> accept(result) && operands.all { accept(it.column) }
    is LinearSourceExtension.BooleanFold -> accept(result) && operands.all(accept)
    is LinearSourceExtension.AbsoluteSum -> accept(result) && operands.all(accept)
    is LinearSourceExtension.NonzeroCount -> accept(result) && operands.all(accept)
    is LinearSourceExtension.Piecewise -> accept(input) && accept(result)
}

// Whether `accept` holds for every column the function relates.
@InternalKlauseApi
fun SourceNumericalFunction.allColumns(accept: (Int) -> Boolean): Boolean =
    accept(result) && accept(expected) && when (this) {
        is SourceEuclideanNorm -> inputs.all(accept)
        is SourcePolynomialFunction -> input?.let(accept) != false
        is SourceAnalyticFunction -> accept(input)
    }
