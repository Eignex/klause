package com.eignex.klause.ir

import com.eignex.util.numbers.BigFraction

// Operands that refer to predicates use earlier entries of the same topologically ordered graph.
internal sealed interface LinearSourcePredicate {
    data class Fixed(val value: Boolean) : LinearSourcePredicate

    data class Not(val operand: Int) : LinearSourcePredicate

    class Junction(operands: List<Int>, val conjunction: Boolean) : LinearSourcePredicate {
        val operands = operands.toList()
    }

    class Affine(terms: List<LinearSourceTerm>, val constant: BigFraction) {
        val terms = terms.toList()
    }

    data class Comparison(val difference: Affine, val relation: PolynomialRelation) : LinearSourcePredicate

    class Distinct(operands: List<Affine>) : LinearSourcePredicate {
        val operands = operands.toList()
    }
}
