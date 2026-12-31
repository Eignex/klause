package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

// Operands that refer to predicates use earlier entries of the same topologically ordered graph.
@InternalKlauseApi
sealed interface LinearSourcePredicate {
    @InternalKlauseApi
    data class Fixed(val value: Boolean) : LinearSourcePredicate

    @InternalKlauseApi
    data class Not(val operand: Int) : LinearSourcePredicate

    @InternalKlauseApi
    class Junction(operands: List<Int>, val conjunction: Boolean) : LinearSourcePredicate {
        val operands = operands.toList()
    }

    @InternalKlauseApi
    class Affine(terms: List<LinearSourceTerm>, val constant: BigFraction) {
        val terms = terms.toList()
    }

    @InternalKlauseApi
    data class Comparison(val difference: Affine, val relation: PolynomialRelation) : LinearSourcePredicate

    @InternalKlauseApi
    class Distinct(operands: List<Affine>) : LinearSourcePredicate {
        val operands = operands.toList()
    }
}
