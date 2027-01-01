package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExactRealFunction

@InternalKlauseApi
sealed interface TranscendentalExpression {
    @InternalKlauseApi
    data class ExactValue(val value: com.eignex.klause.util.ExactRealValue) : TranscendentalExpression

    @InternalKlauseApi
    data class Constant(val value: PolynomialExpression.Constant) : TranscendentalExpression

    @InternalKlauseApi
    data class Variable(val id: SourceRealId) : TranscendentalExpression

    @InternalKlauseApi
    data object Pi : TranscendentalExpression

    @InternalKlauseApi
    data class Function(
        val function: ExactRealFunction,
        val argument: TranscendentalExpression,
    ) : TranscendentalExpression

    @InternalKlauseApi
    class Sum(operands: List<TranscendentalExpression>) : TranscendentalExpression {
        private val captured = operands.toList()
        val operands: List<TranscendentalExpression> get() = captured.toList()
    }

    @InternalKlauseApi
    class Product(operands: List<TranscendentalExpression>) : TranscendentalExpression {
        private val captured = operands.toList()
        val operands: List<TranscendentalExpression> get() = captured.toList()
    }

    @InternalKlauseApi
    data class Power(val base: TranscendentalExpression, val exponent: Int) : TranscendentalExpression {
        init {
            require(exponent >= 0)
        }
    }

    @InternalKlauseApi
    data class Conditional(
        val condition: TranscendentalFormula,
        val whenTrue: TranscendentalExpression,
        val whenFalse: TranscendentalExpression,
    ) : TranscendentalExpression
}

@InternalKlauseApi
sealed interface TranscendentalFormula {
    @InternalKlauseApi
    data class Constant(val value: Boolean) : TranscendentalFormula

    @InternalKlauseApi
    data class BooleanVariable(val id: SourceBoolId) : TranscendentalFormula

    @InternalKlauseApi
    data class Atom(
        val left: TranscendentalExpression,
        val relation: PolynomialRelation,
        val right: TranscendentalExpression,
    ) : TranscendentalFormula

    @InternalKlauseApi
    data class Not(val operand: TranscendentalFormula) : TranscendentalFormula

    @InternalKlauseApi
    data class Conditional(
        val condition: TranscendentalFormula,
        val whenTrue: TranscendentalFormula,
        val whenFalse: TranscendentalFormula,
    ) : TranscendentalFormula

    @InternalKlauseApi
    class And(operands: List<TranscendentalFormula>) : TranscendentalFormula {
        private val captured = operands.toList()
        val operands: List<TranscendentalFormula> get() = captured.toList()
    }

    @InternalKlauseApi
    class Or(operands: List<TranscendentalFormula>) : TranscendentalFormula {
        private val captured = operands.toList()
        val operands: List<TranscendentalFormula> get() = captured.toList()
    }
}

@InternalKlauseApi
class TranscendentalDistinct(operands: List<TranscendentalExpression>) : TranscendentalFormula {
    private val values = operands.toTypedArray()
    val operands: List<TranscendentalExpression> get() = values.toList()
    private val hash = 31 * values.contentHashCode() + 7
    override fun hashCode(): Int = hash
    override fun equals(other: Any?): Boolean =
        this === other || (other is TranscendentalDistinct && hash == other.hash && values.contentEquals(other.values))
}
