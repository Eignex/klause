package com.eignex.klause.solver.open

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealValue
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

@InternalKlauseApi
sealed interface SourceRealCoordinate {
    val rational: BigFraction?
    val algebraic: AlgebraicReal? get() = null

    @InternalKlauseApi
    class Rational(override val rational: BigFraction) : SourceRealCoordinate

    @InternalKlauseApi
    class Algebraic(override val algebraic: AlgebraicReal) : SourceRealCoordinate {
        override val rational: BigFraction? get() = algebraic.rational
    }

    @InternalKlauseApi
    class Expression(val value: ExactRealValue) : SourceRealCoordinate {
        override val rational: BigFraction? get() = value.rational
        override val algebraic: AlgebraicReal? get() = value.algebraic
    }
}

@InternalKlauseApi
class SourceCoordinateWitness(
    bools: BooleanArray,
    ints: Array<BigInt>,
    reals: List<SourceRealCoordinate>,
) : OpenTheoryAssignment {
    private val bools = bools.copyOf()
    private val ints = ints.copyOf()
    private val reals = reals.toList()

    override fun boolValue(id: Int): Boolean = bools[id]
    override fun intValue(id: Int): String = ints[id].toString()
    override fun realValue(id: Int): String = when (val value = reals[id]) {
        is SourceRealCoordinate.Rational -> value.rational.toString()
        is SourceRealCoordinate.Algebraic -> value.algebraic.toExactString()
        is SourceRealCoordinate.Expression -> value.value.expression.exactRealText()
    }

    fun integer(id: Int): BigInt = ints[id]
    fun real(id: Int): SourceRealCoordinate = reals[id]
}
