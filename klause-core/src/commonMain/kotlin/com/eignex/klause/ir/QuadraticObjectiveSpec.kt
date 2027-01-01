package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

/** A source coordinate appearing in an exact quadratic objective. */
sealed interface QuadraticVariable {
    /** Boolean coordinates have the numeric values zero and one. */
    data class Bool(
        /** Location in the source Boolean namespace. */
        val id: SourceBoolId,
    ) : QuadraticVariable

    /** Integer coordinates retain their exact source value. */
    data class Int(
        /** Location in the source integer namespace. */
        val id: SourceIntId,
    ) : QuadraticVariable

    /** Real coordinates may have rational or algebraic values. */
    data class Real(
        /** Location in the source real namespace. */
        val id: SourceRealId,
    ) : QuadraticVariable
}

/** The literal term `coefficient * first`, or `coefficient * first * second`. */
data class QuadraticObjectiveTerm(
    /** Exact source coefficient, without Hessian scaling. */
    val coefficient: SemanticRational,
    /** First source coordinate. */
    val first: QuadraticVariable,
    /** Second source coordinate; repeating [first] expresses a square. */
    val second: QuadraticVariable? = null,
) {
    @InternalKlauseApi
    fun fits(booleans: Int, integers: Int, reals: Int): Boolean {
        fun valid(variable: QuadraticVariable) = when (variable) {
            is QuadraticVariable.Bool -> variable.id.index < booleans
            is QuadraticVariable.Int -> variable.id.index < integers
            is QuadraticVariable.Real -> variable.id.index < reals
        }
        return valid(first) && (second == null || valid(second))
    }
}

/** An immutable source quadratic objective; direction belongs to the optimization request. */
class QuadraticObjectiveSpec(
    terms: List<QuadraticObjectiveTerm>,
    /** Exact constant term. */
    val constant: SemanticRational = SemanticRational.ZERO,
) {
    private val captured = terms.toList()

    /** Independent term list in source order, including repeated terms. */
    val terms: List<QuadraticObjectiveTerm> get() = captured.toList()

    @InternalKlauseApi
    fun fits(booleans: Int, integers: Int, reals: Int): Boolean = captured.all { it.fits(booleans, integers, reals) }

    /** Renumber source coordinates, rejecting removal of an objective coordinate. */
    fun remap(remap: VarRemap): QuadraticObjectiveSpec = QuadraticObjectiveSpec(
        captured.map { it.copy(first = it.first.remap(remap), second = it.second?.remap(remap)) }, constant,
    )

    override fun equals(other: Any?): Boolean =
        other is QuadraticObjectiveSpec && constant == other.constant && captured == other.captured

    override fun hashCode(): kotlin.Int = 31 * constant.hashCode() + captured.hashCode()
}

private fun QuadraticVariable.remap(remap: VarRemap): QuadraticVariable = when (this) {
    is QuadraticVariable.Bool -> QuadraticVariable.Bool(requireNotNull(remap.bool(id)))
    is QuadraticVariable.Int -> QuadraticVariable.Int(requireNotNull(remap.int(id)))
    is QuadraticVariable.Real -> QuadraticVariable.Real(requireNotNull(remap.real(id)))
}
