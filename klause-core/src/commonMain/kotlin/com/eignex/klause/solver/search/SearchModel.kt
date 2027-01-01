package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntHashSet
import kotlin.reflect.KClass

/** Mutable model assembly owned by [SearchSession], not by any individual component. */
interface SearchModel {
    /** Contribute a value of the type associated with [key]; assembly captures its ownership. */
    fun <V : Any> contribute(key: TypedSearchValueKey<V>, value: V)
}

/** A source-model location whose value can be contributed by exactly one search component. */
interface SearchValueKey

/** Source Boolean variable value. The session contributes assigned Boolean values itself. */
data class SearchBoolValue(
    /** Source Boolean variable id. */
    val variable: Int,
) : TypedSearchValueKey<Boolean> {
    override val valueType: KClass<Boolean> get() = Boolean::class
}

/** Source integer location in a [SourceBoundTerm]; model contributions use [SearchExactIntValue]. */
data class SearchIntValue(
    /** Source integer variable id. */
    val variable: Int,
) : SearchValueKey

/** Source real location in a [SourceBoundTerm]; model contributions use typed exact real keys. */
data class SearchRealValue(
    /** Source real variable id. */
    val variable: Int,
) : SearchValueKey

/** Immutable complete model assembled from all active components. */
class AssembledSearchModel @InternalKlauseApi constructor(
    values: Map<TypedSearchValueKey<*>, Any>,
    private val literals: IntArray = IntArray(0),
) {
    private val values = values.toMap()

    // Most models are read for their theory values alone, and a trail can hold millions of literals.
    private val assigned by lazy { IntHashSet(literals.size).also { set -> literals.forEach(set::add) } }

    private fun boolValue(variable: Int): Boolean? = when {
        Lit.make(variable, true) in assigned -> true
        Lit.make(variable, false) in assigned -> false
        else -> null
    }

    // Registered arithmetic atoms can add Boolean keys beyond the declared source variables.
    @InternalKlauseApi
    fun numericCoordinatesFit(intCount: Int, realCount: Int): Boolean = values.keys.all { key ->
        when (key) {
            is SearchExactIntValue -> key.variable.index in 0 until intCount
            is SearchExactRealValue -> key.variable.index in 0 until realCount
            is SearchExactAlgebraicRealValue -> key.variable.index in 0 until realCount
            is SearchExactRealExpressionValue -> key.variable.index in 0 until realCount
            else -> true
        }
    }

    /** Read the immutable value of the type associated with [key], or null when absent. */
    @Suppress("UNCHECKED_CAST")
    fun <V : Any> valueOf(key: TypedSearchValueKey<V>): V? {
        val value = values[key] ?: (key as? SearchBoolValue)?.let { boolValue(it.variable) } ?: return null
        require(key.valueType.isInstance(value)) { "model key has an incompatible value type" }
        return value as V
    }
}
