package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

/** Exact polynomial source with integer coordinates distinguished from continuous coordinates. */
class NonlinearIntegerProblem @InternalKlauseApi constructor(
    @InternalKlauseApi
    val formula: PolynomialRealFormula,
    @InternalKlauseApi
    val numericCount: Int,
    @InternalKlauseApi
    val boolCount: Int,
    intVarNames: Map<String, Int>,
    realVarNames: Map<String, Int>,
    boolVarNames: Map<String, Int>,
    /** Effective source declaration semantics captured before lowering. */
    override val semantics: EffectiveSourceSemantics = defaultIrSemantics,
) : SourceSemanticsOwner {
    private val declarations = NumericDeclarations(intVarNames, realVarNames, boolVarNames, boolCount)

    @InternalKlauseApi
    val integerCoordinates: List<Int> get() = declarations.integerCoordinates

    @InternalKlauseApi
    val realCoordinates: List<Int> get() = declarations.realCoordinates

    init {
        require(integerCoordinates.isNotEmpty()) { "nonlinear integer source requires an integer declaration" }
        formula.requireVariableCounts(boolCount, numericCount)
    }

    /** Original integer names mapped to declaration-ordered integer output identities. */
    val intVarNames: Map<String, Int> get() = declarations.integers.outputNames()

    /** Original real names mapped to declaration-ordered real output identities. */
    val realVarNames: Map<String, Int> get() = declarations.reals.outputNames()

    /** Independent original Boolean declaration identities. */
    val boolVarNames: Map<String, Int> get() = declarations.booleans.toMap()
}

internal class NumericDeclarations(
    intVarNames: Map<String, Int>,
    realVarNames: Map<String, Int>,
    boolVarNames: Map<String, Int>,
    boolCount: Int = boolVarNames.size,
) {
    val integers = intVarNames.toMap()
    val reals = realVarNames.toMap()
    val booleans = boolVarNames.toMap()
    val integerCoordinates = integers.values.toList()
    val realCoordinates = reals.values.toList()

    init {
        require((integerCoordinates + realCoordinates).toSet() == (0 until integers.size + reals.size).toSet())
        require(booleans.values.toSet() == (0 until boolCount).toSet())
    }
}

internal fun Map<String, Int>.outputNames(): Map<String, Int> = keys.withIndex().associate { it.value to it.index }
