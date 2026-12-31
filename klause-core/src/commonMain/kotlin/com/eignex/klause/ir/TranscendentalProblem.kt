package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi

/** Exact real function source with shared Boolean, integer and continuous declaration identities. */
class TranscendentalProblem @InternalKlauseApi constructor(
    @InternalKlauseApi
    val formula: TranscendentalFormula,
    intVarNames: Map<String, Int>,
    realVarNames: Map<String, Int>,
    boolVarNames: Map<String, Int>,
    @InternalKlauseApi
    val objective: TranscendentalExpression? = null,
    /** Original objective direction, when an objective was captured. */
    val objectiveSense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    /** Effective source declaration semantics captured before lowering. */
    override val semantics: EffectiveSourceSemantics = defaultIrSemantics,
    /** Native factor relations sharing these declaration identities, when supplied. */
    val factorModel: Problem? = null,
    @InternalKlauseApi
    val auxiliaryCount: Int = 0,
    // On the source's feasible set this expression has the same strict order as the objective.
    @InternalKlauseApi
    val objectiveOrder: TranscendentalExpression? = null,
) : SourceSemanticsOwner {
    private val declarations = NumericDeclarations(intVarNames, realVarNames, boolVarNames)

    @InternalKlauseApi
    val integerCoordinates: List<Int> get() = declarations.integerCoordinates

    @InternalKlauseApi
    val realCoordinates: List<Int> get() = declarations.realCoordinates

    @InternalKlauseApi
    val numericCount: Int = integerCoordinates.size + realCoordinates.size + auxiliaryCount

    @InternalKlauseApi
    val boolCount: Int = declarations.booleans.size

    init {
        require(auxiliaryCount >= 0)
        require(objectiveOrder == null || objective != null)
    }

    /** Original integer names mapped to declaration-ordered integer output identities. */
    val intVarNames: Map<String, Int> get() = declarations.integers.outputNames()

    /** Original real names mapped to declaration-ordered real output identities. */
    val realVarNames: Map<String, Int> get() = declarations.reals.outputNames()

    /** Independent original Boolean declaration identities. */
    val boolVarNames: Map<String, Int> get() = declarations.booleans.toMap()

    /** Whether the source includes an objective. */
    val hasObjective: Boolean get() = objective != null

    /**
     * Attach native relations using the same declaration-ordered Boolean, integer and real IDs.
     * Preparation reports unsupported domains or factor roles through ordinary strategy admission.
     */
    fun withFactors(problem: Problem): TranscendentalProblem {
        require(factorModel == null && auxiliaryCount == 0) { "function source already has private composition" }
        require(problem.numBoolVars == boolCount && problem.numIntVars == integerCoordinates.size &&
            problem.numRealVars == realCoordinates.size) { "factor and function declaration counts differ" }
        return TranscendentalProblem(formula, declarations.integers, declarations.reals, declarations.booleans,
            objective, objectiveSense, semantics, problem, objectiveOrder = objectiveOrder)
    }

    @InternalKlauseApi
    fun withFormula(formula: TranscendentalFormula, auxiliaries: Int): TranscendentalProblem =
        TranscendentalProblem(formula, declarations.integers, declarations.reals, declarations.booleans,
            objective, objectiveSense, semantics,
            auxiliaryCount = auxiliaries, objectiveOrder = objectiveOrder)
}
