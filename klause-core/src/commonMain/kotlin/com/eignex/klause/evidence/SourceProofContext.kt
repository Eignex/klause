package com.eignex.klause.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** An original-source inequality, optionally guarded by Boolean and exact integer source pins. */
class SourcePremise(
    /** Original-source affine inequality. */
    val inequality: SourceInequality,
    guards: Map<Int, Boolean>,
    integerPins: Map<SourceCoordinate, BigFraction>,
) {
    /** Capture an unconditional or Boolean-guarded source inequality. */
    constructor(inequality: SourceInequality, guards: Map<Int, Boolean> = emptyMap()) :
        this(inequality, guards, emptyMap())

    private val captured = guards.toMap()
    private val capturedIntegers = integerPins.toMap()

    /** Boolean source pins required to use this premise. */
    val guards: Map<Int, Boolean> get() = captured.toMap()

    /** Exact integer source equalities required to use this premise. */
    val integerPins: Map<SourceCoordinate, BigFraction> get() = capturedIntegers.toMap()

    init {
        require(capturedIntegers.all { (id, value) ->
            id.kind == SourceCoordinate.Kind.Integer && value.isInteger
        })
    }
}

/** Source-specific complete assignment checks; unsupported semantics must decline. */
interface SourceSemanticsChecker {
    /** Check all declarations, constraints and invocation restrictions using exact coordinates. */
    fun witness(sample: Sample, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck
}

/** Immutable consumer-owned original-source premises and objective. */
class SourceProofContext private constructor(
    /** Original-source invocation and objective. */
    val scope: SourceScope,
    private val data: LinearData,
    @InternalKlauseApi
    val semanticsChecker: SourceSemanticsChecker?,
    /** Captured source interpretation, absent when the context has no bound source owner. */
    val semantics: EffectiveSourceSemantics?,
) {
    /** Capture the original source and its exact structural inputs. */
    constructor(
        scope: SourceScope,
        coordinates: Set<SourceCoordinate>,
        premises: Map<String, SourcePremise>,
        objective: Map<SourceCoordinate, BigFraction>? = null,
        objectiveConstant: BigFraction = BigFraction.ZERO,
        semanticsChecker: SourceSemanticsChecker? = null,
        semantics: EffectiveSourceSemantics? = null,
    ) : this(scope, LinearData(coordinates, premises, objective, objectiveConstant), semanticsChecker, semantics)

    @InternalKlauseApi
    val affineObjectiveAvailable: Boolean get() = data.objective != null

    @InternalKlauseApi
    val coordinateCount: Int get() = data.coordinates.size

    /** Declared source coordinates. */
    val coordinates: Set<SourceCoordinate> get() = data.coordinates.toSet()

    /** Original rows and declarations indexed by stable premise identifiers. */
    val premises: Map<String, SourcePremise> get() = data.premises.toMap()

    /** Exact affine source objective coefficients; an omitted constructor objective has no affine authority. */
    val objective: Map<SourceCoordinate, BigFraction> get() = data.objective.orEmpty().toMap()

    /** Exact original-source objective constant. */
    val objectiveConstant: BigFraction get() = data.objectiveConstant

    // Internal scalar lookups and traversal avoid copying the captured source maps or exposing their
    // entries. Public callers receive independent snapshots.
    @InternalKlauseApi
    fun allPremises(predicate: (String, SourcePremise) -> Boolean): Boolean {
        for ((name, premise) in data.premises) if (!predicate(name, premise)) return false
        return true
    }

    @InternalKlauseApi
    fun view(
        scope: SourceScope = this.scope,
        checker: SourceSemanticsChecker? = semanticsChecker,
    ): SourceProofContext = SourceProofContext(scope, data, checker, semantics)

    private class LinearData(
        coordinates: Set<SourceCoordinate>,
        premises: Map<String, SourcePremise>,
        objective: Map<SourceCoordinate, BigFraction>?,
        val objectiveConstant: BigFraction,
    ) {
        val coordinates = coordinates.toSet()
        val premises = premises.toMap()
        val objective = objective?.filterValues { !it.isZero }?.toMap()

        init {
            require(this.premises.keys.none { it.isBlank() })
            require(this.objective.orEmpty().keys.all { it in this.coordinates })
            require(this.premises.values.all { premise ->
                premise.inequality.hasOnlyCoordinates(this.coordinates) &&
                    premise.guards.keys.all {
                        SourceCoordinate(SourceCoordinate.Kind.Boolean, it) in this.coordinates
                    } &&
                    premise.integerPins.keys.all { it in this.coordinates }
            })
        }
    }
}
