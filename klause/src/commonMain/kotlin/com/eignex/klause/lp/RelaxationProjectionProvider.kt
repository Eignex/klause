package com.eignex.klause.lp

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.ir.impliedLinearRows

/** Selects model-facing relaxation emission; null contributes no relaxation. */
fun interface RelaxationProjectionProvider {
    /** Select an immutable emitter descriptor during preparation. */
    fun select(factor: Factor): RelaxationProjection?
}

/** Sound relaxation emission; every emitted row must preserve the original factor's solutions. */
class RelaxationProjection internal constructor(
    /** Declared relaxation authority; engine feature and resource gates still apply. */
    val capability: RelaxationCapability,
    internal val builtIn: Boolean,
    private val emitter: (Factor, RelaxationBuilder, LinearLpProjection?) -> Unit,
) {
    /** Emit from the supplied engine-view factor; custom rows never imply retained-layout eligibility. */
    constructor(capability: RelaxationCapability, emitter: (Factor, RelaxationBuilder) -> Unit) :
        this(capability, false, { factor, builder, _ -> emitter(factor, builder) })

    internal fun emit(factor: Factor, builder: RelaxationBuilder, linear: LinearLpProjection?) {
        if (capability == RelaxationCapability.SOUND) emitter(factor, builder, linear)
    }
}

/** Default relaxations, preserving linear row caches, source attribution and existing numerical gates. */
object BuiltInRelaxationProjectionProvider : RelaxationProjectionProvider {
    private val sound = RelaxationProjection(RelaxationCapability.SOUND, true) { view, builder, linear ->
        view.buildLpRelaxation(builder, linear)
    }

    override fun select(factor: Factor): RelaxationProjection? = when (factor) {
        is Clause, is Cardinality, is PseudoBoolean, is ReifiedCardinality, is ReifiedPseudoBoolean -> sound
        is ArrayMinMax, is Element, is Abs, is Increasing, is Linear, is RootedTree,
        is Mdd, is Regular, is GlobalCardinality, is NValue -> sound
        // Structured emitters use this selection even when the per-factor emitter has no rows.
        is Circuit, is Cumulative, is Diffn, is SymmetricAllDifferent -> sound
        is AllDifferent -> if (factor.isAffine) null else sound
        is Table -> if (factor.hi == null) sound else null
        is Power -> if (factor.base is Power.Coordinate.Real && factor.exponent <= 1) sound else null
        is Product -> when (factor.kind) {
            Product.Kind.INTEGER, Product.Kind.MIXED -> sound
            Product.Kind.REAL -> if (factor.finiteChoices?.hasGuards == true ||
                factor.finiteChoices?.size == 1
            ) sound else null
        }
        is DivMod, is Inverse, is ValuePrecede, is ValuePrecedeChain, is RealFunction, is ComparisonClause,
        is Xor, is LexLess, is Sort, is AllDifferentTuples, is RealFiniteDomain, is ObjectiveBoundFactor,
        is GaussianXor, is SymmetryHandling, is Reified, is BinPacking,
        is BoxPacking, is ConflictTable, is SparseRegular -> null
        else -> if (factor.impliedLinearRows.isNotEmpty()) sound else null
    }
}
