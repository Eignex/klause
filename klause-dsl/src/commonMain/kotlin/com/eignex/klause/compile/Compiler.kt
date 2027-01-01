package com.eignex.klause.compile

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lowering.DivModRelationIndex
import com.eignex.klause.lowering.ImpliedFactors
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.ProblemBuilder
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.reifyRealLinear
import com.eignex.klause.lowering.sharedBooleanInt
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolLiteral
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.ConstraintRole
import com.eignex.klause.model.FactorConstraint
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.Implies
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntDomainSpec
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.MultipleSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.NominalEq
import com.eignex.klause.model.NominalSpec
import com.eignex.klause.model.Not
import com.eignex.klause.model.PresenceSpec
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.model.SetSpec
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.util.IdentityKey
import com.eignex.skema.SchemaDef
import com.eignex.util.collections.MutableIntIntMap

internal class Compiler(
    config: KlauseConfig,
    overrides: SemanticOverrides,
    private val factorCodecs: FactorCodecs = FactorCodecs.builtin,
) {
    private val semantics = schemaSemantics(overrides)
    private val settings = config.problemSettings()

    fun compile(def: SchemaDef<SchemaEntry>): CompiledSchema = Lowering(settings, semantics, factorCodecs).run(def)
}

/**
 * Compile this schema definition into a solver-ready [CompiledSchema]. [factorCodecs] decodes
 * [FactorConstraint] nodes and must know every factor key they use.
 */
fun SchemaDef<SchemaEntry>.compile(
    config: KlauseConfig = KlauseConfig.current,
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
    factorCodecs: FactorCodecs = FactorCodecs.builtin,
): CompiledSchema = Compiler(config, semanticOverrides, factorCodecs).compile(this)

internal class Lowering(
    settings: ProblemSettings,
    semantics: EffectiveSourceSemantics,
    val factorCodecs: FactorCodecs = FactorCodecs.builtin,
) : ProblemBuilder(settings, semantics) {
    // Factors posted by implied or symmetry-breaking constraints.
    internal val implied = ImpliedFactors()
    internal var compilingImpliedConstraint = false
    var hasSymmetryBreaking = false
    val pinAbsentOptVars = checkNotNull(semantics.effective.pinAbsentOptionalValues)

    internal val assertedConjunctions = HashSet<IdentityKey>()
    internal val literals = HashMap<IdentityKey, Int>()
    internal val liftedIntegers = HashMap<IdentityKey, IntExpr>()
    internal val integerColumns = HashMap<IdentityKey, Int>()
    internal val continuousColumns = HashMap<IdentityKey, Int>()
    internal val divModOperands = HashMap<IntComb.Wide, Int>()
    internal val divModRelations = DivModRelationIndex(this)
    internal val materializedSets = HashMap<IdentityKey, MaterializedSet>()
    internal val setMemberships = HashMap<SetMembership, Int>()
    private val setIndicatorIntVars = MutableIntIntMap()
    val nominalIndicators = mutableMapOf<String, Map<String, Int>>()

    val floatDecoders = mutableMapOf<String, FloatSpec>()

    // MultipleSpec sets share one compilation-wide label-id table so nominal sets compare by label identity.
    val setLayouts = mutableMapOf<String, SetLayout>()

    val setLabelOrder = mutableMapOf<String, List<String>>()
    val nominalSetLabelIds = LinkedHashMap<String, Int>()

    internal fun setIndicatorIntVar(boolId: Int): Int =
        sharedBooleanInt(Lit.make(boolId, true), setIndicatorIntVars, implied, compilingImpliedConstraint)

    fun buildProblem() = build(implied.mask(factors.size), hasSymmetryBreaking)

    fun lowerAllBool(children: List<BoolExpr>): IntArray = IntArray(children.size) { lowerToLit(children[it]) }

    internal inline fun reifyWith(factor: (aux: Int) -> Factor): Int {
        val aux = newBool()
        factors += factor(aux)
        return Lit.make(aux, positive = true)
    }

    fun reifyIntCompare(expr: IntCompare): Int = lowerIntCompare(expr, reified = true)

    internal fun reifySingleVar(varId: Int, op: LinearOp, bound: Long): Int =
        reifyLinear(longArrayOf(1L), intArrayOf(varId), op, bound)

    fun tseitinAnd(children: List<BoolExpr>): Int = tseitinAnd(lowerAllBool(children).asList())

    fun tseitinOr(children: List<BoolExpr>): Int = tseitinOr(lowerAllBool(children).asList())

    fun negate(expr: BoolExpr): BoolExpr = when (expr) {
        is BoolRef -> expr.copy(negated = !expr.negated)
        is BoolLiteral -> BoolLiteral(Lit.negate(expr.literal))
        is Not -> expr.child
        else -> Not(expr)
    }

    fun intVarOf(name: String): Int = intVarIdByName[name] ?: error("Unknown int/float variable '$name'")

    internal fun nominalLabelId(label: String): Int =
        nominalSetLabelIds.getOrPut(label) { nominalSetLabelIds.size }

    internal fun trueLit(): Int = Lit.make(newFixedBool(true), true)

    internal fun falseLit(): Int = Lit.negate(trueLit())
}

/** Compile this schema's [VariableSchema.definition] into a solver-ready [CompiledSchema]. */
fun VariableSchema.compile(
    config: KlauseConfig = KlauseConfig.current,
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
    factorCodecs: FactorCodecs = FactorCodecs.builtin,
): CompiledSchema = Compiler(config, semanticOverrides, factorCodecs).compile(this.definition())

// Kept off the Lowering class so it stays free of any SchemaDef dependency.

private fun Lowering.run(def: SchemaDef<SchemaEntry>): CompiledSchema {
    for ((name, entry) in def.entries) {
        when (entry) {
            is BoolSpec, is PresenceSpec -> newBool(name)

            is NominalSpec -> {
                val ids = LinkedHashMap<String, Int>()
                for (label in entry.labels) ids.getOrPut(label) { newBool() }
                nominalIndicators[name] = ids
                val lits = IntArray(ids.size)
                var i = 0
                for (id in ids.values) lits[i++] = Lit.make(id, positive = true)
                factors += Cardinality.exactlyOne(lits)
            }

            is IntSpec -> newInt(entry.min.toLong(), entry.max.toLong(), name)

            is IntDomainSpec -> bindIntName(name, declareIntDomain(entry))

            is SetSpec -> setLayouts[name] = newSetLayout(entry.universe.distinct().sorted().toIntArray())

            is MultipleSpec -> {
                val indexedLabels = entry.labels.distinct()
                    .map { label -> nominalLabelId(label) to label }
                    .sortedBy { it.first }
                setLayouts[name] = newSetLayout(IntArray(indexedLabels.size) { indexedLabels[it].first })
                setLabelOrder[name] = indexedLabels.map { it.second }
            }

            is FloatSpec -> {
                floatDecoders[name] = entry
                newReal(entry.min, entry.max, name)
            }

            is NamedConstraint -> {}
        }
    }

    // Required roots claim their transitive definitions before implied roots can mark them as optional.
    for (entry in def.entries.values) {
        if (entry is NamedConstraint && entry.role == ConstraintRole.REQUIRED) assertExpr(entry.expr)
    }
    compilingImpliedConstraint = true
    for (entry in def.entries.values) {
        if (entry !is NamedConstraint || entry.role == ConstraintRole.REQUIRED) continue
        val first = factors.size
        assertExpr(entry.expr)
        implied.mark(first, factors.size)
        if (entry.role == ConstraintRole.SYMMETRY_BREAKING) hasSymmetryBreaking = true
    }
    compilingImpliedConstraint = false

    // Canonical absent values remove dead-value symmetry.
    if (pinAbsentOptVars) emitOptVarPins(def)

    // Probing bake tiers run later in presolve (RootBaker); compile depending on presolve would cycle.
    val source = buildProblem()
    val namedReals = realVarIdByName.toMap()
    val binding = CompiledSourceBinding(source, intVarIdByName, namedReals,
        representations = schemaFloatRepresentations(def))
    return CompiledSchema(
        problem = source,
        boolVarIdByName = boolVarIdByName.toMap(),
        intVarIdByName = intVarIdByName.toMap(),
        nominalIndicators = nominalIndicators.mapValues { it.value.toMap() },
        floatDecoders = floatDecoders.toMap(),
        setLayouts = setLayouts.toMap(),
        setNominalLabels = setLabelOrder.toMap(),
        realVarIdByName = realVarIdByName.toMap(),
        sourceBinding = binding,
    )
}

// Emits `¬present → value = default`. Each default (zero clamped to the domain, false, the first label) lies
// in its value domain, so the pin cannot force presence.
private fun Lowering.emitOptVarPins(def: SchemaDef<SchemaEntry>) {
    for ((name, entry) in def.entries) {
        if (entry !is PresenceSpec) continue
        val base = entry.valueName
        val absent = Not(BoolRef(name))
        when {
            floatDecoders.containsKey(base) -> {
                val spec = floatDecoders.getValue(base)
                val default = 0.0.coerceIn(spec.min, spec.max)
                val id = realVarIdByName.getValue(base)
                val equality = reifyRealLinear(doubleArrayOf(1.0), intArrayOf(id), LinearOp.EQ, default)
                factors += Clause(intArrayOf(Lit.make(boolVarIdByName.getValue(name), true), equality))
            }

            intVarIdByName.containsKey(base) -> {
                val id = intVarIdByName.getValue(base)
                val d = intDomains[id]
                val default = d.ceilingOrNull(0L) ?: d.max
                val equality = reifySingleVar(id, LinearOp.EQ, default)
                factors += Clause(intArrayOf(Lit.make(boolVarIdByName.getValue(name), true), equality))
            }

            nominalIndicators.containsKey(base) -> {
                val firstLabel = nominalIndicators.getValue(base).keys.first()
                assertExpr(Implies(absent, NominalEq(base, firstLabel)))
            }

            boolVarIdByName.containsKey(base) -> {
                assertExpr(Implies(absent, Not(BoolRef(base))))
            }
        }
    }
}
