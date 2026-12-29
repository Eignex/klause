package com.eignex.klause.compile

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.mirrored
import com.eignex.klause.lowering.CnfLowering
import com.eignex.klause.lowering.ImpliedFactors
import com.eignex.klause.lowering.LinRelation
import com.eignex.klause.lowering.ProblemBuilder
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.WideLinComb
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.klause.lowering.constRelationHolds
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.reifyRealLinear
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinIff
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.model.AllDifferent
import com.eignex.klause.model.AllDifferentOpt
import com.eignex.klause.model.And
import com.eignex.klause.model.AtLeast
import com.eignex.klause.model.AtMost
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolLiteral
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.CardinalityExpr
import com.eignex.klause.model.CircuitExpr
import com.eignex.klause.model.ConstraintRole
import com.eignex.klause.model.ContinuousRealEquality
import com.eignex.klause.model.CostMddExpr
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.CumulativeExpr
import com.eignex.klause.model.CumulativeExprOpt
import com.eignex.klause.model.DiffnExpr
import com.eignex.klause.model.DisjunctiveExpr
import com.eignex.klause.model.DisjunctiveExprOpt
import com.eignex.klause.model.FactorConstraint
import com.eignex.klause.model.FloatLinearConstraint
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.GccExprOpt
import com.eignex.klause.model.Iff
import com.eignex.klause.model.Implies
import com.eignex.klause.model.IncreasingExpr
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntDomainSpec
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.InverseChannel
import com.eignex.klause.model.LexExpr
import com.eignex.klause.model.MddExpr
import com.eignex.klause.model.MultipleSpec
import com.eignex.klause.model.NValueExpr
import com.eignex.klause.model.NValueExprOpt
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.NominalEq
import com.eignex.klause.model.NominalSpec
import com.eignex.klause.model.Not
import com.eignex.klause.model.Or
import com.eignex.klause.model.PresenceSpec
import com.eignex.klause.model.PseudoBooleanExpr
import com.eignex.klause.model.RegularExpr
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.model.SetDisjoint
import com.eignex.klause.model.SetEq
import com.eignex.klause.model.SetIn
import com.eignex.klause.model.SetNominalIn
import com.eignex.klause.model.SetSpec
import com.eignex.klause.model.SetSubsetOf
import com.eignex.klause.model.SortExpr
import com.eignex.klause.model.SubcircuitExpr
import com.eignex.klause.model.SymmetricAllDifferent
import com.eignex.klause.model.TableConstraint
import com.eignex.klause.model.VariableCumulativeExpr
import com.eignex.klause.model.XorExpr
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.util.IdentityKey
import com.eignex.skema.SchemaDef
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap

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
    val semantics: EffectiveSourceSemantics,
    val factorCodecs: FactorCodecs = FactorCodecs.builtin,
) : CnfLowering {
    internal val problemBuilder = ProblemBuilder(settings, semantics)

    // Factors posted by implied or symmetry-breaking constraints.
    internal val implied = ImpliedFactors()
    internal var compilingImpliedConstraint = false
    var hasSymmetryBreaking = false
    val pinAbsentOptVars = checkNotNull(semantics.effective.pinAbsentOptionalValues)

    override val factors get() = problemBuilder.factors
    val boolVarIdByName get() = problemBuilder.boolVarIdByName
    val intVarIdByName get() = problemBuilder.intVarIdByName

    val intDomains get() = problemBuilder.intDomains
    internal val assertedConjunctions = HashSet<IdentityKey>()
    private val literals = HashMap<IdentityKey, Int>()
    internal val liftedIntegers = HashMap<IdentityKey, IntExpr>()
    internal val integerColumns = HashMap<IdentityKey, Int>()
    internal val continuousColumns = HashMap<IdentityKey, Int>()
    internal val divModOperands = HashMap<WideLinComb, Int>()
    internal val divModRelations = com.eignex.klause.lowering.DivModRelationIndex()
    internal val materializedSets = HashMap<IdentityKey, MaterializedSet>()
    internal val setMemberships = HashMap<SetMembership, Int>()
    internal val setIndicatorIntVars = MutableIntIntMap()
    internal val constIntVars = MutableLongIntMap()
    val nominalIndicators = mutableMapOf<String, Map<String, Int>>()

    val floatDecoders = mutableMapOf<String, FloatSpec>()
    val realVarIdByName get() = problemBuilder.realVarIdByName

    // MultipleSpec sets share one compilation-wide label-id table so nominal sets compare by label identity.
    val setLayouts = mutableMapOf<String, SetLayout>()

    val setLabelOrder = mutableMapOf<String, List<String>>()
    val nominalSetLabelIds = LinkedHashMap<String, Int>()

    val numBoolVars get() = problemBuilder.numBoolVars
    val numIntVars get() = problemBuilder.numIntVars

    fun newBoolVar(): Int = problemBuilder.newBool()

    override fun newBool(): Int = problemBuilder.newBool()
    override var trueLitCache: Int
        get() = problemBuilder.trueLitCache
        set(value) {
            problemBuilder.trueLitCache = value
        }

    fun newIntVar(domain: IntDomain): Int = problemBuilder.newInt(domain)

    internal fun constIntVar(value: Long): Int {
        val existing = constIntVars.getOrDefault(value, -1)
        if (existing >= 0) return existing
        return newIntVar(IntDomain(value, value)).also { constIntVars.put(value, it) }
    }

    // Shares one 0/1 integer channel per indicator Boolean across set membership constraints.
    internal fun setIndicatorIntVar(boolId: Int): Int {
        val start = factors.size
        val existing = setIndicatorIntVars.getOrDefault(boolId, -1)
        val column = if (existing >= 0) existing else {
            newIntVar(IntDomain(0L, 1L)).also { id ->
                setIndicatorIntVars.put(boolId, id)
                channelBoolTo01(factors, boolId, id, whenTrue = true)
            }
        }
        implied.define(column, start, factors.size, compilingImpliedConstraint)
        return column
    }

    fun markOpenInt(id: Int, lower: Boolean, upper: Boolean) = problemBuilder.markOpen(id, lower, upper)

    fun newRealVar(lower: Double, upper: Double, name: String? = null): Int =
        problemBuilder.newReal(lower, upper, name)

    fun continuousProduct(a: Int, b: Int, result: Int) = problemBuilder.continuousProduct(a, b, result)

    fun buildProblem() = problemBuilder.build(
        impliedFactorMask = implied.mask(factors.size),
        hasSymmetryBreaking = hasSymmetryBreaking,
    )

    fun bindIntName(name: String, id: Int): Int = problemBuilder.bindIntName(name, id)

    fun bindBoolName(name: String, id: Int): Int = problemBuilder.bindBoolName(name, id)

    fun lowerAllBool(children: List<BoolExpr>): IntArray {
        val lits = IntArray(children.size)
        for (i in children.indices) lits[i] = lowerToLit(children[i])
        return lits
    }

    fun lowerToLit(expr: BoolExpr): Int = literals.getOrPut(IdentityKey(expr)) { defineLiteral(expr) }

    private fun defineLiteral(expr: BoolExpr): Int = when (expr) {
        is BoolRef -> {
            val id = boolVarIdByName[expr.name] ?: error("Unknown Boolean variable '${expr.name}'")
            Lit.make(id, positive = !expr.negated)
        }

        is BoolLiteral -> expr.literal

        is NominalEq -> {
            val map = nominalIndicators[expr.name] ?: error("Unknown nominal '${expr.name}'")
            val id = map[expr.label] ?: error("Label '${expr.label}' not in nominal '${expr.name}'")
            Lit.make(id, positive = true)
        }

        is Not -> Lit.negate(lowerToLit(expr.child))

        is And -> tseitinAnd(expr.children)

        is Or -> tseitinOr(expr.children)

        is Implies -> tseitinOr(listOf(negate(expr.left), expr.right))

        is Iff -> {
            val l = lowerToLit(expr.left)
            val r = lowerToLit(expr.right)
            tseitinIff(l, r)
        }

        is IntCompare -> reifyIntCompare(expr)

        is ContinuousRealEquality -> error("Continuous equality requires a top-level constraint")

        is FloatLinearConstraint -> reifyFloatLinear(expr)

        is AtMost -> reifyCardinality(expr.children, 0, expr.k)

        is AtLeast -> reifyCardinality(expr.children, expr.k, expr.children.size)

        is CardinalityExpr -> reifyCardinality(expr.children, expr.min, expr.max)

        is AllDifferent -> reifyAllDifferent(expr.terms.map { lift(it) })

        is SymmetricAllDifferent ->
            error("symmetric_all_different is a top-level constraint, not reifiable as a sub-expression")

        is InverseChannel ->
            error("inverse is a top-level constraint, not reifiable as a sub-expression")

        is MddExpr -> error("mdd: reified context not supported (use at top-level)")

        is CostMddExpr -> error("cost_mdd: reified context not supported (use at top-level)")

        is CostRegularExpr -> error(
            "cost_regular: reified context not supported (use at top-level)",
        )

        is CircuitExpr -> reifyCircuit(expr)

        is SubcircuitExpr -> reifySubcircuit(expr)

        is CumulativeExpr -> reifyCumulative(expr)

        is DisjunctiveExpr -> reifyDisjunctive(expr)

        is SortExpr -> error("sort: reified context not supported (use at top-level)")

        is IncreasingExpr -> error("increasing: reified context not supported (use at top-level)")

        is DiffnExpr -> error("diffn: reified context not supported (use at top-level)")

        is RegularExpr -> error("regular: reified context not supported (use at top-level)")

        is AllDifferentOpt -> reifyAllDifferentOpt(expr)

        is CumulativeExprOpt -> reifyCumulativeOpt(expr)

        is DisjunctiveExprOpt -> reifyDisjunctiveOpt(expr)

        is NValueExprOpt -> reifyNValueOpt(expr)

        is NValueExpr -> error("nValue: reified context not supported (use at top-level)")

        is GccExprOpt -> reifyGccOpt(expr)

        is LexExpr -> reifyLex(expr)

        is VariableCumulativeExpr -> error("cumulativeVars: reified context not supported (use at top-level)")

        is FactorConstraint -> error("factor: reified context not supported (use at top-level)")

        is SetIn -> reifySetIn(expr)

        is SetNominalIn -> reifySetNominalIn(expr)

        is SetSubsetOf -> reifySetSubsetOf(expr)

        is SetDisjoint -> reifySetDisjoint(expr)

        is SetEq -> reifySetEq(expr)

        is TableConstraint -> reifyTable(expr)

        is PseudoBooleanExpr -> {
            val lits = lowerAllBool(expr.lits)
            reifyWith {
                ReifiedPseudoBoolean(
                    it,
                    LongArray(expr.weights.size) { index -> expr.weights[index].toLong() },
                    lits,
                    expr.op,
                    expr.bound.toLong(),
                )
            }
        }

        is XorExpr -> {
            // aux ↔ xor(c1, …, cn)  ⟺  xor(aux, c1, …, cn) has even parity.
            val childLits = lowerAllBool(expr.children)
            val aux = newBoolVar()
            val auxLit = Lit.make(aux, positive = true)
            val all = IntArray(childLits.size + 1)
            all[0] = auxLit
            childLits.copyInto(all, destinationOffset = 1)
            factors += Xor(all, targetParity = 0)
            auxLit
        }
    }

    internal inline fun reifyWith(factor: (aux: Int) -> Factor): Int {
        val aux = newBoolVar()
        factors += factor(aux)
        return Lit.make(aux, positive = true)
    }

    fun reifyCardinality(children: List<BoolExpr>, min: Int, max: Int): Int =
        reifyCardinality(lowerAllBool(children), min.toLong(), max.toLong())

    internal fun reifyCardinality(lits: IntArray, min: Long, max: Long): Int {
        val lo = maxOf(0L, min)
        val hi = minOf(lits.size.toLong(), max)
        return when {
            lo > hi -> falseLit()
            lo == 0L && hi == lits.size.toLong() -> trueLit()
            else -> reifyWith { ReifiedCardinality(it, lits, lo.toInt(), hi.toInt()) }
        }
    }

    fun reifyIntCompare(expr: IntCompare): Int {
        lowerSetComparison(expr, reified = true)?.let { return it }
        val (row, op) = comparisonRow(expr)
        return when (row) {
            is LinRelation.WideRel -> reifyLinear(row.coeffs, row.vars, op, row.bound)
            is LinRelation.LongRel -> when (row.vars.size) {
                0 -> if (constRelationHolds(op, row.bound)) trueLit() else falseLit()
                1 -> reifySingleVar(row.vars[0], row.coeffs[0], op, row.bound)
                else -> reifyRow(row.coeffs, row.vars, op, row.bound)
            }
        }
    }

    // A disequality is the negation of the reified equality.
    private fun reifyRow(coeffs: LongArray, varIds: IntArray, op: LinearOp, bound: Long): Int {
        val aux = newBoolVar()
        val negated = op == LinearOp.NE
        factors += Linear.reified(Lit.make(aux, true), coeffs, varIds, if (negated) LinearOp.EQ else op, bound)
        return Lit.make(aux, positive = !negated)
    }

    internal fun reifySingleVar(varId: Int, coeff: Long, op: LinearOp, bound: Long): Int {
        // Normalize so the var has unit coefficient when possible; else fall back to a reified Linear.
        val negated = coeff == -1L && bound != Long.MIN_VALUE
        if (coeff != 1L && !negated) return reifyRow(longArrayOf(coeff), intArrayOf(varId), op, bound)
        return reifyWith {
            Linear.reified(
                Lit.make(it, true), longArrayOf(1L), intArrayOf(varId),
                if (negated) op.mirrored() else op, if (negated) -bound else bound,
            )
        }
    }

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

    internal fun trueLit(): Int {
        val v = newBoolVar()
        factors += Clause(intArrayOf(Lit.make(v, positive = true)))
        return Lit.make(v, positive = true)
    }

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
            is BoolSpec -> bindBoolName(name, newBoolVar())

            is PresenceSpec -> bindBoolName(name, newBoolVar())

            is NominalSpec -> {
                val ids = LinkedHashMap<String, Int>()
                for (label in entry.labels) ids.getOrPut(label) { newBoolVar() }
                nominalIndicators[name] = ids
                val lits = IntArray(ids.size)
                var i = 0
                for (id in ids.values) lits[i++] = Lit.make(id, positive = true)
                factors += Cardinality.exactlyOne(lits)
            }

            is IntSpec -> bindIntName(name, newIntVar(IntDomain(entry.min.toLong(), entry.max.toLong())))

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
                newRealVar(entry.min, entry.max, name)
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
                val equality = reifySingleVar(id, 1L, LinearOp.EQ, default)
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
