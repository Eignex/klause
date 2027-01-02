package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.lowering.LinearEncodingInterrupted
import com.eignex.klause.lowering.LinearFormulaLowering
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

@InternalKlauseApi
class EncodedTheoryFactor private constructor(
    val source: Factor,
    override val linearForm: LinearForm,
    val attribution: EncodingAttribution,
    override val variables: VarList,
) : Factor by source {
    constructor(source: Factor, linearForm: LinearForm, attribution: EncodingAttribution) : this(
        source, linearForm, attribution, MixedVars(
            boundInts = (source.intVars.toList() + attribution.integers.map { it.index }).distinct().toIntArray(),
            boolVars = source.boolVars,
            reals = (source.variables.reals.toList() + attribution.auxiliaries.map { it.index })
                .distinct().toIntArray(),
        ),
    )

    fun atFactorIndex(index: Int): EncodedTheoryFactor = if (index == attribution.sourceFactorIndex) this
    else EncodedTheoryFactor(source, linearForm, attribution.atFactorIndex(index), variables)
}

@InternalKlauseApi
fun PreparedFactorProjections.linearTheoryModel(
    target: EncodingTarget,
    indices: List<Int> = problem.factors.indices.toList(),
    fixedIntegers: Map<SourceIntId, BigInt> = emptyMap(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    fixedBooleans: Map<SourceBoolId, Boolean> = emptyMap(),
    onDecline: (EncoderDecline) -> Unit = {},
    completeFiniteConditions: Boolean = false,
    onFailure: (EncoderFailure) -> Unit = {},
): Problem? {
    require(target != EncodingTarget.POLYNOMIAL)
    val request = requestEncoders(target, indices, fixedIntegers, fixedBooleans, cancellation,
        completeFiniteConditions, onFailure, onDecline) ?: return null
    return linearTheoryModel(request, onDecline)
}

@InternalKlauseApi
fun PreparedFactorProjections.linearTheoryModel(
    request: SelectedEncoderRequest,
    onDecline: (EncoderDecline) -> Unit = {},
): Problem? {
    require(request.selection === this) { "encoder request belongs to a different canonical source" }
    require(request.target != EncodingTarget.POLYNOMIAL)
    val stop = request.cancellation.withBoundedPolling()
    if (stop()) {
        request.reportFailure(EncoderDecline.RESOURCE)
        onDecline(EncoderDecline.RESOURCE)
        return null
    }
    val factors = ArrayList<Factor>(request.indices.size)
    val origins = ArrayList<Int>()
    val allocator = EncodingRealAllocator(problem.numRealVars)
    val conditions = EncodingConditions.of(request.fixedIntegers, request.fixedBooleans)
    for (position in request.indices.indices) {
        val index = request.indices[position]
        val relations = installSelectedLinearFactor(index, request.target, request.encoders[position],
            request.fixedIntegers, request.fixedBooleans, stop, allocator,
            { reason ->
                request.reportFailure(reason, index)
                onDecline(reason)
            }, request.completeFiniteConditions, conditions) ?: return null
        factors += relations
        repeat(relations.size) { origins += index }
    }
    if (stop()) {
        request.reportFailure(EncoderDecline.RESOURCE)
        onDecline(EncoderDecline.RESOURCE)
        return null
    }
    return EncodedTheoryModel(problem, factors.toTypedArray(), problem.impliedMaskAt(origins), allocator.count)
}

@InternalKlauseApi
fun PreparedFactorProjections.installLinearFactor(
    index: Int,
    target: EncodingTarget,
    integerPins: Map<SourceIntId, BigInt> = emptyMap(),
    booleanPins: Map<SourceBoolId, Boolean> = emptyMap(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    onDecline: (EncoderDecline) -> Unit = {},
): List<EncodedTheoryFactor>? = installLinearFactor(
    index, target, integerPins, booleanPins, cancellation, allocator = null, onDecline = onDecline,
)

internal fun PreparedFactorProjections.installLinearFactor(
    index: Int,
    target: EncodingTarget,
    integerPins: Map<SourceIntId, BigInt> = emptyMap(),
    booleanPins: Map<SourceBoolId, Boolean> = emptyMap(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    allocator: EncodingRealAllocator?,
    onDecline: (EncoderDecline) -> Unit = {},
): List<EncodedTheoryFactor>? {
    val request = requestEncoders(target, listOf(index), integerPins, booleanPins, cancellation,
        onDecline = onDecline) ?: return null
    return installSelectedLinearFactor(index, target, request.encoders.single(), request.fixedIntegers,
        request.fixedBooleans, request.cancellation, allocator ?: EncodingRealAllocator(problem.numRealVars),
        onDecline, completeFiniteConditions = false)
}

private fun PreparedFactorProjections.installSelectedLinearFactor(
    index: Int,
    target: EncodingTarget,
    selected: Encoder,
    integerPins: Map<SourceIntId, BigInt>,
    booleanPins: Map<SourceBoolId, Boolean>,
    cancellation: ExecutionControl,
    allocator: EncodingRealAllocator,
    onDecline: (EncoderDecline) -> Unit,
    completeFiniteConditions: Boolean,
    conditions: EncodingConditions = EncodingConditions.of(integerPins, booleanPins),
): List<EncodedTheoryFactor>? {
    if (cancellation.pollStop()) {
        onDecline(EncoderDecline.RESOURCE)
        return null
    }
    if (completeFiniteConditions && target == EncodingTarget.LINEAR &&
        selected.support == EncoderSupport.CONDITIONED &&
        selected.requiredIntegers.any { it !in integerPins }
    ) return installConditionedLinearFactor(index, integerPins, booleanPins, cancellation, allocator,
        onDecline, conditions)
    val source = problem.factors[index]
    val sourceIndex = (source as? EncodedTheoryFactor)?.attribution?.sourceFactorIndex ?: index
    val booleans = source.boolVars.toMutableSet()
    val integers = source.intVars.toMutableSet()
    val reals = source.variables.reals.toMutableSet()
    source.linearForm?.rows?.forEach { row ->
        if (row.activator != LinearRow.ALWAYS) booleans += row.activator
        for (term in 0 until row.size) {
            val ref = row.ref(term)
            when {
                Term.isInt(ref) -> integers += Term.intVar(ref)
                Term.isReal(ref) -> reals += Term.realVar(ref)
                else -> booleans += Term.lit(ref) ushr 1
            }
        }
    }
    val encoding = LinearTheoryEncoding(target, sourceIndex, integerPins, booleanPins, cancellation,
        booleans, integers, reals, allocator)
    val forms = try {
        val decline = selected.install(source, encoding)
        if (decline != null) {
            onDecline(decline)
            return null
        }
        encoding.finish() ?: run {
            onDecline(EncoderDecline.UNSUPPORTED)
            return null
        }
    } catch (_: LinearEncodingInterrupted) {
        onDecline(EncoderDecline.RESOURCE)
        return null
    }
    if (cancellation.pollStop()) {
        onDecline(EncoderDecline.RESOURCE)
        return null
    }
    val attribution = if (source is EncodedTheoryFactor && integerPins.isEmpty() && booleanPins.isEmpty() &&
        encoding.auxiliaryDefinitions().isEmpty() && encoding.guardDefinitions().isEmpty() &&
        encoding.realAuxiliaries.isEmpty()
    ) source.attribution else EncodingAttribution(sourceIndex,
        booleans.sorted().map(::SourceBoolId), integers.sorted().map(::SourceIntId),
        reals.sorted().map(::SourceRealId), integerConditions = integerPins,
        booleanConditions = booleanPins, auxiliaries = encoding.realAuxiliaries,
        affineAuxiliaries = encoding.auxiliaryDefinitions(),
        linearGuards = encoding.guardDefinitions(), conditions = conditions)
    return forms.map { EncodedTheoryFactor(source, it, attribution) }
}

private class LinearTheoryEncoding(
    override val target: EncodingTarget,
    override val sourceFactorIndex: Int,
    private val fixedIntegers: Map<SourceIntId, BigInt>,
    private val fixedBooleans: Map<SourceBoolId, Boolean>,
    override val cancellation: ExecutionControl,
    private val booleans: Set<Int>,
    private val integers: Set<Int>,
    private val reals: Set<Int>,
    private val allocator: EncodingRealAllocator,
) : TheoryEncoding {
    private val owner = EncodingNamespace()
    private val formulas = ArrayList<LinearEncodingFormula>()
    private val auxiliaries = ArrayList<EncodingAffineExpression?>()
    private val guards = ArrayList<LinearEncodingFormula?>()
    private val lowering = LinearFormulaLowering(cancellation)
    val realAuxiliaries = ArrayList<TheoryRealId>()
    private val usedReals = HashSet<TheoryRealId>()

    override fun fixedInteger(id: SourceIntId): BigInt? = fixedIntegers[id]
    override fun fixedBoolean(id: SourceBoolId): Boolean? = fixedBooleans[id]

    override fun linear(form: LinearForm) {
        linearFormula(LinearEncodingFormula.Relation(form))
    }

    override fun linearFormula(formula: LinearEncodingFormula) {
        lowering.checkpoint()
        formulas += formula
    }

    override fun realAuxiliary(): EncodingRealAuxiliary {
        require(target == EncodingTarget.LINEAR) { "private real coordinates require a linear consumer" }
        lowering.checkpoint()
        return owner.realAuxiliary(allocator.allocate()).also { realAuxiliaries += it.coordinate }
    }

    override fun auxiliary(): EncodingAuxiliary {
        lowering.checkpoint()
        return owner.auxiliary(auxiliaries.size).also { auxiliaries += null }
    }

    override fun define(auxiliary: EncodingAuxiliary, expression: EncodingAffineExpression) {
        require(auxiliary.owner === owner) { "foreign encoding auxiliary" }
        require(auxiliaries[auxiliary.index] == null) { "duplicate encoding auxiliary definition" }
        lowering.checkpoint()
        auxiliaries[auxiliary.index] = expression
    }

    override fun guard(): EncodingGuard {
        lowering.checkpoint()
        return owner.guard(guards.size).also { guards += null }
    }

    override fun define(guard: EncodingGuard, formula: LinearEncodingFormula) {
        require(guard.owner === owner) { "foreign encoding guard" }
        require(guards[guard.index] == null) { "duplicate encoding guard definition" }
        lowering.checkpoint()
        guards[guard.index] = formula
    }

    fun auxiliaryDefinitions(): List<EncodingAffineExpression> = auxiliaries.map { checkNotNull(it) }
    fun guardDefinitions(): List<LinearEncodingFormula> = guards.map { checkNotNull(it) }

    fun finish(): List<LinearForm>? {
        if (formulas.isEmpty()) return null
        require(auxiliaries.none { it == null }) { "missing encoding auxiliary definition" }
        require(guards.none { it == null }) { "missing encoding guard definition" }
        for (index in auxiliaries.indices) expand(checkNotNull(auxiliaries[index]), setOf(index))
        for (index in guards.indices) clauses(checkNotNull(guards[index]), setOf(index))
        usedReals.clear()
        val clauses = lowering.and(formulas.map { clauses(it) })
        require(usedReals.containsAll(realAuxiliaries)) { "unattributed private real coordinate" }
        val unchanged = formulas.singleOrNull() as? LinearEncodingFormula.Relation
        if (unchanged != null && auxiliaries.isEmpty() && guards.isEmpty() && realAuxiliaries.isEmpty()) {
            lowering.checkpoint()
            return listOf(unchanged.form)
        }
        return lowering.forms(clauses)
    }

    private fun validate(reference: Int) {
        require(when {
            Term.isInt(reference) -> Term.intVar(reference) in integers
            Term.isReal(reference) -> Term.realVar(reference) in reals
            Term.isBool(reference) -> (Term.lit(reference) ushr 1) in booleans
            else -> false
        }) { "foreign source coordinate in encoding" }
    }

    private fun expand(
        expression: EncodingAffineExpression,
        active: Set<Int> = emptySet(),
    ): Pair<Map<Int, BigFraction>, BigFraction> {
        val coefficients = LinkedHashMap<Int, BigFraction>()
        var constant = expression.constant
        for (term in expression.terms) {
            lowering.checkpoint()
            val auxiliary = term.auxiliary
            val privateReal = term.realAuxiliary
            if (privateReal != null) {
                require(privateReal.owner === owner) { "foreign encoding real auxiliary" }
                usedReals += privateReal.coordinate
                val reference = Term.ofRealVar(privateReal.coordinate.index)
                coefficients[reference] = (coefficients[reference] ?: BigFraction.ZERO) + term.coefficient
            } else if (auxiliary == null) {
                val reference = checkNotNull(term.reference)
                validate(reference)
                coefficients[reference] = (coefficients[reference] ?: BigFraction.ZERO) + term.coefficient
            } else {
                require(auxiliary.owner === owner) { "foreign encoding auxiliary" }
                require(auxiliary.index !in active) { "cyclic encoding auxiliary definition" }
                val (nested, offset) = expand(checkNotNull(auxiliaries[auxiliary.index]), active + auxiliary.index)
                constant += offset * term.coefficient
                for ((reference, value) in nested) {
                    lowering.checkpoint()
                    coefficients[reference] = (coefficients[reference] ?: BigFraction.ZERO) + value * term.coefficient
                }
            }
        }
        return coefficients.filterValues { it != BigFraction.ZERO } to constant
    }

    private fun clauses(
        formula: LinearEncodingFormula,
        active: Set<Int> = emptySet(),
    ): List<List<LinearRow>> {
        lowering.checkpoint()
        return when (formula) {
            is LinearEncodingFormula.Relation -> {
                for (row in formula.form.rows) {
                    lowering.checkpoint(row.size.toLong() + 1)
                    require(row.activator == LinearRow.ALWAYS || row.activator in booleans)
                    for (term in 0 until row.size) validate(row.ref(term))
                }
                lowering.relation(formula.form)
            }
            is LinearEncodingFormula.Comparison -> {
                val (terms, constant) = expand(formula.expression)
                val row = ExactSearchRow.of(terms.keys.toIntArray(), terms.values.toList(), formula.relation,
                    formula.bound - constant, formula.strict)
                lowering.relation(row.linearForm)
            }
            is LinearEncodingFormula.Guard -> {
                require(formula.guard.owner === owner) { "foreign encoding guard" }
                val index = formula.guard.index
                require(index !in active) { "cyclic encoding guard definition" }
                clauses(checkNotNull(guards[index]), active + index)
            }
            is LinearEncodingFormula.And -> lowering.and(formula.operands.map { clauses(it, active) })
            is LinearEncodingFormula.Or -> lowering.or(formula.operands.map { clauses(it, active) })
        }
    }

    override fun polynomial(formula: PolynomialRealFormula): Unit = error("linear target cannot install a polynomial")
    override fun integer(id: SourceIntId): PolynomialExpression = error("linear target uses source integer terms")
    override fun real(id: SourceRealId): PolynomialExpression = error("linear target uses source real terms")
    override fun conditional(
        condition: PolynomialRealFormula,
        whenTrue: PolynomialExpression,
        whenFalse: PolynomialExpression,
    ): PolynomialExpression = error("linear target uses source Boolean guards")
}
