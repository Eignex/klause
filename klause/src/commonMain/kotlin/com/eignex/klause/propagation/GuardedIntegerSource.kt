package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.ImpliedLinearPropagator
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIntervalPropagator
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.arithmetic.ReifiedLinearPropagator
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.CardinalityPropagator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.ExactPseudoBooleanPropagator
import com.eignex.klause.factor.bool.IndexedPresolveClausePropagator
import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanPropagator
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.ElementPropagator
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.unaryMinus

internal fun PropagationState.hasIntegerArithmeticSource(factorId: Int): Boolean =
    factorId in 0 until totalFactorCount && when (val factor = factorAt(factorId)) {
        is LinearPropagator, is ReifiedLinearPropagator, is ImpliedLinearPropagator,
        is ElementPropagator, is LinearIntervalPropagator -> true
        IndexedPseudoBooleanPropagator, is ExactPseudoBooleanPropagator,
        is ReifiedPseudoBooleanPropagator, is CardinalityPropagator,
        is PseudoBooleanPropagator -> factorId < baseFactorCount
        is LearnedIntegerPropagator -> integerRowReuse && !factor.outsidePublicationSubtree
        is ObjectiveCutoffPropagator -> factor.bound != null
        else -> false
    }

internal fun PropagationState.hasBooleanClauseReason(factorId: Int): Boolean =
    factorId in 0 until totalFactorCount && when (val factor = factorAt(factorId)) {
        IndexedPresolveClausePropagator -> factorId < baseFactorCount
        is ClausePropagator -> (factorId < baseFactorCount || integerRowReuse) &&
            factor.allLiteralsBool(problem.numBoolVars)
        else -> false
    }

internal class IntegerBoundsRow(
    val identity: Any,
    val variables: IntArray,
    val coefficients: Array<BigInt>,
    val lower: BigInt?,
    val upper: BigInt?,
)

internal class IntegerSourceRow private constructor(
    val linear: LinearPropagator?,
    private val retained: IntegerConflictRow?,
    private val interval: LinearIntervalPropagator?,
    private val bounds: IntegerBoundsRow?,
    val guard: Int,
) {
    constructor(linear: LinearPropagator, guard: Int = Lit.NONE) : this(linear, null, null, null, guard)
    constructor(row: IntegerConflictRow) : this(null, row, null, null, row.guard)
    constructor(interval: LinearIntervalPropagator) : this(null, null, interval, null, Lit.NONE)
    constructor(bounds: IntegerBoundsRow, guard: Int = Lit.NONE) : this(null, null, null, bounds, guard)

    val identity: Any get() = linear ?: interval ?: bounds?.identity ?: checkNotNull(retained)
    private val op: LinearOp get() = linear?.op ?: LinearOp.LE
    val hasUpper: Boolean
        get() = when {
            interval != null -> interval.interval.upper != null
            bounds != null -> bounds.upper != null
            else -> op == LinearOp.LE || op == LinearOp.EQ
        }
    val hasLower: Boolean
        get() = when {
            interval != null -> interval.interval.lower != null
            bounds != null -> bounds.lower != null
            else -> op == LinearOp.GE || op == LinearOp.EQ
        }
    val variables: IntArray
        get() = linear?.vars ?: interval?.vars ?: bounds?.variables ?: checkNotNull(retained).variables

    fun row(useLo: Boolean, budget: ArithmeticLearningBudget? = null): IntegerConflictRow? = when {
        retained != null -> retained.takeIf { useLo }
        bounds != null -> (if (useLo) bounds.upper else bounds.lower)?.let {
            IntegerConflictRow.source(bounds.variables, bounds.coefficients, it, useLo, guard, budget)
        }
        interval != null -> {
            val bound = if (useLo) interval.interval.upper else interval.interval.lower
            bound?.let {
                val n = interval.vars.size
                budget?.spend(bytes = n.toLong() * 8)
                val coefficients = Array(n) {
                    budget?.spend()
                    interval.exactCoefficient(it)
                }
                IntegerConflictRow.source(interval.vars, coefficients, bound, useLo, guard, budget)
            }
        }
        else -> IntegerConflictRow.source(checkNotNull(linear), useLo, guard, budget)
    }
}

internal class GuardedIntegerSource(
    private val state: PropagationState,
    private val budget: ArithmeticLearningBudget = ArithmeticLearningBudget(state),
) {
    private val validated = mutableMapOf<Int, IntegerSourceRow>()

    private fun decline(cause: String, factorId: Int): Nothing? {
        state.arithmeticLearningTrace?.record("integer.source-decline.$cause", factorId.toLong())
        return null
    }

    fun source(factorId: Int, trail: Int = state.undo.size, forBoundReason: Boolean = false): IntegerSourceRow? {
        budget.spend()
        if (forBoundReason && factorId in 0 until state.baseFactorCount &&
            (state.problem.factors[factorId] as? Element)?.isReal == false
        ) {
            return decline("element-support-reason", factorId)
        }
        validated[factorId]?.let {
            return if (state.integerGuardTrueAt(it.guard, trail)) it else decline("guard-history", factorId)
        }
        val source = discover(factorId, trail, forBoundReason) ?: return null
        budget.spend(bytes = 80)
        validated[factorId] = source
        return source
    }

    private fun discover(factorId: Int, trail: Int, forBoundReason: Boolean): IntegerSourceRow? {
        budget.spend()
        if (factorId >= state.baseFactorCount && factorId < state.totalFactorCount) {
            (state.factorAt(factorId) as? ObjectiveCutoffPropagator)?.let { cutoff ->
                if (state.declineCutoffReasons) {
                    state.cutoffReasonDeclined = true
                    return decline("cutoff-binding", factorId)
                }
                cutoff.linear?.let { return IntegerSourceRow(it) }
                cutoff.toIntegerConflictRow(budget)?.let { return IntegerSourceRow(it) }
                return decline("objective-cutoff-unbound", factorId)
            }
            if (!state.integerRowReuse) return decline("retained-reuse-disabled", factorId)
            if (forBoundReason) {
                (state.factorAt(factorId) as? ClausePropagator)?.let { clause ->
                    return if (clause.allLiteralsBool(state.problem.numBoolVars)) {
                        discoverClause(clause, clause.literals, factorId)
                    } else {
                        decline("non-boolean-clause", factorId)
                    }
                }
            }
            val retained = state.factorAt(factorId) as? LearnedIntegerPropagator
                ?: return decline("not-arithmetic", factorId)
            if (retained.outsidePublicationSubtree) return decline("retained-subtree-ended", factorId)
            if (!state.integerGuardTrueAt(retained.row.guard, trail)) return decline("guard-history", factorId)
            return IntegerSourceRow(retained.row)
        }
        if (factorId !in 0 until state.baseFactorCount) return decline("not-original", factorId)
        budget.spend(state.factorIntVars(factorId).size.toLong() + 1)
        return when (val original = state.problem.factors[factorId]) {
            is Linear -> {
                if (original.realVars.isNotEmpty() || original.boolLits.isNotEmpty() || original.hasRealStorage) {
                    return decline("real-coordinates", factorId)
                }
                if (original.isImplied) {
                    if (original.isRange) return decline("implied-range", factorId)
                    val guard = original.activatorLit
                    val aux = Lit.variable(guard)
                    val integral = original.integralConstants ?: return decline("constants", factorId)
                    val truth = state.boolValues[aux] ?: return decline("guard-unassigned", factorId)
                    if (!Lit.evaluate(guard, truth)) return decline("guard-inactive", factorId)
                    if (!state.integerGuardTrueAt(guard, trail)) return decline("guard-history", factorId)
                    if (original.op == LinearOp.NE) return decline("disequality", factorId)
                    val source = state.factorAt(factorId) as? ImpliedLinearPropagator
                        ?: return decline("projection-kind", factorId)
                    val wideCoeffs = source.wideCoeffsOrNull
                    if (wideCoeffs != null) {
                        if (source.activatorLit != guard || source.op != original.op ||
                            source.exactBound != integral.exactBound || !source.vars.contentEquals(original.vars) ||
                            wideCoeffs.indices.any { wideCoeffs[it] != integral.exactCoeff(it) }
                        ) return decline("projection-identity", factorId)
                        budget.spend(
                            work = source.vars.size.toLong() * 2,
                            bytes = 96 + source.vars.size.toLong() * 2 * Int.SIZE_BYTES,
                        )
                        return IntegerSourceRow(
                            LinearPropagator(source.intVars, source.vars, wideCoeffs, source.op, source.exactBound),
                            guard,
                        )
                    }
                    val constants = original.integerConstants ?: return decline("wide-constants", factorId)
                    if (source.activatorLit != guard || source.op != original.op ||
                        source.bound != constants.bound || !source.vars.contentEquals(original.vars) ||
                        !source.coeffs.contentEquals(constants.coeffs)
                    ) return decline("projection-identity", factorId)
                    budget.spend(
                        work = source.vars.size.toLong() * 2,
                        bytes = 96 + source.vars.size.toLong() * 2 * Int.SIZE_BYTES,
                    )
                    return IntegerSourceRow(
                        LinearPropagator(
                            intArrayOf(), source.intVars, source.coeffs, source.vars, source.op, constants.bound,
                        ),
                        guard,
                    )
                }
                if (original.isRange) {
                    val projection = state.factorAt(factorId) as? LinearIntervalPropagator
                        ?: return decline("projection-kind", factorId)
                    if (projection.source !== original) return decline("projection-identity", factorId)
                    return IntegerSourceRow(projection)
                }
                if (original.isEquivalent) {
                    val aux = original.activatorBoolVar
                    val integral = original.integralConstants ?: return decline("constants", factorId)
                    val truth = state.boolValues[aux] ?: return decline("guard-unassigned", factorId)
                    val guard = Lit.make(aux, truth)
                    if (!state.integerGuardTrueAt(guard, trail)) return decline("guard-history", factorId)
                    val op = if (truth) original.op else when (original.op) {
                        LinearOp.LE -> LinearOp.GE
                        LinearOp.GE -> LinearOp.LE
                        LinearOp.EQ -> LinearOp.NE
                        LinearOp.NE -> LinearOp.EQ
                    }
                    if (op == LinearOp.NE) return decline("disequality", factorId)
                    val source = state.factorAt(factorId) as? ReifiedLinearPropagator
                        ?: return decline("projection-kind", factorId)
                    val wideCoeffs = source.wideCoeffsOrNull
                    if (wideCoeffs != null) {
                        if (source.auxBoolVar != aux || source.op != original.op ||
                            source.exactBound != integral.exactBound || !source.vars.contentEquals(original.vars) ||
                            wideCoeffs.indices.any { wideCoeffs[it] != integral.exactCoeff(it) }
                        ) return decline("projection-identity", factorId)
                        if (!truth) budget.scalar(source.exactBound, BIG_ONE)
                        val bound = if (truth) source.exactBound else when (original.op) {
                            LinearOp.LE -> source.exactBound + BIG_ONE
                            LinearOp.GE -> source.exactBound - BIG_ONE
                            else -> source.exactBound
                        }
                        budget.spend(
                            work = source.vars.size.toLong() * 2,
                            bytes = 96 + source.vars.size.toLong() * 2 * Int.SIZE_BYTES,
                        )
                        return IntegerSourceRow(
                            LinearPropagator(source.intVars, source.vars, wideCoeffs, op, bound), guard,
                        )
                    }
                    val constants = original.integerConstants ?: return decline("wide-constants", factorId)
                    if (source.auxBoolVar != aux || source.op != original.op ||
                        source.bound != constants.bound || !source.vars.contentEquals(original.vars) ||
                        !source.coeffs.contentEquals(constants.coeffs)
                    ) return decline("projection-identity", factorId)
                    val bound = if (truth) constants.bound else when (original.op) {
                        LinearOp.LE -> addExact(constants.bound, 1L)
                        LinearOp.GE -> subExact(constants.bound, 1L)
                        else -> constants.bound
                    }
                    budget.spend(
                        work = source.vars.size.toLong() * 2,
                        bytes = 96 + source.vars.size.toLong() * 2 * Int.SIZE_BYTES,
                    )
                    return IntegerSourceRow(
                        LinearPropagator(intArrayOf(), source.intVars, source.coeffs, source.vars, op, bound), guard,
                    )
                }
                val source = state.factorAt(factorId) as? LinearPropagator
                    ?: return decline("projection-kind", factorId)
                val wideCoeffs = source.wideCoeffsOrNull
                if (wideCoeffs != null) {
                    val constants = original.integralConstants ?: return decline("constants", factorId)
                    if (source.op == LinearOp.NE || source.op != original.op ||
                        source.exactBound != constants.exactBound ||
                        !source.vars.contentEquals(original.vars) || wideCoeffs.indices.any {
                            wideCoeffs[it] != constants.exactCoeff(it)
                        }) return decline("projection-identity", factorId)
                    return IntegerSourceRow(source)
                }
                val constants = original.integerConstants ?: return decline("constants", factorId)
                if (source.boolVars.isNotEmpty() || source.op == LinearOp.NE || source.op != original.op ||
                    source.bound != constants.bound || !source.vars.contentEquals(original.vars) ||
                    !source.coeffs.contentEquals(constants.coeffs)) {
                    return decline("projection-identity-or-operation", factorId)
                }
                IntegerSourceRow(source)
            }
            is Element -> {
                if (original.isReal) return null
                if (forBoundReason) return decline("element-support-reason", factorId)
                if (!original.arrIsVars) return decline("element-constant-array", factorId)
                val source = state.factorAt(factorId) as? ElementPropagator
                    ?: return decline("projection-kind", factorId)
                if (source.idx != original.idx || source.result != original.result ||
                    source.arrIsVars != original.arrIsVars || source.indexOffset != original.indexOffset ||
                    source.arr !== original.arr) return decline("projection-identity", factorId)
                val selected = state.domainAt(original.idx, trail)
                if (selected.min != selected.max) return decline("element-unfixed-selection", factorId)
                val first = original.indexOffset.toLong()
                if (selected.min < first || selected.min >= first + original.arr.size) {
                    return decline("element-selection-range", factorId)
                }
                val cell = original.arr[(selected.min - first).toInt()]
                if (cell !in 0 until state.problem.numIntVars.toLong()) {
                    return decline("element-cell-coordinate", factorId)
                }
                budget.spend(work = 4, bytes = 192)
                val variables = intArrayOf(original.result, cell.toInt())
                val guard = Lit.make(state.atomVarEq(original.idx, selected.min), true)
                if (!state.integerGuardTrueAt(guard, trail)) return decline("guard-history", factorId)
                IntegerSourceRow(LinearPropagator(intArrayOf(), variables, longArrayOf(1, -1), variables,
                    LinearOp.EQ, 0), guard)
            }
            is PseudoBoolean -> discoverPseudoBoolean(original, original.literals, original.constants, original.op,
                guard = Lit.NONE, factorId = factorId)
            is ReifiedPseudoBoolean -> discoverReifiedPseudoBoolean(original, trail, factorId)
            is Cardinality -> discoverCardinality(original, factorId)
            is Clause -> if (forBoundReason) {
                discoverClause(original, original.literals, factorId)
            } else {
                decline("source-kind", factorId)
            }
            else -> decline("source-kind", factorId)
        }
    }

    private fun discoverPseudoBoolean(
        identity: Any,
        literals: IntArray,
        constants: IntegralConstants,
        op: PbOp,
        guard: Int,
        factorId: Int,
        adjustedBound: BigInt = constants.exactBound,
    ): IntegerSourceRow? {
        val n = literals.size
        if (n == 0) return decline("empty-pb", factorId)
        budget.spend(work = n.toLong(), bytes = n.toLong() * 48L + 80L)
        val variables = IntArray(n)
        val coefficients = Array(n) { BIG_ZERO }
        var negShift = BIG_ZERO
        for (k in 0 until n) {
            budget.spend()
            val lit = literals[k]
            val boolVar = Lit.variable(lit)
            if (boolVar !in 0 until state.problem.numBoolVars) return decline("non-boolean-pb", factorId)
            val weight = constants.exactCoeff(k)
            variables[k] = boolRowVar(boolVar)
            if (Lit.isPositive(lit)) {
                coefficients[k] = weight
            } else {
                budget.scalar(weight, BIG_ONE)
                coefficients[k] = -weight
                budget.scalar(negShift, weight)
                negShift += weight
            }
        }
        budget.scalar(adjustedBound, negShift)
        val rhs = adjustedBound - negShift
        val lower = if (op == PbOp.GE || op == PbOp.EQ) rhs else null
        val upper = if (op == PbOp.LE || op == PbOp.EQ) rhs else null
        return IntegerSourceRow(IntegerBoundsRow(identity, variables, coefficients, lower, upper), guard)
    }

    private fun discoverReifiedPseudoBoolean(
        original: ReifiedPseudoBoolean,
        trail: Int,
        factorId: Int,
    ): IntegerSourceRow? {
        val aux = original.auxBoolVar
        if (aux !in 0 until state.problem.numBoolVars) return decline("non-boolean-pb", factorId)
        val truth = state.boolValues[aux] ?: return decline("guard-unassigned", factorId)
        val guard = Lit.make(aux, truth)
        if (!state.integerGuardTrueAt(guard, trail)) return decline("guard-history", factorId)
        val op = if (truth) original.op else when (original.op) {
            PbOp.LE -> PbOp.GE
            PbOp.GE -> PbOp.LE
            PbOp.EQ -> return decline("disequality", factorId)
        }
        val rawBound = original.constants.exactBound
        if (!truth) budget.scalar(rawBound, BIG_ONE)
        val bound = if (truth) rawBound else when (original.op) {
            PbOp.LE -> rawBound + BIG_ONE
            PbOp.GE -> rawBound - BIG_ONE
            PbOp.EQ -> rawBound
        }
        return discoverPseudoBoolean(original, original.literals, original.constants, op, guard, factorId, bound)
    }

    private fun discoverCardinality(original: Cardinality, factorId: Int): IntegerSourceRow? {
        val literals = original.literals
        val n = literals.size
        if (n == 0) return decline("empty-cardinality", factorId)
        budget.spend(work = n.toLong(), bytes = n.toLong() * 32L + 80L)
        val variables = IntArray(n)
        val coefficients = Array(n) { BIG_ONE }
        var negCount = 0L
        for (k in 0 until n) {
            budget.spend()
            val lit = literals[k]
            val boolVar = Lit.variable(lit)
            if (boolVar !in 0 until state.problem.numBoolVars) return decline("non-boolean-cardinality", factorId)
            variables[k] = boolRowVar(boolVar)
            if (!Lit.isPositive(lit)) {
                coefficients[k] = -BIG_ONE
                negCount++
            }
        }
        val lower = if (original.min > 0) bigIntOf(original.min.toLong() - negCount) else null
        val upper = if (original.max < n) bigIntOf(original.max.toLong() - negCount) else null
        if (lower == null && upper == null) return decline("trivial-cardinality", factorId)
        return IntegerSourceRow(IntegerBoundsRow(original, variables, coefficients, lower, upper))
    }

    private fun discoverClause(identity: Any, literals: IntArray, factorId: Int): IntegerSourceRow? {
        val n = literals.size
        if (n == 0) return decline("empty-clause", factorId)
        budget.spend(work = n.toLong(), bytes = n.toLong() * 32L + 80L)
        val variables = IntArray(n)
        val coefficients = Array(n) { BIG_ONE }
        var negCount = 0L
        for (k in 0 until n) {
            budget.spend()
            val lit = literals[k]
            val boolVar = Lit.variable(lit)
            if (boolVar !in 0 until state.problem.numBoolVars) return decline("non-boolean-clause", factorId)
            variables[k] = boolRowVar(boolVar)
            if (!Lit.isPositive(lit)) {
                coefficients[k] = -BIG_ONE
                negCount++
            }
        }
        return IntegerSourceRow(IntegerBoundsRow(identity, variables, coefficients, bigIntOf(1L - negCount), null))
    }
}

internal fun PropagationState.integerGuardTrueAt(guard: Int, trail: Int = undo.size): Boolean {
    if (guard == Lit.NONE) return true
    val variable = Lit.variable(guard)
    if (variable < problem.numBoolVars) return boolPinnedAt(variable, trail) && litTruth(guard) == true
    val atom = atomIdOf(variable)
    val domain = domainAt(atoms.intVar[atom], trail)
    val threshold = atoms.threshold[atom]
    val truth = when (atoms.kind[atom]) {
        AtomKind.GE -> if (domain.min >= threshold) true else if (domain.max < threshold) false else null
        AtomKind.LE -> if (domain.max <= threshold) true else if (domain.min > threshold) false else null
        AtomKind.EQ -> if (domain.min == threshold && domain.max == threshold) true
        else if (!inDomainAt(atoms.intVar[atom], threshold, trail, domain)) false else null
    }
    return truth != null && Lit.evaluate(guard, truth)
}
