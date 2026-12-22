package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.reifyRealLinear
import com.eignex.klause.model.AllDifferent
import com.eignex.klause.model.AllDifferentOpt
import com.eignex.klause.model.And
import com.eignex.klause.model.AtLeast
import com.eignex.klause.model.AtMost
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolLiteral
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.CardinalityExpr
import com.eignex.klause.model.CircuitExpr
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
import com.eignex.klause.model.GccExprOpt
import com.eignex.klause.model.Iff
import com.eignex.klause.model.Implies
import com.eignex.klause.model.IncreasingExpr
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.InverseChannel
import com.eignex.klause.model.LexExpr
import com.eignex.klause.model.MddExpr
import com.eignex.klause.model.NValueExpr
import com.eignex.klause.model.NValueExprOpt
import com.eignex.klause.model.NValueMode
import com.eignex.klause.model.NominalEq
import com.eignex.klause.model.Not
import com.eignex.klause.model.Or
import com.eignex.klause.model.PseudoBooleanExpr
import com.eignex.klause.model.RegularExpr
import com.eignex.klause.model.SetDisjoint
import com.eignex.klause.model.SetEq
import com.eignex.klause.model.SetIn
import com.eignex.klause.model.SetNominalIn
import com.eignex.klause.model.SetSubsetOf
import com.eignex.klause.model.SortExpr
import com.eignex.klause.model.SubcircuitExpr
import com.eignex.klause.model.SymmetricAllDifferent
import com.eignex.klause.model.TableConstraint
import com.eignex.klause.model.VariableCumulativeExpr
import com.eignex.klause.model.XorExpr
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.klause.factor.circuit.Circuit as CircuitFactor
import com.eignex.klause.factor.global.AllDifferent as AllDifferentFactor
import com.eignex.klause.factor.global.GlobalCardinality as GccFactor
import com.eignex.klause.factor.global.Increasing as IncreasingFactor
import com.eignex.klause.factor.global.Inverse as InverseFactor
import com.eignex.klause.factor.global.NValue as NValueFactor
import com.eignex.klause.factor.global.Sort as SortFactor
import com.eignex.klause.factor.global.SymmetricAllDifferent as SymmetricAllDifferentFactor
import com.eignex.klause.factor.scheduling.Cumulative as CumulativeFactor
import com.eignex.klause.factor.scheduling.Diffn as DiffnFactor
import com.eignex.klause.factor.table.Regular as RegularFactor

internal fun Lowering.assertExpr(expr: BoolExpr) {
    when (expr) {
        is And -> for (c in expr.children) assertExpr(c)

        is Implies -> assertExpr(Or(listOf(negate(expr.left), expr.right)))

        is Iff -> {
            assertExpr(Implies(expr.left, expr.right))
            assertExpr(Implies(expr.right, expr.left))
        }

        is Or -> {
            val lits = IntArray(expr.children.size)
            for (i in expr.children.indices) lits[i] = lowerToLit(expr.children[i])
            factors += Clause(lits)
        }

        is AtMost -> {
            val lits = lowerAllBool(expr.children)
            factors += Cardinality(lits, 0, expr.k)
        }

        is AtLeast -> {
            val lits = lowerAllBool(expr.children)
            factors += Cardinality(lits, expr.k, lits.size)
        }

        is CardinalityExpr -> {
            val lits = lowerAllBool(expr.children)
            factors += Cardinality(lits, expr.min, expr.max)
        }

        is Not, is BoolRef, is BoolLiteral, is NominalEq -> {
            factors += Clause(intArrayOf(lowerToLit(expr)))
        }

        is IntCompare -> assertIntCompare(expr)

        is FloatLinearConstraint -> assertFloatLinear(expr)

        is ContinuousRealEquality -> assertContinuousEquality(expr)

        is AllDifferent -> assertAllDifferent(expr.terms)

        is SymmetricAllDifferent -> assertSymmetricAllDifferent(expr)

        is InverseChannel -> assertInverse(expr)

        is MddExpr -> assertMdd(expr)

        is CostMddExpr -> assertCostMdd(expr)

        is CostRegularExpr -> assertCostRegular(expr)

        is CircuitExpr -> assertCircuit(expr.succ, expr.valueOffset, sub = false)

        is SubcircuitExpr -> assertCircuit(expr.succ, expr.valueOffset, sub = true)

        is CumulativeExpr -> assertCumulative(expr)

        is DisjunctiveExpr -> assertDisjunctive(expr)

        is SortExpr -> assertSort(expr)

        is IncreasingExpr -> assertIncreasing(expr)

        is DiffnExpr -> assertDiffn(expr)

        is RegularExpr -> assertRegular(expr)

        is AllDifferentOpt -> assertAllDifferentOpt(expr)

        is CumulativeExprOpt -> assertCumulativeOpt(expr)

        is DisjunctiveExprOpt -> assertDisjunctiveOpt(expr)

        is NValueExprOpt -> assertNValueOpt(expr)

        is NValueExpr -> assertNValue(expr)

        is GccExprOpt -> assertGccOpt(expr)

        is LexExpr -> assertLex(expr)

        is VariableCumulativeExpr -> assertVariableCumulative(expr)

        is FactorConstraint -> assertFactorConstraint(expr)

        is SetIn -> assertSetIn(expr)

        is SetNominalIn -> assertSetNominalIn(expr)

        is SetSubsetOf -> assertSetSubsetOf(expr)

        is SetDisjoint -> assertSetDisjoint(expr)

        is SetEq -> assertSetEq(expr)

        is TableConstraint -> assertExpr(expandTable(expr))

        is PseudoBooleanExpr -> {
            val lits = lowerAllBool(expr.lits)
            factors += PseudoBoolean(
                weights = LongArray(expr.weights.size) { expr.weights[it].toLong() },
                literals = lits,
                op = expr.op,
                bound = expr.bound.toLong(),
            )
        }

        is XorExpr -> {
            val lits = lowerAllBool(expr.children)
            factors += Xor(lits, targetParity = 1)
        }
    }
}

internal fun Lowering.expandTable(t: TableConstraint): BoolExpr {
    val lifted = t.terms.map { lift(it) }
    val tuples = t.tuples.map { tup ->
        And(
            lifted.indices.map { i ->
                IntCompare(lifted[i], IntCmpOp.EQ, IntLit(tup[i]))
            },
        )
    }
    return if (t.negative) {
        And(tuples.map { Not(it) })
    } else {
        if (tuples.size == 1) tuples[0] else Or(tuples)
    }
}

internal fun Lowering.assertFloatLinear(constraint: FloatLinearConstraint) {
    val variables = IntArray(constraint.varNames.size) { realVarIdByName.getValue(constraint.varNames[it]) }
    val (operation, strict) = floatComparison(constraint.op)
    factors += Linear(emptyIntArray(), emptyDoubleArray(), variables, constraint.coeffs.copyOf(),
        operation, constraint.bound, strict)
}

internal fun Lowering.reifyFloatLinear(constraint: FloatLinearConstraint): Int {
    val variables = IntArray(constraint.varNames.size) { realVarIdByName.getValue(constraint.varNames[it]) }
    val (operation, strict) = floatComparison(constraint.op)
    return reifyRealLinear(constraint.coeffs.copyOf(), variables, operation, constraint.bound, strict)
}

private fun floatComparison(operation: IntCmpOp): Pair<LinearOp, Boolean> = when (operation) {
    IntCmpOp.LE -> LinearOp.LE to false
    IntCmpOp.LT -> LinearOp.LE to true
    IntCmpOp.GE -> LinearOp.GE to false
    IntCmpOp.GT -> LinearOp.GE to true
    IntCmpOp.EQ -> LinearOp.EQ to false
    IntCmpOp.NE -> LinearOp.NE to false
}

internal fun Lowering.assertAllDifferent(terms: List<IntExpr>) {
    val lifted = terms.map { lift(it) }
    // The global factor needs distinct bare columns; anything else falls back to pairwise NE.
    if (lifted.all { it is IntColumn }) {
        val ids = IntArray(lifted.size) { (lifted[it] as IntColumn).id }
        if (ids.toSet().size == ids.size) {
            factors += AllDifferentFactor(ids)
            return
        }
    }
    for (i in lifted.indices) {
        for (j in i + 1 until lifted.size) {
            assertExpr(IntCompare(lifted[i], IntCmpOp.NE, lifted[j]))
        }
    }
}

// Channeling globals need concrete var ids, so a lifted residual is materialised as a pinned aux var.
internal fun Lowering.varIdOfLifted(e: IntExpr): Int = materializeIntVar(lift(e))

private fun Lowering.liftToColumns(exprs: List<IntExpr>, context: String, term: String = "start"): IntArray {
    val lifted = exprs.map { lift(it) }
    require(lifted.all { it is IntColumn }) {
        "$context: every $term term must be a bare variable reference (no arithmetic)."
    }
    return IntArray(lifted.size) { (lifted[it] as IntColumn).id }
}

internal fun Lowering.assertSymmetricAllDifferent(expr: SymmetricAllDifferent) {
    val ids = IntArray(expr.terms.size) { varIdOfLifted(expr.terms[it]) }
    factors += SymmetricAllDifferentFactor(ids, indexOffset = expr.indexOffset)
}

internal fun Lowering.assertInverse(expr: InverseChannel) {
    val f = IntArray(expr.f.size) { varIdOfLifted(expr.f[it]) }
    val g = IntArray(expr.g.size) { varIdOfLifted(expr.g[it]) }
    factors += InverseFactor(f, g, fOffset = expr.fOffset, gOffset = expr.gOffset)
}

// The factor is 0-indexed; a nonzero valueOffset channels 0-indexed aux vars to the originals.
internal fun Lowering.assertCircuit(succ: List<IntExpr>, valueOffset: Int, sub: Boolean) {
    val n = succ.size
    val lifted = succ.map { lift(it) }
    require(lifted.all { it is IntColumn }) {
        "${if (sub) "subcircuit" else "circuit"}: every successor term must be a bare " +
            "variable reference (no arithmetic). Got ${lifted.map { it::class.simpleName }}."
    }
    val srcIds = IntArray(n) { (lifted[it] as IntColumn).id }
    val ids = if (valueOffset == 0) {
        srcIds
    } else {
        IntArray(n) { i ->
            // Channel: aux = src - valueOffset, with aux ∈ [0, n − 1].
            val auxId = newIntVar(IntDomain(0L, (n - 1).toLong()))
            factors += Linear(
                coeffs = intArrayOf(1, -1),
                vars = intArrayOf(srcIds[i], auxId),
                op = LinearOp.EQ,
                bound = valueOffset,
            )
            auxId
        }
    }
    factors += CircuitFactor(succ = ids, subcircuit = sub)
}

internal fun Lowering.assertCumulative(expr: CumulativeExpr) {
    val ids = liftToColumns(expr.starts, "cumulative")
    factors += CumulativeFactor(
        starts = ids,
        durations = LongArray(expr.durations.size) { expr.durations[it].toLong() },
        resources = LongArray(expr.resources.size) { expr.resources[it].toLong() },
        capacity = expr.capacity.toLong(),
    )
}

internal fun Lowering.lowerPresences(presents: List<BoolExpr>): IntArray {
    val out = IntArray(presents.size)
    for (i in presents.indices) out[i] = lowerToLit(presents[i])
    return out
}

internal fun Lowering.assertAllDifferentOpt(expr: AllDifferentOpt) {
    val lifted = expr.terms.map { lift(it) }
    val presentLits = lowerPresences(expr.presents)
    if (lifted.all { it is IntColumn }) {
        val ids = IntArray(lifted.size) { (lifted[it] as IntColumn).id }
        if (ids.toSet().size == ids.size) {
            factors += AllDifferentFactor(ids, presents = presentLits)
            return
        }
    }
    // Pairwise fallback: `(present_i ∧ present_j) → (x_i ≠ x_j)`.
    for (i in lifted.indices) {
        for (j in i + 1 until lifted.size) {
            val distinct = reifyIntCompare(IntCompare(lifted[i], IntCmpOp.NE, lifted[j]))
            factors += Clause(intArrayOf(Lit.negate(presentLits[i]), Lit.negate(presentLits[j]), distinct))
        }
    }
}

internal fun Lowering.assertCumulativeOpt(expr: CumulativeExprOpt) {
    val ids = liftToColumns(expr.starts, "cumulativeOpt")
    factors += CumulativeFactor(
        starts = ids,
        durations = LongArray(expr.durations.size) { expr.durations[it].toLong() },
        resources = LongArray(expr.resources.size) { expr.resources[it].toLong() },
        capacity = expr.capacity.toLong(),
        presents = lowerPresences(expr.presents),
    )
}

internal fun Lowering.assertDisjunctiveOpt(expr: DisjunctiveExprOpt) {
    val ids = liftToColumns(expr.starts, "disjunctiveOpt")
    factors += CumulativeFactor.unary(
        starts = ids,
        durations = LongArray(expr.durations.size) { expr.durations[it].toLong() },
        presents = lowerPresences(expr.presents),
    )
}

internal fun Lowering.assertNValueOpt(expr: NValueExprOpt) {
    val xsIds = liftToColumns(expr.xs, "nvalueOpt", term = "xs")
    val nLifted = lift(expr.n)
    require(nLifted is IntColumn) { "nvalueOpt: n must be a bare variable reference." }
    val nId = nLifted.id
    val factorMode = when (expr.mode) {
        NValueMode.EQ -> NValueFactor.Mode.Eq
        NValueMode.AT_LEAST -> NValueFactor.Mode.AtLeast
        NValueMode.AT_MOST -> NValueFactor.Mode.AtMost
    }
    factors += NValueFactor(
        n = nId,
        xs = xsIds,
        mode = factorMode,
        presents = lowerPresences(expr.presents),
    )
}

internal fun Lowering.assertGccOpt(expr: GccExprOpt) {
    val xsIds = liftToColumns(expr.xs, "gccOpt", term = "xs")
    factors += GccFactor(
        xs = xsIds,
        cover = expr.cover.map { it.toLong() }.toLongArray(),
        countLow = expr.low.toIntArray(),
        countHigh = expr.high.toIntArray(),
        closed = expr.closed,
        presents = lowerPresences(expr.presents),
    )
}

internal fun Lowering.assertDisjunctive(expr: DisjunctiveExpr) {
    val ids = liftToColumns(expr.starts, "disjunctive")
    factors += CumulativeFactor.unary(
        starts = ids,
        durations = LongArray(expr.durations.size) { expr.durations[it].toLong() },
    )
}

internal fun Lowering.assertSort(expr: SortExpr) {
    val liftedXs = expr.xs.map { lift(it) }
    val liftedYs = expr.ys.map { lift(it) }
    require(liftedXs.all { it is IntColumn } && liftedYs.all { it is IntColumn }) {
        "sort: every term must be a bare variable reference (no arithmetic)."
    }
    val xsIds = IntArray(liftedXs.size) { (liftedXs[it] as IntColumn).id }
    val ysIds = IntArray(liftedYs.size) { (liftedYs[it] as IntColumn).id }
    factors += SortFactor(xs = xsIds, ys = ysIds)
}

internal fun Lowering.assertIncreasing(expr: IncreasingExpr) {
    val lifted = expr.xs.map { lift(it) }
    require(lifted.all { it is IntColumn }) {
        "increasing: every term must be a bare variable reference (no arithmetic)."
    }
    if (lifted.size < 2) return
    val ids = IntArray(lifted.size) { (lifted[it] as IntColumn).id }
    factors += IncreasingFactor(xs = ids, strict = expr.strict)
}

internal fun Lowering.assertDiffn(expr: DiffnExpr) {
    val liftedX = expr.xs.map { lift(it) }
    val liftedY = expr.ys.map { lift(it) }
    require(liftedX.all { it is IntColumn } && liftedY.all { it is IntColumn }) {
        "diffn: every coordinate term must be a bare variable reference (no arithmetic)."
    }
    val xIds = IntArray(liftedX.size) { (liftedX[it] as IntColumn).id }
    val yIds = IntArray(liftedY.size) { (liftedY[it] as IntColumn).id }
    factors += DiffnFactor(
        xs = xIds,
        ys = yIds,
        widths = LongArray(expr.widths.size) { expr.widths[it].toLong() },
        heights = LongArray(expr.heights.size) { expr.heights[it].toLong() },
    )
}

internal fun Lowering.assertRegular(expr: RegularExpr) {
    val lifted = expr.seq.map { lift(it) }
    require(lifted.all { it is IntColumn }) {
        "regular: every sequence term must be a bare variable reference (no arithmetic)."
    }
    val seqIds = IntArray(lifted.size) { (lifted[it] as IntColumn).id }
    factors += RegularFactor(
        seq = seqIds,
        numStates = expr.numStates,
        alphabetSize = expr.alphabetSize,
        transitions = expr.transitions.map { it.toLong() }.toLongArray(),
        q0 = expr.q0,
        accepting = expr.accepting.toIntArray(),
    )
}

internal fun Lowering.assertIntCompare(expr: IntCompare) {
    val (op, normBound) = normalize(expr.op, 0L)
    val combined = subtract(affine(lift(expr.left)), affine(lift(expr.right)))
    val coeffs = combined.coeffs
    val bound = normBound - combined.constant.toLong()
    emitTopLevelCmp(coeffs, op, bound)
}

internal fun Lowering.emitTopLevelCmp(coeffs: Map<Int, Int>, op: IntCmpOp, bound: Long) {
    if (coeffs.isEmpty()) {
        val holds = when (op) {
            IntCmpOp.LE -> 0L <= bound
            IntCmpOp.GE -> 0L >= bound
            IntCmpOp.EQ -> 0L == bound
            IntCmpOp.NE -> 0L != bound
            IntCmpOp.LT, IntCmpOp.GT -> error("LT/GT should have been normalized away")
        }
        if (!holds) {
            error(
                "Constraint reduces to a constant-false comparison ($op against $bound) " +
                    "and is unsatisfiable as written.",
            )
        }
        return
    }
    if (coeffs.size == 1) {
        val (id, c) = coeffs.entries.first()
        emitSingleVar(id, c, op, bound)
        return
    }
    val (varIds, coeffArr) = coeffsToArrays(coeffs)
    when (op) {
        IntCmpOp.LE -> factors += Linear(coeffArr, varIds, LinearOp.LE, bound)

        IntCmpOp.GE -> factors += Linear(coeffArr, varIds, LinearOp.GE, bound)

        IntCmpOp.EQ -> factors += Linear(coeffArr, varIds, LinearOp.EQ, bound)

        IntCmpOp.NE -> {
            // aux ↔ Σ = bound; assert ¬aux.
            val aux = newBoolVar()
            factors += Linear.reified(Lit.make(aux, true), coeffArr, varIds, LinearOp.EQ, bound)
            factors += Clause(intArrayOf(Lit.make(aux, positive = false)))
        }

        IntCmpOp.LT, IntCmpOp.GT -> error("LT/GT should have been normalized away")
    }
}

internal fun Lowering.emitSingleVar(varId: Int, coeff: Int, op: IntCmpOp, bound: Long) {
    // For c ≠ ±1 a Linear factor avoids dividing the bound by c.
    if (coeff == 1) {
        emitSingleVarCanonical(varId, op, bound)
        return
    }
    if (coeff == -1) {
        // -x op b ⟺ x op' -b with op flipped.
        val flipped = when (op) {
            IntCmpOp.LE -> IntCmpOp.GE
            IntCmpOp.GE -> IntCmpOp.LE
            IntCmpOp.EQ -> IntCmpOp.EQ
            IntCmpOp.NE -> IntCmpOp.NE
            IntCmpOp.LT, IntCmpOp.GT -> error("normalized away")
        }
        emitSingleVarCanonical(varId, flipped, -bound)
        return
    }
    factors += Linear(longArrayOf(coeff.toLong()), intArrayOf(varId), op.toLinearOp(), bound)
}

internal fun Lowering.emitSingleVarCanonical(varId: Int, op: IntCmpOp, bound: Long) {
    factors += Linear(longArrayOf(1L), intArrayOf(varId), op.toLinearOp(), bound)
}

internal fun IntCmpOp.toLinearOp(): LinearOp = when (this) {
    IntCmpOp.LE -> LinearOp.LE
    IntCmpOp.GE -> LinearOp.GE
    IntCmpOp.EQ -> LinearOp.EQ
    IntCmpOp.NE -> LinearOp.NE
    IntCmpOp.LT, IntCmpOp.GT -> error("normalized away")
}
