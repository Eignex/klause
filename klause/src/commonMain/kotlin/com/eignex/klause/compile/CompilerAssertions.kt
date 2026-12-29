package com.eignex.klause.compile

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.TupleTable
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.holds
import com.eignex.klause.ir.mirrored
import com.eignex.klause.lowering.LinRelation
import com.eignex.klause.lowering.columns
import com.eignex.klause.lowering.constRelationHolds
import com.eignex.klause.lowering.linearDomain
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.lowering.reifyExactRealLinear
import com.eignex.klause.lowering.reifyRealLinear
import com.eignex.klause.lowering.toWide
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
import com.eignex.klause.util.IdentityKey
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.klause.factor.circuit.Circuit as CircuitFactor
import com.eignex.klause.factor.global.AllDifferent as AllDifferentFactor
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
        is And -> if (assertedConjunctions.add(IdentityKey(expr))) {
            for (child in expr.children) assertExpr(child)
        }

        is Implies -> if (!assertGuardedUnary(expr)) {
            assertExpr(Or(listOf(negate(expr.left), expr.right)))
        }

        is Iff -> {
            val left = lowerToLit(expr.left)
            val right = lowerToLit(expr.right)
            factors += Clause(intArrayOf(Lit.negate(left), right))
            factors += Clause(intArrayOf(Lit.negate(right), left))
        }

        is Or -> {
            val lits = lowerAllBool(expr.children)
            if (lits.isEmpty()) factors.postContradiction(newBoolVar()) else factors += Clause(lits)
        }

        is AtMost -> assertCardinality(expr.children, 0, expr.k)

        is AtLeast -> assertCardinality(expr.children, expr.k, expr.children.size)

        is CardinalityExpr -> assertCardinality(expr.children, expr.min, expr.max)

        is Not -> {
            val child = expr.child
            if (child is TableConstraint) {
                assertTable(child.copy(negative = !child.negative))
            } else {
                factors += Clause(intArrayOf(lowerToLit(expr)))
            }
        }

        is BoolRef, is BoolLiteral, is NominalEq -> {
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

        is TableConstraint -> assertTable(expr)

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

internal fun Lowering.assertTable(t: TableConstraint) = lowerTable<Unit>(
    t,
    constant = { if (!it) factors.postContradiction(newBoolVar()) },
    expanded = { assertExpr(it) },
    native = { factors += it },
)

internal fun Lowering.reifyTable(t: TableConstraint): Int = lowerTable(
    t,
    constant = { if (it) trueLit() else falseLit() },
    expanded = { lowerToLit(it) },
    native = { body -> reifyWith { Reified(it, body) } },
)

@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
private inline fun <T> Lowering.lowerTable(
    t: TableConstraint,
    constant: (Boolean) -> T,
    expanded: (BoolExpr) -> T,
    native: (TupleTable) -> T,
): T {
    if (t.tuples.isEmpty()) return constant(t.negative)
    val arity = t.terms.size
    val lifted = t.terms.map { lift(it) }
    val constPos = IntArrayList()
    val constVal = IntArrayList()
    val varPos = IntArrayList()
    for (i in 0 until arity) {
        val term = lifted[i]
        if (term is IntLit) {
            constPos.add(i)
            constVal.add(term.value)
        } else {
            varPos.add(i)
        }
    }
    if (varPos.isEmpty()) {
        val matched = t.tuples.any { row ->
            (0 until constPos.size).all { k -> row[constPos[k]] == constVal[k] }
        }
        return constant(matched != t.negative)
    }
    // Keep the comparison decomposition when any term reads an open integer (Table/ConflictTable have no
    // enforcing theory encoder) or is an affine expression whose bounds leave 64 bits.
    for (k in 0 until varPos.size) {
        if (!canMaterializeFiniteIntTerm(lifted[varPos[k]])) {
            return expanded(expandTableLifted(lifted, t.tuples, t.negative))
        }
    }
    val rawXs = IntArray(varPos.size) { materializeIntVar(lifted[varPos[it]]) }
    // Deduplicate repeated variables in the scope so every kept tuple agrees across repeated columns.
    val firstOccurrence = MutableIntIntMap()
    val uniqueXs = IntArrayList(rawXs.size)
    val uniqueSourcePos = IntArrayList(rawXs.size)
    val duplicatePairs = IntArrayList()
    for (i in rawXs.indices) {
        val v = rawXs[i]
        val prev = firstOccurrence.getOrDefault(v, -1)
        if (prev < 0) {
            firstOccurrence.put(v, varPos[i])
            uniqueXs.add(v)
            uniqueSourcePos.add(varPos[i])
        } else {
            duplicatePairs.add(prev)
            duplicatePairs.add(varPos[i])
        }
    }
    val xs = uniqueXs.toIntArray()
    if (t.tuples.size.toLong() * xs.size > Int.MAX_VALUE) {
        return expanded(expandTableLifted(lifted, t.tuples, t.negative))
    }
    val flat = LongArrayList(t.tuples.size * xs.size)
    for (row in t.tuples) {
        var matches = true
        for (k in 0 until constPos.size) {
            if (row[constPos[k]] != constVal[k]) {
                matches = false
                break
            }
        }
        if (!matches) continue
        var p = 0
        while (p < duplicatePairs.size) {
            if (row[duplicatePairs[p]] != row[duplicatePairs[p + 1]]) {
                matches = false
                break
            }
            p += 2
        }
        if (!matches) continue
        for (k in 0 until uniqueSourcePos.size) flat.add(row[uniqueSourcePos[k]].toLong())
    }
    if (flat.isEmpty()) return constant(t.negative)
    return native(if (t.negative) ConflictTable(xs, flat.toLongArray()) else Table(xs, flat.toLongArray()))
}

private fun expandTableLifted(lifted: List<IntExpr>, rawTuples: List<List<Int>>, negative: Boolean): BoolExpr {
    val supports = Array(lifted.size) { HashMap<Int, IntCompare>() }
    val tuples = rawTuples.map { tup ->
        And(
            lifted.indices.map { i ->
                supports[i].getOrPut(tup[i]) { IntCompare(lifted[i], IntCmpOp.EQ, IntLit(tup[i])) }
            },
        )
    }
    return if (negative) {
        And(tuples.map { Not(it) })
    } else {
        if (tuples.size == 1) tuples[0] else Or(tuples)
    }
}

internal fun Lowering.canMaterializeFiniteIntTerm(expr: IntExpr): Boolean {
    val form = affine(expr)
    return form.columns.none(problemBuilder::isOpen) && linearDomain(form, intDomains) != null
}

internal fun Lowering.assertCardinality(children: List<BoolExpr>, min: Int, max: Int) =
    assertCardinality(lowerAllBool(children), min.toLong(), max.toLong())

internal fun Lowering.assertCardinality(lits: IntArray, min: Long, max: Long) {
    val lo = maxOf(0L, min)
    val hi = minOf(lits.size.toLong(), max)
    if (lo > hi) {
        factors.postContradiction(newBoolVar())
        return
    }
    if (lo == 0L && hi == lits.size.toLong()) return
    factors += Cardinality(lits, lo.toInt(), hi.toInt())
}

internal fun Lowering.assertFloatLinear(constraint: FloatLinearConstraint) {
    val variables = IntArray(constraint.varNames.size) { realVarIdByName.getValue(constraint.varNames[it]) }
    val (operation, strict) = linearComparison(constraint.op)
    if (constraint.exactCoeffs != null || constraint.exactBound != null) {
        val exactCoeffs = exactFloatCoeffs(constraint)
        val exactBound = exactFloatBound(constraint)
        if (variables.isEmpty() || exactCoeffs.all { it.isZero }) {
            val holds = operation.holds(BigFraction.ZERO.compareTo(exactBound), strict)
            if (!holds) factors.postContradiction(newBoolVar())
            return
        }
        val refs = IntArray(variables.size) { Term.ofRealVar(variables[it]) }
        factors += Linear.exact(refs, exactCoeffs, operation, exactBound, strict)
        return
    }
    factors += Linear(emptyIntArray(), emptyDoubleArray(), variables, constraint.coeffs.copyOf(),
        operation, constraint.bound, strict)
}

internal fun Lowering.reifyFloatLinear(constraint: FloatLinearConstraint): Int {
    val variables = IntArray(constraint.varNames.size) { realVarIdByName.getValue(constraint.varNames[it]) }
    val (operation, strict) = linearComparison(constraint.op)
    if (constraint.exactCoeffs != null || constraint.exactBound != null) {
        return reifyExactRealLinear(
            exactFloatCoeffs(constraint), variables, operation, exactFloatBound(constraint), strict,
        )
    }
    return reifyRealLinear(constraint.coeffs.copyOf(), variables, operation, constraint.bound, strict)
}

private fun exactFloatCoeffs(constraint: FloatLinearConstraint): List<BigFraction> =
    constraint.exactCoeffs ?: constraint.coeffs.map {
        requireNotNull(BigFraction.ofDouble(it)) { "real linear coefficient must be finite, got $it" }
    }

private fun exactFloatBound(constraint: FloatLinearConstraint): BigFraction =
    constraint.exactBound ?: requireNotNull(BigFraction.ofDouble(constraint.bound)) {
        "real linear bound must be finite, got ${constraint.bound}"
    }

internal fun linearComparison(operation: IntCmpOp): Pair<LinearOp, Boolean> = when (operation) {
    IntCmpOp.LE -> LinearOp.LE to false
    IntCmpOp.LT -> LinearOp.LE to true
    IntCmpOp.GE -> LinearOp.GE to false
    IntCmpOp.GT -> LinearOp.GE to true
    IntCmpOp.EQ -> LinearOp.EQ to false
    IntCmpOp.NE -> LinearOp.NE to false
}

internal fun Lowering.assertAllDifferent(terms: List<IntExpr>) {
    val lifted = terms.map { lift(it) }
    val ids = distinctColumnIdsOrNull(lifted)
    factors += if (ids == null) AllDifferentFactor(distinctOperands(lifted)) else AllDifferentFactor(ids)
}

internal fun distinctOperands(terms: List<IntExpr>): List<AllDifferentFactor.Operand> = terms.map { term ->
    val form = affine(term).toWide()
    val variables = form.coeffs.keys.toIntArray()
    AllDifferentFactor.Operand(
        IntArray(variables.size) { Term.ofIntVar(variables[it]) },
        variables.map { BigFraction.ofInteger(form.coeffs.getValue(it)) },
        BigFraction.ofInteger(form.constant),
    )
}

// Channeling globals need concrete var ids, so a lifted residual is materialised as a pinned aux var.
internal fun Lowering.varIdOfLifted(e: IntExpr): Int = materializeIntVar(lift(e))

private fun Lowering.liftToColumns(exprs: List<IntExpr>, context: String, term: String = "start"): IntArray =
    bareColumns(exprs.map { lift(it) }, context, "$term term")

internal fun columnIdsOrNull(terms: List<IntExpr>): IntArray? =
    if (terms.all { it is IntColumn }) IntArray(terms.size) { (terms[it] as IntColumn).id } else null

internal fun distinctColumnIdsOrNull(terms: List<IntExpr>): IntArray? =
    columnIdsOrNull(terms)?.takeIf { it.toHashSet().size == it.size }

private fun bareColumns(lifted: List<IntExpr>, context: String, role: String): IntArray =
    requireNotNull(columnIdsOrNull(lifted)) {
        "$context: every $role must be a bare variable reference (no arithmetic)."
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
    val srcIds = requireNotNull(columnIdsOrNull(lifted)) {
        "${if (sub) "subcircuit" else "circuit"}: every successor term must be a bare " +
            "variable reference (no arithmetic). Got ${lifted.map { it::class.simpleName }}."
    }
    val ids = if (valueOffset == 0) {
        srcIds
    } else {
        IntArray(n) { shiftedColumn(srcIds[it], valueOffset, IntDomain(0L, (n - 1).toLong())) }
    }
    factors += CircuitFactor(succ = ids, subcircuit = sub)
}

// The auxiliary column `source - valueOffset` over domain.
internal fun Lowering.shiftedColumn(source: Int, valueOffset: Int, domain: IntDomain): Int {
    val shifted = newIntVar(domain)
    factors += Linear(intArrayOf(1, -1), intArrayOf(source, shifted), LinearOp.EQ, valueOffset)
    return shifted
}

internal fun Lowering.assertCumulative(expr: CumulativeExpr) {
    val ids = liftToColumns(expr.starts, "cumulative")
    factors += cumulativeOf(ids, expr.durations, expr.resources, expr.capacity, emptyIntArray())
}

internal fun cumulativeOf(
    starts: IntArray,
    durations: List<Int>,
    resources: List<Int>,
    capacity: Int,
    presents: IntArray,
): CumulativeFactor = CumulativeFactor(
    starts = starts,
    durations = LongArray(durations.size) { durations[it].toLong() },
    resources = LongArray(resources.size) { resources[it].toLong() },
    capacity = capacity.toLong(),
    presents = presents,
)

internal fun Lowering.assertAllDifferentOpt(expr: AllDifferentOpt) {
    val lifted = expr.terms.map { lift(it) }
    val presentLits = lowerAllBool(expr.presents)
    if (lifted.all { canMaterializeFiniteIntTerm(it) }) {
        // Matching requires distinct coordinates. Aliased positions can still have independent presences.
        val seen = HashSet<Int>()
        val ids = IntArray(lifted.size) { i ->
            val column = materializeIntVar(lifted[i])
            if (seen.add(column)) column else {
                val copy = newIntVar(intDomains[column])
                factors += Linear(intArrayOf(1, -1), intArrayOf(copy, column), LinearOp.EQ, 0)
                copy
            }
        }
        factors += AllDifferentFactor(ids, presents = presentLits)
        return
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
    factors += cumulativeOf(ids, expr.durations, expr.resources, expr.capacity, lowerAllBool(expr.presents))
}

internal fun Lowering.assertDisjunctiveOpt(expr: DisjunctiveExprOpt) {
    val ids = liftToColumns(expr.starts, "disjunctiveOpt")
    factors += CumulativeFactor.unary(
        starts = ids,
        durations = LongArray(expr.durations.size) { expr.durations[it].toLong() },
        presents = lowerAllBool(expr.presents),
    )
}

internal fun Lowering.assertNValueOpt(expr: NValueExprOpt) {
    val xsIds = IntArray(expr.xs.size) { varIdOfLifted(expr.xs[it]) }
    val nId = varIdOfLifted(expr.n)
    factors += NValueFactor(
        n = nId,
        xs = xsIds,
        mode = expr.mode.toFactorMode(),
        presents = lowerAllBool(expr.presents),
    )
}

internal fun NValueMode.toFactorMode(): NValueFactor.Mode = when (this) {
    NValueMode.EQ -> NValueFactor.Mode.Eq
    NValueMode.AT_LEAST -> NValueFactor.Mode.AtLeast
    NValueMode.AT_MOST -> NValueFactor.Mode.AtMost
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
    factors += SortFactor(xs = bareColumns(liftedXs, "sort", "term"), ys = bareColumns(liftedYs, "sort", "term"))
}

internal fun Lowering.assertIncreasing(expr: IncreasingExpr) {
    val ids = bareColumns(expr.xs.map { lift(it) }, "increasing", "term")
    if (ids.size < 2) return
    factors += IncreasingFactor(xs = ids, strict = expr.strict)
}

internal fun Lowering.assertDiffn(expr: DiffnExpr) {
    val liftedX = expr.xs.map { lift(it) }
    val liftedY = expr.ys.map { lift(it) }
    factors += DiffnFactor(
        xs = bareColumns(liftedX, "diffn", "coordinate term"),
        ys = bareColumns(liftedY, "diffn", "coordinate term"),
        widths = LongArray(expr.widths.size) { expr.widths[it].toLong() },
        heights = LongArray(expr.heights.size) { expr.heights[it].toLong() },
    )
}

internal fun Lowering.assertRegular(expr: RegularExpr) {
    factors += RegularFactor(
        seq = liftToColumns(expr.seq, "regular", term = "sequence"),
        numStates = expr.numStates,
        alphabetSize = expr.alphabetSize,
        transitions = expr.transitions.map { it.toLong() }.toLongArray(),
        q0 = expr.q0,
        accepting = expr.accepting.toIntArray(),
    )
}

internal fun Lowering.assertIntCompare(expr: IntCompare) {
    if (lowerSetComparison(expr, reified = false) != null) return
    val (row, op) = comparisonRow(expr)
    when (row) {
        is LinRelation.LongRel -> when (row.vars.size) {
            0 -> if (!constRelationHolds(op, row.bound)) factors.postContradiction(newBoolVar())
            1 -> emitSingleVar(row.vars[0], row.coeffs[0], op, row.bound)
            else -> emitRow(row.coeffs, row.vars, op, row.bound)
        }
        is LinRelation.WideRel -> when {
            row.vars.isNotEmpty() -> factors += Linear(row.vars, row.coeffs, op, row.bound)
            !constRelationHolds(op, row.bound) -> factors.postContradiction(newBoolVar())
        }
    }
}

private fun Lowering.emitRow(coeffs: LongArray, varIds: IntArray, op: LinearOp, bound: Long) {
    if (op == LinearOp.NE) {
        // aux ↔ Σ = bound; assert ¬aux.
        val aux = newBoolVar()
        factors += Linear.reified(Lit.make(aux, true), coeffs, varIds, LinearOp.EQ, bound)
        factors += Clause(intArrayOf(Lit.make(aux, positive = false)))
    } else {
        factors += Linear(coeffs, varIds, op, bound)
    }
}

private fun Lowering.emitSingleVar(varId: Int, coeff: Long, op: LinearOp, bound: Long) {
    // For c ≠ ±1 a Linear factor avoids dividing the bound by c.
    factors += if (coeff == -1L && bound != Long.MIN_VALUE) {
        Linear(longArrayOf(1L), intArrayOf(varId), op.mirrored(), -bound)
    } else {
        Linear(longArrayOf(coeff), intArrayOf(varId), op, bound)
    }
}
