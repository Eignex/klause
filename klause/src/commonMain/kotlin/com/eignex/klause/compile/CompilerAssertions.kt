package com.eignex.klause.compile

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.Automaton
import com.eignex.klause.lowering.LinRelation
import com.eignex.klause.lowering.addClause
import com.eignex.klause.lowering.assertDisjoint
import com.eignex.klause.lowering.assertSetEquality
import com.eignex.klause.lowering.assertSubset
import com.eignex.klause.lowering.columns
import com.eignex.klause.lowering.linearDomain
import com.eignex.klause.lowering.reifyDisjoint
import com.eignex.klause.lowering.reifyExactRealLinear
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.reifyRealLinear
import com.eignex.klause.lowering.reifySetEquality
import com.eignex.klause.lowering.reifySubset
import com.eignex.klause.lowering.toWide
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
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.times
import com.eignex.klause.factor.circuit.Circuit as CircuitFactor
import com.eignex.klause.factor.global.AllDifferent as AllDifferentFactor
import com.eignex.klause.factor.global.Increasing as IncreasingFactor
import com.eignex.klause.factor.global.Inverse as InverseFactor
import com.eignex.klause.factor.global.NValue as NValueFactor
import com.eignex.klause.factor.global.Sort as SortFactor
import com.eignex.klause.factor.scheduling.Cumulative as CumulativeFactor
import com.eignex.klause.factor.scheduling.Diffn as DiffnFactor

internal fun Lowering.assertExpr(expr: BoolExpr) {
    val literal = when (expr) {
        is And -> {
            if (assertedConjunctions.add(IdentityKey(expr))) {
                for (child in expr.children) assertExpr(child)
            }
            return
        }

        is Not -> {
            val child = expr.child
            if (child is TableConstraint) lowerTable(child.copy(negative = !child.negative), reified = false)
            else lowerToLit(expr)
        }

        is BoolRef, is BoolLiteral, is NominalEq -> lowerToLit(expr)
        else -> lowerBoolean(expr, reified = false)
    }
    if (literal != Lit.NONE) addClause(literal)
}

internal fun Lowering.lowerToLit(expr: BoolExpr): Int = literals.getOrPut(IdentityKey(expr)) {
    lowerBoolean(expr, reified = true).also { check(it != Lit.NONE) }
}

// An assertion can post its factor directly and return Lit.NONE. A nested expression must supply a literal.
private fun Lowering.lowerBoolean(expr: BoolExpr, reified: Boolean): Int {
    when (expr) {
        is BoolRef -> {
            val id = boolVarIdByName[expr.name] ?: error("Unknown Boolean variable '${expr.name}'")
            return Lit.make(id, positive = !expr.negated)
        }

        is BoolLiteral -> return expr.literal

        is NominalEq -> {
            val map = nominalIndicators[expr.name] ?: error("Unknown nominal '${expr.name}'")
            val id = map[expr.label] ?: error("Label '${expr.label}' not in nominal '${expr.name}'")
            return Lit.make(id, positive = true)
        }

        is Not -> return Lit.negate(lowerToLit(expr.child))

        is And -> return tseitinAnd(expr.children)

        is Implies -> {
            if (!reified && assertGuardedUnary(expr)) return Lit.NONE
            val children = listOf(negate(expr.left), expr.right)
            if (reified) return tseitinOr(children)
            assertExpr(Or(children))
        }

        is Iff -> {
            val left = lowerToLit(expr.left)
            val right = lowerToLit(expr.right)
            if (reified) return tseitinIff(left, right)
            addClause(Lit.negate(left), right)
            addClause(Lit.negate(right), left)
        }

        is Or -> {
            val lits = lowerAllBool(expr.children)
            if (reified) return tseitinOr(lits.asList())
            if (lits.isEmpty()) assertFalse() else factors += Clause(lits)
        }

        is AtMost -> return lowerCardinality(lowerAllBool(expr.children), 0L, expr.k.toLong(), reified)
        is AtLeast -> return lowerCardinality(
            lowerAllBool(expr.children), expr.k.toLong(), expr.children.size.toLong(), reified,
        )
        is CardinalityExpr -> return lowerCardinality(
            lowerAllBool(expr.children), expr.min.toLong(), expr.max.toLong(), reified,
        )
        is IntCompare -> return lowerIntCompare(expr, reified)
        is FloatLinearConstraint -> return lowerFloatLinear(expr, reified)
        is TableConstraint -> return lowerTable(expr, reified)
        is SetIn -> return lowerSetIn(expr, reified)
        is SetNominalIn -> return nominalMembership(expr) ?: lowerTruth(false, reified)
        is SetSubsetOf -> return lowerSetRelation(expr.left, expr.right, reified, ::assertSubset, ::reifySubset)
        is SetDisjoint -> return lowerSetRelation(expr.left, expr.right, reified, ::assertDisjoint, ::reifyDisjoint)
        is SetEq -> return lowerSetRelation(expr.left, expr.right, reified, ::assertSetEquality, ::reifySetEquality)

        is PseudoBooleanExpr -> {
            val lits = lowerAllBool(expr.lits)
            val weights = LongArray(expr.weights.size) { expr.weights[it].toLong() }
            val bound = expr.bound.toLong()
            if (reified) return reifyWith { ReifiedPseudoBoolean(it, weights, lits, expr.op, bound) }
            factors += PseudoBoolean(weights, lits, expr.op, bound)
        }

        is XorExpr -> {
            val lits = lowerAllBool(expr.children)
            // aux ↔ xor(children) holds exactly when xor(aux, children) has even parity.
            if (reified) return reifyWith { aux ->
                val all = IntArray(lits.size + 1)
                all[0] = Lit.make(aux, true)
                lits.copyInto(all, destinationOffset = 1)
                Xor(all, targetParity = 0)
            }
            factors += Xor(lits, targetParity = 1)
        }

        is AllDifferent -> {
            val terms = expr.terms.map { lift(it) }
            if (reified) return reifyAllDifferent(terms)
            val ids = distinctColumnIdsOrNull(terms)
            factors += if (ids == null) AllDifferentFactor(distinctOperands(terms)) else AllDifferentFactor(ids)
        }

        is AllDifferentOpt -> if (reified) return reifyAllDifferentOpt(expr) else assertAllDifferentOpt(expr)
        is CircuitExpr -> return lowerCircuit(expr.succ, expr.valueOffset, sub = false, reified = reified)
        is SubcircuitExpr -> return lowerCircuit(expr.succ, expr.valueOffset, sub = true, reified = reified)
        is CumulativeExpr -> return lowerCumulative(
            expr.starts, expr.durations, expr.resources, expr.capacity, null, reified,
        )
        is CumulativeExprOpt -> return lowerCumulative(
            expr.starts, expr.durations, expr.resources, expr.capacity, expr.presents, reified,
        )
        is DisjunctiveExpr -> if (reified) return reifyDisjunctive(expr) else assertDisjunctive(expr)
        is DisjunctiveExprOpt -> if (reified) return reifyDisjunctiveOpt(expr) else assertDisjunctiveOpt(expr)
        is GccExprOpt -> if (reified) return reifyGccOpt(expr) else assertGccOpt(expr)
        is LexExpr -> if (reified) return reifyLex(expr) else assertLex(expr)
        is NValueExprOpt -> return lowerNValueOpt(expr, reified)

        is ContinuousRealEquality -> {
            check(!reified) { "Continuous equality requires a top-level constraint" }
            assertContinuousEquality(expr)
        }

        is SymmetricAllDifferent -> {
            check(!reified) { "symmetric_all_different is a top-level constraint, not reifiable as a sub-expression" }
            assertSymmetricAllDifferent(expr)
        }

        is InverseChannel -> {
            check(!reified) { "inverse is a top-level constraint, not reifiable as a sub-expression" }
            assertInverse(expr)
        }

        is MddExpr -> topLevel(reified, "mdd") { assertMdd(expr) }
        is CostMddExpr -> topLevel(reified, "cost_mdd") { assertCostMdd(expr) }
        is CostRegularExpr -> topLevel(reified, "cost_regular") { assertCostRegular(expr) }
        is SortExpr -> topLevel(reified, "sort") { assertSort(expr) }
        is IncreasingExpr -> topLevel(reified, "increasing") { assertIncreasing(expr) }
        is DiffnExpr -> topLevel(reified, "diffn") { assertDiffn(expr) }
        is RegularExpr -> topLevel(reified, "regular") { assertRegular(expr) }
        is NValueExpr -> topLevel(reified, "nValue") { assertNValue(expr) }
        is VariableCumulativeExpr -> topLevel(reified, "cumulativeVars") { assertVariableCumulative(expr) }
        is FactorConstraint -> topLevel(reified, "factor") { assertFactorConstraint(expr) }
    }
    return Lit.NONE
}

private inline fun topLevel(reified: Boolean, name: String, post: () -> Unit) {
    check(!reified) { "$name: reified context not supported (use at top-level)" }
    post()
}

internal fun Lowering.lowerTruth(holds: Boolean, reified: Boolean): Int {
    if (reified) return if (holds) trueLit() else falseLit()
    if (!holds) assertFalse()
    return Lit.NONE
}

internal fun Lowering.lowerExpanded(expr: BoolExpr, reified: Boolean): Int {
    if (reified) return lowerToLit(expr)
    assertExpr(expr)
    return Lit.NONE
}

private fun Lowering.lowerFactor(factor: Factor, reified: Boolean): Int {
    if (reified) return reifyWith { Reified(it, factor) }
    factors += factor
    return Lit.NONE
}

private fun Lowering.lowerTable(t: TableConstraint, reified: Boolean): Int {
    if (t.tuples.isEmpty()) return lowerTruth(t.negative, reified)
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
        return lowerTruth(matched != t.negative, reified)
    }
    // Keep the comparison decomposition when any term reads an open integer (Table/ConflictTable have no
    // enforcing theory encoder) or is an affine expression whose bounds leave 64 bits.
    for (k in 0 until varPos.size) {
        if (!canMaterializeFiniteIntTerm(lifted[varPos[k]])) {
            return lowerExpanded(expandTableLifted(lifted, t.tuples, t.negative), reified)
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
        return lowerExpanded(expandTableLifted(lifted, t.tuples, t.negative), reified)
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
    if (flat.isEmpty()) return lowerTruth(t.negative, reified)
    val table = if (t.negative) ConflictTable(xs, flat.toLongArray()) else Table(xs, flat.toLongArray())
    return lowerFactor(table, reified)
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

internal fun Lowering.lowerCardinality(lits: IntArray, min: Long, max: Long, reified: Boolean): Int {
    val lo = maxOf(0L, min)
    val hi = minOf(lits.size.toLong(), max)
    if (lo > hi) return lowerTruth(false, reified)
    if (lo == 0L && hi == lits.size.toLong()) return lowerTruth(true, reified)
    if (reified) return reifyWith { ReifiedCardinality(it, lits, lo.toInt(), hi.toInt()) }
    factors += Cardinality(lits, lo.toInt(), hi.toInt())
    return Lit.NONE
}

private fun Lowering.lowerFloatLinear(constraint: FloatLinearConstraint, reified: Boolean): Int {
    val variables = IntArray(constraint.varNames.size) { realVarIdByName.getValue(constraint.varNames[it]) }
    val (operation, strict) = linearComparison(constraint.op)
    if (constraint.exactCoeffs != null || constraint.exactBound != null) {
        val exactCoeffs = exactFloatCoeffs(constraint)
        val exactBound = exactFloatBound(constraint)
        if (reified) return reifyExactRealLinear(exactCoeffs, variables, operation, exactBound, strict)
        if (variables.isEmpty() || exactCoeffs.all { it.isZero }) {
            return lowerTruth(operation.holds(BigFraction.ZERO.compareTo(exactBound), strict), reified)
        }
        val refs = IntArray(variables.size) { Term.ofRealVar(variables[it]) }
        factors += Linear.exact(refs, exactCoeffs, operation, exactBound, strict)
    } else {
        val coeffs = constraint.coeffs.copyOf()
        if (reified) return reifyRealLinear(coeffs, variables, operation, constraint.bound, strict)
        factors += Linear(emptyIntArray(), emptyDoubleArray(), variables, coeffs, operation, constraint.bound, strict)
    }
    return Lit.NONE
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

private fun Lowering.assertSymmetricAllDifferent(expr: SymmetricAllDifferent) {
    val ids = IntArray(expr.terms.size) { varIdOfLifted(expr.terms[it]) }
    factors += InverseFactor(ids, ids, fOffset = expr.indexOffset, gOffset = expr.indexOffset)
}

private fun Lowering.assertInverse(expr: InverseChannel) {
    val f = IntArray(expr.f.size) { varIdOfLifted(expr.f[it]) }
    val g = IntArray(expr.g.size) { varIdOfLifted(expr.g[it]) }
    factors += InverseFactor(f, g, fOffset = expr.fOffset, gOffset = expr.gOffset)
}

private fun Lowering.lowerCircuit(succ: List<IntExpr>, valueOffset: Int, sub: Boolean, reified: Boolean): Int {
    val n = succ.size
    val sources = if (reified) {
        val ids = IntArray(n) { varIdOfLifted(succ[it]) }
        // Two nodes sharing a successor never lie on one cycle.
        if (ids.toHashSet().size != n) return falseLit()
        ids
    } else {
        val lifted = succ.map { lift(it) }
        requireNotNull(columnIdsOrNull(lifted)) {
            "${if (sub) "subcircuit" else "circuit"}: every successor term must be a bare " +
                "variable reference (no arithmetic). Got ${lifted.map { it::class.simpleName }}."
        }
    }
    val ids = if (valueOffset == 0) sources else IntArray(n) { i ->
        // An out-of-range successor falsifies a reified circuit without refuting the model.
        val source = sources[i]
        val domain = if (reified) {
            val original = intDomains[source]
            val offset = valueOffset.toLong()
            IntDomain(subExact(original.min, offset), subExact(original.max, offset))
        } else {
            IntDomain(0L, (n - 1).toLong())
        }
        shiftedColumn(source, valueOffset, domain)
    }
    return lowerFactor(CircuitFactor(succ = ids, subcircuit = sub), reified)
}

// The auxiliary column `source - valueOffset` over domain.
private fun Lowering.shiftedColumn(source: Int, valueOffset: Int, domain: IntDomain): Int {
    val shifted = newIntVar(domain)
    factors += Linear(intArrayOf(1, -1), intArrayOf(source, shifted), LinearOp.EQ, valueOffset)
    return shifted
}

private fun Lowering.lowerCumulative(
    starts: List<IntExpr>,
    durations: List<Int>,
    resources: List<Int>,
    capacity: Int,
    presents: List<BoolExpr>?,
    reified: Boolean,
): Int {
    val ids = if (reified) {
        IntArray(starts.size) { varIdOfLifted(starts[it]) }
    } else {
        liftToColumns(starts, if (presents == null) "cumulative" else "cumulativeOpt")
    }
    val factor = CumulativeFactor(
        starts = ids,
        durations = LongArray(durations.size) { durations[it].toLong() },
        resources = LongArray(resources.size) { resources[it].toLong() },
        capacity = capacity.toLong(),
        presents = if (presents == null) emptyIntArray() else lowerAllBool(presents),
    )
    return lowerFactor(factor, reified)
}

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

internal fun Lowering.assertDisjunctiveOpt(expr: DisjunctiveExprOpt) {
    val ids = liftToColumns(expr.starts, "disjunctiveOpt")
    factors += CumulativeFactor.unary(
        starts = ids,
        durations = LongArray(expr.durations.size) { expr.durations[it].toLong() },
        presents = lowerAllBool(expr.presents),
    )
}

private fun Lowering.lowerNValueOpt(expr: NValueExprOpt, reified: Boolean): Int {
    val xsIds = IntArray(expr.xs.size) { varIdOfLifted(expr.xs[it]) }
    val nId = varIdOfLifted(expr.n)
    val factor = NValueFactor(
        n = nId,
        xs = xsIds,
        mode = expr.mode.toFactorMode(),
        presents = lowerAllBool(expr.presents),
    )
    return lowerFactor(factor, reified)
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
    val automaton = Automaton.ofTable(
        numStates = expr.numStates,
        alphabetSize = expr.alphabetSize,
        table = LongArray(expr.transitions.size) { expr.transitions[it].toLong() },
        initial = expr.q0,
        accepting = expr.accepting.toIntArray(),
    )
    factors += automaton.toMdd(liftToColumns(expr.seq, "regular", term = "sequence"))
}

internal fun Lowering.lowerIntCompare(expr: IntCompare, reified: Boolean): Int {
    lowerSetComparison(expr, reified)?.let { return it }
    val row = comparisonRow(expr)
    if (reified && row is LinRelation.WideRel) return reifyLinear(row)
    row.constantOutcome()?.let { return lowerTruth(it, reified) }
    if (row is LinRelation.LongRel) {
        if (row.vars.size == 1) {
            if (reified) return reifySingleVar(row.vars[0], row.coeffs[0], row.op, row.bound)
            emitSingleVar(row.vars[0], row.coeffs[0], row.op, row.bound)
            return Lit.NONE
        }
        if (reified || row.op == LinearOp.NE) return reifyRow(row.coeffs, row.vars, row.op, row.bound)
    }
    factors += row.factor()
    return Lit.NONE
}

private fun Lowering.emitSingleVar(varId: Int, coeff: Long, op: LinearOp, bound: Long) {
    // For c ≠ ±1 a Linear factor avoids dividing the bound by c.
    factors += if (coeff == -1L && bound != Long.MIN_VALUE) {
        Linear(longArrayOf(1L), intArrayOf(varId), op.mirrored(), -bound)
    } else {
        Linear(longArrayOf(coeff), intArrayOf(varId), op, bound)
    }
}
