package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.formats.xcsp3.Compiler.Builder.Companion.BOOL_FNS
import com.eignex.klause.formats.xcsp3.Compiler.Builder.Companion.REL
import com.eignex.klause.formats.xcsp3.Compiler.Builder.RelParts
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.complemented
import com.eignex.klause.ir.mirrored
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.LinRelation
import com.eignex.klause.lowering.constProduct
import com.eignex.klause.lowering.constRelationHolds
import com.eignex.klause.lowering.intCombDiff
import com.eignex.klause.lowering.intVariableTerm
import com.eignex.klause.lowering.isConstant
import com.eignex.klause.lowering.linearDomain
import com.eignex.klause.lowering.namedComparison
import com.eignex.klause.lowering.postEquivalence
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.scaleByConst
import com.eignex.klause.lowering.scaleIntComb
import com.eignex.klause.lowering.sumIntCombs
import com.eignex.klause.lowering.trueLit
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinIff
import com.eignex.klause.lowering.tseitinOr
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun Compiler.Builder.sum(e: XmlElement) {
    // Terms may be plain variables or expressions (e.g. `ne(x,0)` counting occurrences);
    // each expression is reified/linearized into an int var carrying its value.
    val termTokens = listNames(requireNotNull(e.child("list")).textContent)
    val termVars = IntArray(termTokens.size) { termVar(termTokens[it], shareIndicators = true) }
    if (termVars.isEmpty()) throw UnsupportedXcsp3Exception("sum: empty <list>")
    val condText = requireNotNull(e.child("condition")).textContent.trim()
    val targetName = equalityTargetName(condText)
    val coeffsText = e.child("coeffs")?.textContent
    val constCoeffs = if (coeffsText == null) IntArray(termVars.size) { 1 } else parseInts(coeffsText)
    if (constCoeffs != null) {
        require(constCoeffs.size == termVars.size) { "sum: <coeffs> length != term count" }
        val cyclic = targetName != null && termTokens.any { tokenReadsVariable(it, targetName) }
        postCondition(constCoeffs, termVars, condText, allowDefined = !cyclic)
        return
    }
    // A variable coefficient is multiplied by its matching term before the condition reads the sum.
    val coeffTokens = listNames(requireNotNull(coeffsText))
    val coeffVars = IntArray(coeffTokens.size) { termVar(coeffTokens[it]) }
    require(coeffVars.size == termVars.size) { "sum: <coeffs> length != term count" }
    val cyclic = targetName != null &&
        (termTokens.any { tokenReadsVariable(it, targetName) } ||
            coeffTokens.any { tokenReadsVariable(it, targetName) })
    val products = termVars.indices.map { i ->
        productTerm(intVariableTerm(coeffVars[i]), intVariableTerm(termVars[i]))
    }
    if (products.all { it is IntComb.Narrow }) {
        val columns = products.map { (it as IntComb.Narrow).lin.coeffs.keys.single() }.toIntArray()
        postCondition(IntArray(columns.size) { 1 }, columns, condText, allowDefined = !cyclic)
    } else {
        postTermCondition(sumIntCombs(products), condText, allowDefined = !cyclic)
    }
}

internal fun equalityTargetName(condText: String): String? {
    val (opTok, rhs) = splitCondition(condText)
    return if (opTok == "eq" && rhs.toLongOrNull() == null) rhs else null
}

private fun Compiler.Builder.tokenReadsVariable(tok: String, name: String): Boolean {
    if (tok == name) return true
    if (tok in varIds) return false
    return readsVariable(FExpr.parse(tok), name)
}

// With `shareIndicators`, a unit equality reads the shared eqValue01 indicator of its pair; callers that keep
// positions distinct (`allDifferent`, `circuit`, channels) leave it off.
internal fun Compiler.Builder.termVar(tok: String, shareIndicators: Boolean = false): Int {
    varIds[tok]?.let { return it }
    val node = FExpr.parse(tok)
    return when {
        node is FExpr.Ref -> ref(node.name)

        node is FExpr.Num -> constVar(node.value.toLong())

        node is FExpr.Call && node.fn == "eq" && node.args.size > 2 ->
            // n-ary eq as a sum term: reify the all-equal conjunction to a 0/1 int.
            litTo01(reifyRel(node))

        node is FExpr.Call && node.fn in REL -> {
            val r = relationParts(node)
            val constant = r.constantOutcome()
            if (constant != null) {
                val v = if (constant) 1L else 0L
                newAuxVar(v, v)
            } else {
                val shared = if (shareIndicators) unitEquality(r) else null
                if (shared != null) eqValue01(shared.first, shared.second) else litTo01(reifyRelationFactor(r))
            }
        }

        else -> {
            val lin = linear(node)
            val narrow = (lin as? IntComb.Narrow)?.lin
            if (narrow != null && narrow.coeffs.isEmpty()) {
                newAuxVar(narrow.constant, narrow.constant)
            } else {
                materializeVar(lin)
            }
        }
    }
}

internal fun Compiler.Builder.sumCondition(text: String): Triple<LinearOp, Long, Int?> {
    val (opTok, rhs) = splitCondition(text)
    val (op, delta) = namedComparison(opTok) ?: throw UnsupportedXcsp3Exception("condition op '$opTok'")
    val k = rhs.toIntOrNull()
    return if (k != null) Triple(op, k.toLong() + delta, null) else Triple(op, delta.toLong(), ref(rhs))
}

internal fun Compiler.Builder.postCondition(
    coeffs: IntArray,
    vars: IntArray,
    condText: String,
    allowDefined: Boolean = true,
) {
    val (opTok, operand) = splitCondition(condText)
    if (opTok == "in" || opTok == "notin") {
        val term = IntComb.Narrow(LinComb(linMap(coeffs, vars), 0L))
        postSetCondition(term, operand, negated = opTok == "notin")
        return
    }
    val (op, k, rhsVar) = sumCondition(condText)
    if (rhsVar == null) {
        factors.add(Linear(LongArray(coeffs.size) { coeffs[it].toLong() }, vars, op, k))
    } else {
        factors.add(Linear(LongArray(coeffs.size + 1) { if (it < coeffs.size) coeffs[it].toLong() else -1L },
            vars + rhsVar, op, k))
        // Orienting a bare equality could pick a decision var as the output, so the definition is recorded here.
        if (op == LinearOp.EQ && allowDefined && rhsVar !in vars) definedVars.add(rhsVar)
    }
}

private fun Compiler.Builder.postTermCondition(term: IntComb, text: String, allowDefined: Boolean = true) {
    val (operator, rhs) = splitCondition(text)
    if (operator == "in" || operator == "notin") {
        postSetCondition(term, rhs, negated = operator == "notin")
        return
    }
    val (op, bound, rhsVar) = sumCondition(text)
    if (rhsVar == null) {
        postTermBound(term, op, bound)
    } else {
        postRel(RelParts(intCombDiff(term, intVariableTerm(rhsVar), bound), op))
        if (op == LinearOp.EQ && allowDefined && !term.containsVar(rhsVar)) definedVars.add(rhsVar)
    }
}

private fun IntComb.containsVar(varId: Int): Boolean = when (this) {
    is IntComb.Narrow -> (lin.coeffs[varId] ?: 0L) != 0L
    is IntComb.Wide -> lin.coeffs[varId]?.let { it.signum() != 0 } ?: false
}

private fun termBound(term: IntComb, op: LinearOp, bound: Long): RelParts =
    RelParts(intCombDiff(term, IntComb.Narrow(LinComb(emptyMap(), bound)), 0L), op)

private fun Compiler.Builder.postTermBound(term: IntComb, op: LinearOp, bound: Long) {
    postRel(termBound(term, op, bound))
}

private fun Compiler.Builder.postSetCondition(term: IntComb, operand: String, negated: Boolean) {
    val intervals = when {
        operand.startsWith("{") && operand.endsWith("}") ->
            normalizeSetIntervals(parseSetIntervals(operand.substring(1, operand.lastIndex)))

        ".." in operand -> listOf(parseSetInterval(operand))
        else -> throw UnsupportedXcsp3Exception("invalid set condition operand '$operand'")
    }
    if (intervals.isEmpty()) {
        if (!negated) postFalse()
        return
    }
    if (!negated && intervals.size == 1) {
        val interval = intervals.single()
        if (interval.first == interval.last) {
            postTermBound(term, LinearOp.EQ, interval.first.toLong())
        } else {
            postTermBound(term, LinearOp.GE, interval.first.toLong())
            postTermBound(term, LinearOp.LE, interval.last.toLong())
        }
        return
    }
    val members = setMemberLiterals(term, intervals)
    if (negated) {
        for (member in members) factors.add(Clause(intArrayOf(Lit.negate(member))))
    } else {
        factors.add(Clause(members.toIntArray()))
    }
}

private fun Compiler.Builder.setMemberLiterals(term: IntComb, intervals: List<IntRange>): List<Int> {
    if (intervals.isEmpty()) return emptyList()
    val domain = linearDomain(term, domains)
    val subject = if (domain == null) term else intVariableTerm(materializeVar(term, domain))
    return intervals.map { interval ->
        val lo = interval.first.toLong()
        val hi = interval.last.toLong()
        if (lo == hi) {
            reifyRelationFactor(termBound(subject, LinearOp.EQ, lo))
        } else {
            val lower = reifyRelationFactor(termBound(subject, LinearOp.GE, lo))
            val upper = reifyRelationFactor(termBound(subject, LinearOp.LE, hi))
            tseitinAnd(listOf(lower, upper))
        }
    }
}

internal fun Compiler.Builder.linMap(coeffs: IntArray, vars: IntArray): Map<Int, Long> {
    val m = HashMap<Int, Long>()
    for (i in vars.indices) m[vars[i]] = (m[vars[i]] ?: 0L) + coeffs[i]
    return m
}

internal fun Compiler.Builder.intension(expr: String) = intension(FExpr.parse(expr))

internal fun Compiler.Builder.intension(node: FExpr) {
    if (node is FExpr.Call && node.fn == "ne" && node.args.size == 2 &&
        (postDistanceDisequality(node.args[0], node.args[1]) ||
            postDistanceDisequality(node.args[1], node.args[0]))
    ) return
    if (node is FExpr.Call && node.fn == "eq" && node.args.size == 2) {
        // A direct Product keeps its declared output in the maintained definition cone.
        (directProduct(node.args[0], node.args[1]) ?: directProduct(node.args[1], node.args[0]))
            ?.let {
                factors.add(it)
                return
            }
        if (postDeclaredExtreme(node.args[0], node.args[1]) ||
            postDeclaredExtreme(node.args[1], node.args[0])
        ) return
    }
    if (node is FExpr.Call && node.fn == "xor") {
        factors.add(Xor(IntArray(node.args.size) { compileBool(node.args[it]) }, targetParity = 1))
        return
    }
    if (node is FExpr.Call && node.fn == "iff" && node.args.size > 2) {
        val first = compileBool(node.args.first())
        for (i in 1 until node.args.size) postEquivalence(first, compileBool(node.args[i]))
        return
    }
    // n-ary eq posts its consecutive pairwise equalities as top-level factors rather than reifying them.
    if (node is FExpr.Call && node.fn == "eq" && node.args.size > 2) {
        forEachEquality(node.args) { postRel(it) }
        return
    }
    if (node is FExpr.Call && node.fn in REL && node.args.size == 2) {
        if (node.fn == "eq") {
            val output = definedEqualityOutput(node.args[0], node.args[1])
                ?: definedEqualityOutput(node.args[1], node.args[0])
            if (output != null) definedVars.add(ref(output.name))
        }
        postRel(relationParts(node))
    } else {
        // A disjunction of single-variable comparisons lowers directly to a ComparisonClause, avoiding a reifying
        // indicator and reified row per comparison.
        if (!postComparisonClause(node)) factors.add(Clause(intArrayOf(compileBool(node))))
    }
}

// A distance unequal to a nonnegative constant excludes the two signed differences
// directly (one at zero), without an auxiliary absolute-value result.
private fun Compiler.Builder.postDistanceDisequality(distance: FExpr, constant: FExpr): Boolean {
    if (distance !is FExpr.Call || constant !is FExpr.Num) return false
    val operands = when {
        distance.fn == "dist" && distance.args.size == 2 -> distance.args
        distance.fn == "abs" && distance.args.size == 1 -> {
            val difference = distance.args[0] as? FExpr.Call ?: return false
            if (difference.fn != "sub" || difference.args.size != 2) return false
            difference.args
        }
        else -> return false
    }
    val arguments = operands.map { linear(it) }
    if (constant.value < 0) return true
    val difference = sumIntCombs(arguments, negateTail = true)
    val bound = constant.value.toLong()
    postTermBound(difference, LinearOp.NE, bound)
    if (bound > 0L) postTermBound(scaleIntComb(difference, -1L), LinearOp.NE, bound)
    return true
}

private fun Compiler.Builder.unitEquality(r: RelParts): Pair<Int, Long>? {
    val rel = r.rel as? LinRelation.LongRel ?: return null
    if (r.op != LinearOp.EQ || rel.vars.size != 1) return null
    return when (rel.coeffs[0]) {
        1L -> rel.vars[0] to rel.bound
        -1L -> if (rel.bound == Long.MIN_VALUE) null else rel.vars[0] to -rel.bound
        else -> null
    }
}

// Whether a relation without variables holds, or null when it has some.
internal fun RelParts.constantOutcome(): Boolean? = when (rel) {
    is LinRelation.LongRel -> if (rel.vars.isEmpty()) constRelationHolds(op, rel.bound) else null
    is LinRelation.WideRel -> if (rel.vars.isEmpty()) constRelationHolds(op, rel.bound) else null
}

private fun Compiler.Builder.reifyRelationFactor(r: RelParts): Int = when (val rel = r.rel) {
    is LinRelation.LongRel -> reifyLinear(rel.coeffs, rel.vars, r.op, rel.bound)
    is LinRelation.WideRel -> reifyLinear(rel.coeffs, rel.vars, r.op, rel.bound)
}

private fun Compiler.Builder.postComparisonClause(node: FExpr): Boolean {
    val comparisons = ClauseComparisons()
    if (!collectClauseLiterals(node, negated = false, comparisons)) return false
    if (comparisons.satisfied) return true
    val vars = comparisons.vars
    val ops = comparisons.ops
    val bounds = comparisons.bounds
    when {
        vars.size >= 2 -> factors.add(ComparisonClause(vars.toIntArray(), ops.toTypedArray(), bounds.toLongArray()))
        !comparisons.hasConstant -> return false
        vars.size == 1 -> factors.add(Linear(longArrayOf(1L), vars.toIntArray(), ops.single(), bounds.single()))
        else -> postFalse()
    }
    return true
}

private fun Compiler.Builder.collectClauseLiterals(
    node: FExpr,
    negated: Boolean,
    comparisons: ClauseComparisons,
): Boolean {
    if (node !is FExpr.Call) return false
    when (node.fn) {
        "not" -> return node.args.size == 1 && collectClauseLiterals(node.args[0], !negated, comparisons)

        // ¬(a ∨ b) is a conjunction, not a clause.
        "or" -> return !negated && node.args.all { collectClauseLiterals(it, false, comparisons) }

        // a ⇒ b ≡ ¬a ∨ b; ¬(a ⇒ b) is a conjunction.
        "imp" ->
            return !negated && node.args.size == 2 &&
                collectClauseLiterals(node.args[0], true, comparisons) &&
                collectClauseLiterals(node.args[1], false, comparisons)

        in REL -> {
            if (node.args.size != 2) return false
            val (op, delta) = namedComparison(node.fn) ?: return false
            // Evaluate purely affine operands so a rejected disjunction never emits speculative factors.
            val lhs = tryPureLinear(node.args[0]) ?: return false
            val rhs = tryPureLinear(node.args[1]) ?: return false
            return comparisons.add(RelParts(intCombDiff(lhs, rhs, delta.toLong()), op), negated)
        }

        else -> return false
    }
}

private fun Compiler.Builder.tryPureLinear(e: FExpr): IntComb? = when (e) {
    is FExpr.Num -> IntComb.Narrow(LinComb(emptyMap(), e.value.toLong()))

    is FExpr.Ref -> varIds[e.name]?.let(::intVariableTerm)

    is FExpr.SetLit -> null

    is FExpr.Call -> when (e.fn) {
        "add" -> tryPureOperands(e.args)?.let { sumIntCombs(it) }

        "sub" -> tryPureOperands(e.args)?.let { sumIntCombs(it, negateTail = true) }

        "neg" -> if (e.args.size == 1) tryPureLinear(e.args[0])?.let { scaleIntComb(it, -1L) } else null

        "mul" -> tryPureOperands(e.args)?.let { parts -> foldProduct(parts) { it.singleOrNull() } }

        else -> null
    }
}

// Constant factors scale the product of the varying ones, which [multiply] forms or declines.
internal inline fun foldProduct(parts: List<IntComb>, multiply: (List<IntComb>) -> IntComb?): IntComb? {
    val varying = parts.filter { !it.isConstant() }
    val scale = constProduct(parts.filter { it.isConstant() })
    return when {
        scale is IntComb.Narrow && scale.lin.constant == 0L -> IntComb.Narrow(LinComb(emptyMap(), 0L))
        varying.isEmpty() -> scale
        else -> multiply(varying)?.let { scaleByConst(it, scale) }
    }
}

private fun Compiler.Builder.tryPureOperands(args: List<FExpr>): List<IntComb>? {
    if (args.isEmpty()) return null
    val parts = ArrayList<IntComb>(args.size)
    for (arg in args) parts.add(tryPureLinear(arg) ?: return null)
    return parts
}

private class ClauseComparisons {
    val vars = IntArrayList()
    val ops = ArrayList<LinearOp>()
    val bounds = ArrayList<Long>()

    var hasConstant = false
        private set
    var satisfied = false
        private set

    fun add(parts: RelParts, negated: Boolean): Boolean {
        val op = parts.op
        when (val relation = parts.rel) {
            is LinRelation.LongRel -> {
                if (relation.vars.size != 1) return false
                val variable = relation.vars[0]
                val bound = relation.bound
                when (relation.coeffs[0]) {
                    1L -> add(variable, op, bound, negated)
                    -1L -> if (bound == Long.MIN_VALUE) {
                        addOutsideRange(op.mirrored(), above = true, negated = negated)
                    } else {
                        add(variable, op.mirrored(), -bound, negated)
                    }
                    else -> return false
                }
            }
            is LinRelation.WideRel -> {
                if (relation.vars.size != 1) return false
                val reverse = when (relation.coeffs[0]) {
                    BIG_ONE -> false
                    -BIG_ONE -> true
                    else -> return false
                }
                val bound = if (reverse) -relation.bound else relation.bound
                val direction = if (reverse) op.mirrored() else op
                if (bound.fitsLong()) add(relation.vars[0], direction, bound.toLongExact(), negated)
                else addOutsideRange(direction, above = bound.signum() > 0, negated = negated)
            }
        }
        return true
    }

    private fun add(variable: Int, op: LinearOp, bound: Long, negated: Boolean) {
        if ((op == LinearOp.LE && bound == Long.MAX_VALUE) || (op == LinearOp.GE && bound == Long.MIN_VALUE)) {
            addConstant(!negated)
            return
        }
        vars.add(variable)
        ops.add(if (negated) op.complemented() else op)
        bounds.add(
            when {
                !negated || op == LinearOp.EQ || op == LinearOp.NE -> bound
                op == LinearOp.LE -> bound + 1L
                else -> bound - 1L
            },
        )
    }

    private fun addOutsideRange(op: LinearOp, above: Boolean, negated: Boolean) {
        val holds = when (op) {
            LinearOp.LE -> above
            LinearOp.GE -> !above
            LinearOp.EQ -> false
            LinearOp.NE -> true
        }
        addConstant(holds != negated)
    }

    private fun addConstant(holds: Boolean) {
        hasConstant = true
        satisfied = satisfied || holds
    }
}

private fun Compiler.Builder.plainVar(e: FExpr): Int? = if (e is FExpr.Ref) ref(e.name) else null

private fun Compiler.Builder.postDeclaredExtreme(output: FExpr, expression: FExpr): Boolean {
    if (output !is FExpr.Ref || expression !is FExpr.Call ||
        (expression.fn != "min" && expression.fn != "max") || expression.args.isEmpty() ||
        readsVariable(expression, output.name)
    ) return false
    val result = ref(output.name)
    val inputs = expression.args.map { materializeVar(linear(it)) }.toIntArray()
    val maximum = expression.fn == "max"
    factors.add(ArrayMinMax(result, inputs, max = maximum))
    definedVars.add(result)
    defineExtreme(result, inputs, maximum)
    return true
}

private fun Compiler.Builder.definedEqualityOutput(candidate: FExpr, other: FExpr): FExpr.Ref? =
    (candidate as? FExpr.Ref)?.takeIf { !readsVariable(other, it.name) }

private fun Compiler.Builder.readsVariable(expression: FExpr, name: String): Boolean = when (expression) {
    is FExpr.Ref -> expression.name == name
    is FExpr.Call -> expression.args.any { readsVariable(it, name) }
    else -> false
}

private fun Compiler.Builder.directProduct(vSide: FExpr, mulSide: FExpr): Product? {
    if (mulSide !is FExpr.Call || mulSide.fn != "mul" || mulSide.args.size != 2) return null
    val v = plainVar(vSide) ?: return null
    val a = plainVar(mulSide.args[0])
    val b = plainVar(mulSide.args[1])
    if (a != null && b != null) return Product(a, b, v)
    val boolean = mulSide.args.indexOfFirst {
        it is FExpr.Call && (it.fn in REL || it.fn in BOOL_FNS || it.fn == "in" || it.fn == "notin")
    }
    if (boolean < 0) return null
    val other = when (val operand = mulSide.args[1 - boolean]) {
        is FExpr.Ref -> ref(operand.name)
        is FExpr.Num -> if (operand.value > 0) constVar(operand.value.toLong()) else return null
        else -> return null
    }
    val channel = litTo01(compileBool(mulSide.args[boolean]))
    return if (boolean == 0) Product(channel, other, v) else Product(other, channel, v)
}

// The format gives a truth value to 0 and 1 only, so any other logical operand is rejected rather than guessed.
internal fun Compiler.Builder.compileBool(e: FExpr): Int = when (e) {
    is FExpr.Num -> when (e.value) {
        0 -> Lit.negate(trueLit())
        1 -> trueLit()
        else -> throw UnsupportedXcsp3Exception("integer ${e.value} used as a logical operand")
    }

    is FExpr.Ref -> {
        val domain = domains[ref(e.name)]
        if (domain.min < 0 || domain.max > 1) {
            throw UnsupportedXcsp3Exception("variable '${e.name}' used as a logical operand outside 0..1")
        }
        reifyRel(FExpr.Call("ge", listOf(e, FExpr.Num(1))))
    }

    is FExpr.SetLit -> throw UnsupportedXcsp3Exception("set literal outside 'in'")

    is FExpr.Call -> when (e.fn) {
        "not" -> Lit.negate(compileBool(e.args[0]))
        "and" -> tseitinAnd(e.args.map { compileBool(it) })
        "or" -> tseitinOr(e.args.map { compileBool(it) })
        "imp" -> tseitinOr(listOf(Lit.negate(compileBool(e.args[0])), compileBool(e.args[1])))

        "iff" -> {
            val first = compileBool(e.args.first())
            val matches = (1 until e.args.size).map { tseitinIff(first, compileBool(e.args[it])) }
            if (matches.size == 1) matches.single() else tseitinAnd(matches)
        }

        "xor" -> {
            val result = Lit.make(newBool(), true)
            val literals = IntArray(e.args.size + 1) { if (it == e.args.size) result else compileBool(e.args[it]) }
            factors.add(Xor(literals, targetParity = 0))
            result
        }

        "in" -> memberLit(e)
        "notin" -> Lit.negate(memberLit(e))
        in REL -> reifyRel(e)
        else -> throw UnsupportedXcsp3Exception("non-boolean intension op '${e.fn}'")
    }
}

private fun Compiler.Builder.memberLit(e: FExpr.Call): Int {
    require(e.args.size == 2) { "${e.fn} expects 2 operands, got ${e.args.size}" }
    val intervals = setIntervals(e.args[1]) ?: throw UnsupportedXcsp3Exception("${e.fn}: right side is not a set")
    val members = setMemberLiterals(linear(e.args[0]), intervals)
    return when (members.size) {
        0 -> Lit.negate(trueLit())
        1 -> members.single()
        else -> tseitinOr(members)
    }
}

// Null for a non-constant set operand, which the caller rejects.
private fun setIntervals(node: FExpr): List<IntRange>? = when {
    node is FExpr.SetLit -> node.intervals
    node is FExpr.Call && node.fn == "set" -> normalizeSetIntervals(node.args.map {
        val value = (it as? FExpr.Num)?.value ?: return null
        value..value
    })

    else -> null
}

// Lowering a middle operand twice duplicates its entire subtree when equalities nest.
private inline fun Compiler.Builder.forEachEquality(args: List<FExpr>, emit: (RelParts) -> Unit) {
    var left = linear(args.first())
    for (i in 1 until args.size) {
        val right = linear(args[i])
        emit(RelParts(intCombDiff(left, right, 0L), LinearOp.EQ))
        left = right
    }
}

internal fun Compiler.Builder.reifyRel(node: FExpr.Call): Int {
    if (node.fn == "eq" && node.args.size > 2) {
        val equalities = ArrayList<Int>(node.args.size - 1)
        forEachEquality(node.args) { equalities.add(reifyRelationFactor(it)) }
        return tseitinAnd(equalities)
    }
    return reifyRelationFactor(relationParts(node))
}

internal fun Compiler.Builder.relationParts(node: FExpr.Call): RelParts {
    val (op, delta) = namedComparison(node.fn) ?: throw UnsupportedXcsp3Exception("relation '${node.fn}'")
    // Only eq is n-ary in XCSP3, and its callers fold it pairwise before reaching here.
    require(node.args.size == 2) { "relation '${node.fn}' expects 2 operands, got ${node.args.size}" }
    return relationParts(node.args[0], node.args[1], op, delta)
}

// Identical variable terms on both sides cancel, leaving the constant relation `0 op bound`.
internal fun Compiler.Builder.relationParts(lhs: FExpr, rhs: FExpr, op: LinearOp, delta: Int): RelParts =
    RelParts(intCombDiff(linear(lhs), linear(rhs), delta.toLong()), op)
