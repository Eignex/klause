package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

private val CORE_MODULI = intArrayOf(2, 3, 4, 5, 7, 8, 9, 16)
private val EXTRA_MODULI = intArrayOf(11, 13, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61)
private val MAX_MODULUS = bigIntOf(61)

private class CongruenceBudgetExceeded : RuntimeException()

private data class CanonicalExpression(val terms: List<Pair<Monomial, BigInt>>)

private class IntEquation(val constant: BigInt, val terms: List<Pair<Monomial, BigInt>>)

private class IntRangeConstraint(
    val terms: List<Pair<Monomial, BigInt>>,
    val lower: BigInt,
    val upper: BigInt,
)

private class ModTerm(val vars: IntArray, val exps: IntArray, val coeff: Int)

private class ModConstraint(
    val terms: List<ModTerm>,
    val allowedMask: Long,
    val activeVars: IntArray,
)

private class CongruenceState(
    private val arithmetic: PolynomialArithmetic,
    private val workLimit: Long,
) {
    var steps: Long = 0L
        private set

    fun step() {
        if (steps >= workLimit) throw CongruenceBudgetExceeded()
        arithmetic.step()
        steps++
    }

    fun checkBits(value: BigInt): Boolean = value.magnitudeBitLength() <= CONGRUENCE_MAX_BITS

    fun gcdChecked(a: BigInt, b: BigInt): BigInt {
        step()
        return a.gcd(b)
    }

    fun lcmChecked(a: BigInt, b: BigInt): BigInt? {
        step()
        val g = a.gcd(b)
        val q = a / g
        if (q.magnitudeBitLength().toLong() + b.magnitudeBitLength() > CONGRUENCE_MAX_BITS) return null
        val product = q * b
        return if (checkBits(product)) product else null
    }
}

// Exact modular and GCD refutation for mandatory pure-integer polynomial atoms under `condition`.
// Returns true only when no integer point can satisfy the atoms and `condition`.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun refuteIntegerCongruences(
    atoms: List<PolynomialAtom>,
    integerCoordinates: Set<Int>,
    condition: PolynomialCondition,
    arithmetic: PolynomialArithmetic,
    workLimit: Long = CONGRUENCE_MAX_WORK,
): Boolean {
    if (atoms.isEmpty() || integerCoordinates.isEmpty() || workLimit <= 0L) return false
    val state = CongruenceState(arithmetic, workLimit)
    return try {
        val equations = ArrayList<IntEquation>()
        val bounds = LinkedHashMap<CanonicalExpression, Pair<BigInt?, BigInt?>>()
        var totalTerms = 0
        for (atom in atoms) {
            state.step()
            if (atom.relation == PolynomialRelation.NE) continue
            if (!isPureInteger(atom.polynomial, integerCoordinates, state)) continue
            val termCount = atom.polynomial.termCount
            if (termCount > CONGRUENCE_MAX_TERMS - totalTerms) continue
            val cleared = clearDenominators(atom.polynomial, state) ?: continue
            val (constant, nonConst) = cleared
            if (nonConst.isEmpty()) {
                val violated = when (atom.relation) {
                    PolynomialRelation.EQ -> !constant.isZero()
                    PolynomialRelation.GE -> constant.signum() < 0
                    PolynomialRelation.GT -> constant.signum() <= 0
                    PolynomialRelation.LE -> constant.signum() > 0
                    PolynomialRelation.LT -> constant.signum() >= 0
                    PolynomialRelation.NE -> false
                }
                if (violated) {
                    arithmetic.step()
                    return true
                }
                continue
            }
            var content = BIG_ZERO
            for ((_, coeff) in nonConst) {
                content = state.gcdChecked(content, coeff.abs())
            }
            if (atom.relation == PolynomialRelation.EQ) {
                if (content > BIG_ONE && !constant.remainderOf(content).isZero()) {
                    arithmetic.step()
                    return true
                }
                if (equations.size < CONGRUENCE_MAX_EQUATIONS) {
                    val dividedConstant = if (content > BIG_ONE) constant / content else constant
                    val dividedTerms = if (content > BIG_ONE) {
                        nonConst.map { (m, c) ->
                            state.step()
                            m to (c / content)
                        }
                    } else nonConst
                    equations.add(IntEquation(dividedConstant, dividedTerms))
                    totalTerms += dividedTerms.size
                }
                continue
            }
            // Canonicalize `constant + s * content * Q rel 0` with leading term of Q positive.
            val leadSign = nonConst.last().second.signum()
            val canonicalTerms = nonConst.map { (m, c) ->
                state.step()
                val scaled = if (content > BIG_ONE) c / content else c
                m to if (leadSign < 0) -scaled else scaled
            }
            val key = CanonicalExpression(canonicalTerms)
            val prev = bounds[key]
            var lo = prev?.first
            var hi = prev?.second
            val flipped = leadSign < 0
            val rhs = if (flipped) constant else -constant
            val effectiveRel = if (!flipped) atom.relation else when (atom.relation) {
                PolynomialRelation.GE -> PolynomialRelation.LE
                PolynomialRelation.GT -> PolynomialRelation.LT
                PolynomialRelation.LE -> PolynomialRelation.GE
                PolynomialRelation.LT -> PolynomialRelation.GT
                PolynomialRelation.EQ, PolynomialRelation.NE -> atom.relation
            }
            when (effectiveRel) {
                PolynomialRelation.GE -> {
                    val bound = BigFraction.of(rhs, content).ceilInteger()
                    if (lo == null || bound > lo) lo = bound
                }
                PolynomialRelation.GT -> {
                    val bound = BigFraction.of(rhs + BIG_ONE, content).ceilInteger()
                    if (lo == null || bound > lo) lo = bound
                }
                PolynomialRelation.LE -> {
                    val bound = BigFraction.of(rhs, content).floorInteger()
                    if (hi == null || bound < hi) hi = bound
                }
                PolynomialRelation.LT -> {
                    val bound = BigFraction.of(rhs - BIG_ONE, content).floorInteger()
                    if (hi == null || bound < hi) hi = bound
                }
                else -> Unit
            }
            if (lo != null && hi != null && lo > hi) {
                arithmetic.step()
                return true
            }
            bounds[key] = lo to hi
        }
        val ranges = ArrayList<IntRangeConstraint>()
        for ((expr, pair) in bounds) {
            state.step()
            val (lo, hi) = pair
            if (lo != null && hi != null) {
                if (lo > hi) {
                    arithmetic.step()
                    return true
                }
                if (lo == hi) {
                    if (equations.size < CONGRUENCE_MAX_EQUATIONS &&
                        expr.terms.size <= CONGRUENCE_MAX_TERMS - totalTerms
                    ) {
                        equations.add(IntEquation(-lo, expr.terms))
                        totalTerms += expr.terms.size
                    }
                } else if (hi - lo < MAX_MODULUS &&
                    ranges.size + equations.size < CONGRUENCE_MAX_EQUATIONS &&
                    expr.terms.size <= CONGRUENCE_MAX_TERMS - totalTerms
                ) {
                    ranges.add(IntRangeConstraint(expr.terms, lo, hi))
                    totalTerms += expr.terms.size
                }
            }
        }
        if (equations.isEmpty() && ranges.isEmpty()) return false
        refuteModularSystem(equations, ranges, condition, state, arithmetic)
    } catch (_: CongruenceBudgetExceeded) {
        false
    }
}

// Replaces globally impossible pure-integer equality/disequality atoms in `formula` under `condition`
// with constant false/true atoms. Returns `formula` unchanged when nothing is simplified or budget is exceeded.
@Suppress("ReturnCount")
internal fun simplifyFormulaCongruences(
    formula: PolynomialFormula,
    integerCoordinates: Set<Int>,
    condition: PolynomialCondition,
    arithmetic: PolynomialArithmetic,
    workLimit: Long = CONGRUENCE_MAX_WORK,
): PolynomialFormula {
    if (formula.atoms.isEmpty() || integerCoordinates.isEmpty() ||
        formula.atoms.size > CONGRUENCE_MAX_EQUATIONS || workLimit <= 0L
    ) return formula
    val state = CongruenceState(arithmetic, workLimit)
    return try {
        var changed = false
        val replacements = ArrayList<PolynomialAtom>(formula.atoms.size)
        for (atom in formula.atoms) {
            state.step()
            val canCheck = (atom.relation == PolynomialRelation.EQ || atom.relation == PolynomialRelation.NE) &&
                atom.polynomial.termCount <= CONGRUENCE_MAX_TERMS &&
                isPureInteger(atom.polynomial, integerCoordinates, state)
            if (canCheck && refuteSinglePolynomialZero(atom.polynomial, condition, state, arithmetic)) {
                changed = true
                val constantRelation = if (atom.relation == PolynomialRelation.EQ) {
                    PolynomialRelation.EQ
                } else {
                    PolynomialRelation.NE
                }
                replacements.add(PolynomialAtom(Polynomial.ONE, constantRelation))
            } else {
                replacements.add(atom)
            }
        }
        if (changed) formula.withAtoms(replacements, arithmetic) else formula
    } catch (_: CongruenceBudgetExceeded) {
        formula
    }
}

private fun refuteSinglePolynomialZero(
    polynomial: Polynomial,
    condition: PolynomialCondition,
    state: CongruenceState,
    arithmetic: PolynomialArithmetic,
): Boolean {
    val cleared = clearDenominators(polynomial, state) ?: return false
    val (constant, nonConst) = cleared
    if (nonConst.isEmpty()) {
        if (!constant.isZero()) {
            arithmetic.step()
            return true
        }
        return false
    }
    var content = BIG_ZERO
    for ((_, coeff) in nonConst) {
        content = state.gcdChecked(content, coeff.abs())
    }
    if (content > BIG_ONE && !constant.remainderOf(content).isZero()) {
        arithmetic.step()
        return true
    }
    val dividedConstant = if (content > BIG_ONE) constant / content else constant
    val dividedTerms = if (content > BIG_ONE) {
        nonConst.map { (m, c) ->
            state.step()
            m to (c / content)
        }
    } else nonConst
    return refuteModularSystem(
        listOf(IntEquation(dividedConstant, dividedTerms)), emptyList(), condition, state, arithmetic,
    )
}

private fun isPureInteger(
    polynomial: Polynomial,
    integerCoordinates: Set<Int>,
    state: CongruenceState,
): Boolean {
    for (variable in polynomial.variables) {
        state.step()
        if (variable !in integerCoordinates) return false
    }
    return true
}

private fun clearDenominators(
    polynomial: Polynomial,
    state: CongruenceState,
): Pair<BigInt, List<Pair<Monomial, BigInt>>>? {
    val terms = polynomial.terms
    var lcm = BIG_ONE
    for (term in terms) {
        state.step()
        if (!state.checkBits(term.coefficient.num) || !state.checkBits(term.coefficient.den)) return null
        if (term.coefficient.den != BIG_ONE) {
            lcm = state.lcmChecked(lcm, term.coefficient.den) ?: return null
        }
    }
    var constant = BIG_ZERO
    val nonConst = ArrayList<Pair<Monomial, BigInt>>(terms.size)
    for (term in terms) {
        state.step()
        val scale = if (lcm == term.coefficient.den) BIG_ONE else lcm / term.coefficient.den
        if (term.coefficient.num.magnitudeBitLength().toLong() + scale.magnitudeBitLength() > CONGRUENCE_MAX_BITS) {
            return null
        }
        val coeff = term.coefficient.num * scale
        if (!state.checkBits(coeff)) return null
        if (term.monomial == Monomial.ONE) {
            constant = coeff
        } else if (!coeff.isZero()) {
            nonConst.add(term.monomial to coeff)
        }
    }
    return constant to nonConst
}

private fun collectModuli(
    equations: List<IntEquation>,
    ranges: List<IntRangeConstraint>,
    state: CongruenceState,
): IntArray {
    val selected = IntArrayList(CORE_MODULI.size + 4)
    for (m in CORE_MODULI) selected.add(m)
    val extraAdded = BooleanArray(EXTRA_MODULI.size)
    fun scanTerms(terms: List<Pair<Monomial, BigInt>>) {
        for ((_, coeff) in terms) {
            state.step()
            val mag = coeff.abs()
            if (mag <= BIG_ONE) continue
            for (i in EXTRA_MODULI.indices) {
                if (extraAdded[i]) continue
                state.step()
                val m = EXTRA_MODULI[i]
                if (mag.remainderOf(bigIntOf(m)).isZero()) {
                    extraAdded[i] = true
                    selected.add(m)
                }
            }
        }
    }
    for (eq in equations) scanTerms(eq.terms)
    for (range in ranges) scanTerms(range.terms)
    return IntArray(selected.size) { selected[it] }
}

private fun refuteModularSystem(
    equations: List<IntEquation>,
    ranges: List<IntRangeConstraint>,
    condition: PolynomialCondition,
    state: CongruenceState,
    arithmetic: PolynomialArithmetic,
): Boolean {
    val moduli = collectModuli(equations, ranges, state)
    for (m in moduli) {
        state.step()
        if (refuteModulo(equations, ranges, condition, m, state)) {
            arithmetic.step()
            return true
        }
    }
    return false
}

private fun modInt(value: BigInt, m: Int, bigM: BigInt): Int {
    val r = value.remainderOf(bigM).toLong().toInt() % m
    return if (r < 0) r + m else r
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun refuteModulo(
    equations: List<IntEquation>,
    ranges: List<IntRangeConstraint>,
    condition: PolynomialCondition,
    m: Int,
    state: CongruenceState,
): Boolean {
    val bigM = bigIntOf(m)
    val allMask = (1L shl m) - 1L
    val varToLocal = HashMap<Int, Int>()
    val localToVar = IntArrayList()
    fun localVar(coord: Int): Int = varToLocal.getOrPut(coord) {
        localToVar.add(coord)
        localToVar.size - 1
    }

    val constraints = ArrayList<ModConstraint>(equations.size + ranges.size)
    for (eq in equations) {
        state.step()
        val cMod = modInt(eq.constant, m, bigM)
        val modTerms = ArrayList<ModTerm>(eq.terms.size)
        val eqVars = LinkedHashSet<Int>()
        for ((monomial, coeff) in eq.terms) {
            state.step()
            val coeffMod = modInt(coeff, m, bigM)
            if (coeffMod == 0) continue
            val vars = IntArray(monomial.variableCount)
            val exps = IntArray(monomial.variableCount)
            for (k in 0 until monomial.variableCount) {
                val lv = localVar(monomial.variableAt(k))
                vars[k] = lv
                exps[k] = monomial.degreeAt(k)
                eqVars.add(lv)
            }
            modTerms.add(ModTerm(vars, exps, coeffMod))
        }
        val target = if (cMod == 0) 0 else m - cMod
        if (modTerms.isEmpty()) {
            if (target != 0) return true
            continue
        }
        constraints.add(ModConstraint(modTerms, 1L shl target, eqVars.toIntArray()))
    }
    for (range in ranges) {
        state.step()
        val width = range.upper - range.lower
        if (width >= bigM) continue
        val widthInt = width.toLongExact().toInt()
        val startMod = modInt(range.lower, m, bigM)
        var allowed = 0L
        for (offset in 0..widthInt) {
            allowed = allowed or (1L shl ((startMod + offset) % m))
        }
        if (allowed == allMask) continue
        val modTerms = ArrayList<ModTerm>(range.terms.size)
        val eqVars = LinkedHashSet<Int>()
        for ((monomial, coeff) in range.terms) {
            state.step()
            val coeffMod = modInt(coeff, m, bigM)
            if (coeffMod == 0) continue
            val vars = IntArray(monomial.variableCount)
            val exps = IntArray(monomial.variableCount)
            for (k in 0 until monomial.variableCount) {
                val lv = localVar(monomial.variableAt(k))
                vars[k] = lv
                exps[k] = monomial.degreeAt(k)
                eqVars.add(lv)
            }
            modTerms.add(ModTerm(vars, exps, coeffMod))
        }
        if (modTerms.isEmpty()) {
            if ((allowed and 1L) == 0L) return true
            continue
        }
        constraints.add(ModConstraint(modTerms, allowed, eqVars.toIntArray()))
    }
    if (constraints.isEmpty()) return false

    val numVars = localToVar.size
    val domains = LongArray(numVars) { allMask }
    for (lv in 0 until numVars) {
        state.step()
        val coord = localToVar[lv]
        val lo = condition.lower[coord]?.ceilInteger()
        val hi = condition.upper[coord]?.floorInteger()
        if (lo != null && hi != null) {
            if (lo > hi) return true
            val span = hi - lo
            if (span < bigM && span.fitsLong()) {
                val start = modInt(lo, m, bigM)
                val count = span.toLongExact().toInt()
                var mask = 0L
                for (offset in 0..count) {
                    mask = mask or (1L shl ((start + offset) % m))
                }
                domains[lv] = mask
                if (mask == 0L) return true
            }
        }
    }

    // Pass A + Pass B1: fixpoint image propagation and small-tuple exact per-constraint filtering.
    var progress = true
    while (progress) {
        progress = false
        for (constraint in constraints) {
            state.step()
            val status = propagateConstraint(constraint, domains, m, allMask, state)
            if (status < 0) return true
            if (status > 0) progress = true
        }
    }

    // Pass B2: connected-component backtracking for coupled multi-equation systems.
    return refuteCoupledComponents(constraints, domains, numVars, m, state)
}

// Returns -1 on conflict, 1 if any variable domain shrank, 0 otherwise.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun propagateConstraint(
    constraint: ModConstraint,
    domains: LongArray,
    m: Int,
    allMask: Long,
    state: CongruenceState,
): Int {
    // 1. Check product of non-fixed variable domain sizes for exact tuple filtering (handles aliasing!).
    var tupleProduct = 1L
    var unfixedCount = 0
    for (v in constraint.activeVars) {
        val sz = domains[v].countOneBits()
        if (sz == 0) return -1
        if (sz > 1) {
            unfixedCount++
            if (tupleProduct <= CONGRUENCE_EQUATION_TUPLES) {
                tupleProduct *= sz.toLong()
            }
        }
    }
    if (tupleProduct <= CONGRUENCE_EQUATION_TUPLES) {
        val support = LongArray(constraint.activeVars.size)
        val assignment = IntArray(constraint.activeVars.size)
        val unfixedIndices = IntArray(unfixedCount)
        var uWrite = 0
        for (i in constraint.activeVars.indices) {
            val v = constraint.activeVars[i]
            val mask = domains[v]
            if (mask.countOneBits() == 1) {
                assignment[i] = mask.countTrailingZeroBits()
            } else {
                unfixedIndices[uWrite++] = i
            }
        }
        val foundAny = enumerateConstraintSupport(
            constraint, domains, assignment, unfixedIndices, 0, support, m, state,
        )
        if (!foundAny) return -1
        var shrunk = 0
        for (i in constraint.activeVars.indices) {
            val v = constraint.activeVars[i]
            val narrowed = domains[v] and support[i]
            if (narrowed == 0L) return -1
            if (narrowed != domains[v]) {
                domains[v] = narrowed
                shrunk = 1
            }
        }
        return shrunk
    }

    // 2. Compositional image check (linear in terms; sound overapproximation for any arity).
    val termImages = LongArray(constraint.terms.size)
    var totalImage = 1L
    for (tIdx in constraint.terms.indices) {
        state.step()
        val img = termImage(constraint.terms[tIdx], domains, m, allMask, state)
        termImages[tIdx] = img
        totalImage = addMask(totalImage, img, m, allMask)
    }
    if ((totalImage and constraint.allowedMask) == 0L) return -1

    // 3. Single-occurrence univariate-term arc-consistency filtering (`c * v^e + rest in allowedMask`).
    var shrunk = 0
    for (v in constraint.activeVars) {
        if (domains[v].countOneBits() <= 1) continue
        var soleTerm = -1
        var occurrences = 0
        for (tIdx in constraint.terms.indices) {
            val term = constraint.terms[tIdx]
            for (tv in term.vars) {
                if (tv == v) {
                    occurrences++
                    soleTerm = tIdx
                    break
                }
            }
            if (occurrences > 1) break
        }
        if (occurrences != 1) continue
        val term = constraint.terms[soleTerm]
        if (term.vars.size != 1) continue
        var restImage = 1L
        for (tIdx in constraint.terms.indices) {
            if (tIdx == soleTerm) continue
            state.step()
            restImage = addMask(restImage, termImages[tIdx], m, allMask)
            if (restImage == allMask) break
        }
        if (restImage == allMask) continue
        val coeff = term.coeff
        val exp = term.exps[0]
        var nextMask = 0L
        var bits = domains[v]
        while (bits != 0L) {
            state.step()
            val r = bits.countTrailingZeroBits()
            bits = bits and (bits - 1L)
            val termVal = (coeff * modPow(r, exp, m)) % m
            val shifted = rotateMask(restImage, termVal, m, allMask)
            if ((shifted and constraint.allowedMask) != 0L) {
                nextMask = nextMask or (1L shl r)
            }
        }
        if (nextMask == 0L) return -1
        if (nextMask != domains[v]) {
            domains[v] = nextMask
            shrunk = 1
        }
    }
    return shrunk
}

@Suppress("LongParameterList")
private fun enumerateConstraintSupport(
    constraint: ModConstraint,
    domains: LongArray,
    assignment: IntArray,
    unfixedIndices: IntArray,
    pos: Int,
    support: LongArray,
    m: Int,
    state: CongruenceState,
): Boolean {
    if (pos == unfixedIndices.size) {
        state.step()
        val value = evalLocalConstraint(constraint, assignment, m)
        if ((constraint.allowedMask and (1L shl value)) != 0L) {
            for (i in assignment.indices) {
                support[i] = support[i] or (1L shl assignment[i])
            }
            return true
        }
        return false
    }
    val idx = unfixedIndices[pos]
    var bits = domains[constraint.activeVars[idx]]
    var any = false
    while (bits != 0L) {
        val r = bits.countTrailingZeroBits()
        bits = bits and (bits - 1L)
        assignment[idx] = r
        if (enumerateConstraintSupport(constraint, domains, assignment, unfixedIndices, pos + 1, support, m, state)) {
            any = true
        }
    }
    return any
}

private fun evalLocalConstraint(constraint: ModConstraint, localValues: IntArray, m: Int): Int {
    // Map local index by linear lookup (activeVars is tiny when tuple product <= 256).
    var sum = 0
    for (term in constraint.terms) {
        var prod = term.coeff
        for (k in term.vars.indices) {
            val v = term.vars[k]
            var vVal = 0
            for (i in constraint.activeVars.indices) {
                if (constraint.activeVars[i] == v) {
                    vVal = localValues[i]
                    break
                }
            }
            prod = (prod * modPow(vVal, term.exps[k], m)) % m
            if (prod == 0) break
        }
        sum = (sum + prod) % m
    }
    return sum
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun refuteCoupledComponents(
    constraints: List<ModConstraint>,
    domains: LongArray,
    numVars: Int,
    m: Int,
    state: CongruenceState,
): Boolean {
    if (constraints.size <= 1) return false
    val varConstraints = Array(numVars) { IntArrayList() }
    for (cIdx in constraints.indices) {
        for (v in constraints[cIdx].activeVars) {
            state.step()
            varConstraints[v].add(cIdx)
        }
    }
    val visitedVar = BooleanArray(numVars)
    val visitedCon = BooleanArray(constraints.size)
    val queue = IntArrayDeque()
    val assigned = IntArray(numVars) { -1 }
    for (v in 0 until numVars) {
        if (domains[v].countOneBits() == 1) {
            assigned[v] = domains[v].countTrailingZeroBits()
        }
    }
    for (start in 0 until numVars) {
        if (visitedVar[start] || assigned[start] >= 0) continue
        val compVars = IntArrayList()
        val compCons = IntArrayList()
        visitedVar[start] = true
        queue.addLast(start)
        while (queue.isNotEmpty()) {
            state.step()
            val v = queue.removeFirst()
            compVars.add(v)
            val adj = varConstraints[v]
            for (i in 0 until adj.size) {
                val cIdx = adj[i]
                if (visitedCon[cIdx]) continue
                visitedCon[cIdx] = true
                compCons.add(cIdx)
                for (u in constraints[cIdx].activeVars) {
                    if (!visitedVar[u] && assigned[u] < 0) {
                        visitedVar[u] = true
                        queue.addLast(u)
                    }
                }
            }
        }
        if (compCons.size <= 1) continue
        val compVarArr = IntArray(compVars.size) { compVars[it] }
        val compConArr = Array(compCons.size) { constraints[compCons[it]] }
        val remainingUnassigned = IntArray(compConArr.size) { c ->
            var count = 0
            for (v in compConArr[c].activeVars) {
                if (assigned[v] < 0) count++
            }
            count
        }
        val varToCompCons = HashMap<Int, IntArrayList>(compVarArr.size * 2)
        for (c in compConArr.indices) {
            for (v in compConArr[c].activeVars) {
                if (assigned[v] < 0) {
                    varToCompCons.getOrPut(v) { IntArrayList() }.add(c)
                }
            }
        }
        var searchNodes = 0L
        var hitCap = false
        fun backtrack(depth: Int): Boolean {
            if (depth == compVarArr.size) return true
            if (searchNodes >= CONGRUENCE_SEARCH_NODES) {
                hitCap = true
                return false
            }
            searchNodes++
            state.step()
            // MRV: pick unassigned variable in component with smallest domain.
            var bestVar = -1
            var bestSize = Int.MAX_VALUE
            for (v in compVarArr) {
                if (assigned[v] >= 0) continue
                val sz = domains[v].countOneBits()
                if (sz < bestSize) {
                    bestSize = sz
                    bestVar = v
                }
            }
            val touched = varToCompCons[bestVar]
            var bits = domains[bestVar]
            while (bits != 0L) {
                val r = bits.countTrailingZeroBits()
                bits = bits and (bits - 1L)
                assigned[bestVar] = r
                var ok = true
                if (touched != null) {
                    for (i in 0 until touched.size) {
                        val c = touched[i]
                        remainingUnassigned[c]--
                        if (remainingUnassigned[c] == 0 && ok) {
                            if (!checkAssignedConstraint(compConArr[c], assigned, m)) {
                                ok = false
                            }
                        }
                    }
                }
                if (ok && backtrack(depth + 1)) {
                    if (touched != null) {
                        for (i in 0 until touched.size) remainingUnassigned[touched[i]]++
                    }
                    assigned[bestVar] = -1
                    return true
                }
                if (touched != null) {
                    for (i in 0 until touched.size) remainingUnassigned[touched[i]]++
                }
                assigned[bestVar] = -1
                if (hitCap) return false
            }
            return false
        }
        val sat = backtrack(0)
        if (!sat && !hitCap) return true
    }
    return false
}

private fun checkAssignedConstraint(constraint: ModConstraint, assigned: IntArray, m: Int): Boolean {
    var sum = 0
    for (term in constraint.terms) {
        var prod = term.coeff
        for (k in term.vars.indices) {
            prod = (prod * modPow(assigned[term.vars[k]], term.exps[k], m)) % m
            if (prod == 0) break
        }
        sum = (sum + prod) % m
    }
    return (constraint.allowedMask and (1L shl sum)) != 0L
}

private fun termImage(
    term: ModTerm,
    domains: LongArray,
    m: Int,
    allMask: Long,
    state: CongruenceState,
): Long {
    var image = 1L shl term.coeff
    for (k in term.vars.indices) {
        val factorMask = powerMask(domains[term.vars[k]], term.exps[k], m, state)
        image = mulMask(image, factorMask, m, state)
        if (image == 1L) return 1L
        if (image == allMask && k + 1 == term.vars.size) return allMask
    }
    return image
}

private fun powerMask(domain: Long, exp: Int, m: Int, state: CongruenceState): Long {
    var result = 0L
    var bits = domain
    while (bits != 0L) {
        state.step()
        val r = bits.countTrailingZeroBits()
        bits = bits and (bits - 1L)
        result = result or (1L shl modPow(r, exp, m))
    }
    return result
}

private fun rotateMask(mask: Long, shift: Int, m: Int, allMask: Long): Long =
    if (shift == 0) mask else ((mask shl shift) or (mask ushr (m - shift))) and allMask

private fun addMask(left: Long, right: Long, m: Int, allMask: Long): Long {
    if (left == allMask || right == allMask) return allMask
    var result = 0L
    var bits = left
    while (bits != 0L) {
        val i = bits.countTrailingZeroBits()
        bits = bits and (bits - 1L)
        result = result or rotateMask(right, i, m, allMask)
        if (result == allMask) return allMask
    }
    return result
}

private fun mulMask(left: Long, right: Long, m: Int, state: CongruenceState): Long {
    var result = 0L
    var aBits = left
    while (aBits != 0L) {
        val a = aBits.countTrailingZeroBits()
        aBits = aBits and (aBits - 1L)
        var bBits = right
        while (bBits != 0L) {
            state.step()
            val b = bBits.countTrailingZeroBits()
            bBits = bBits and (bBits - 1L)
            result = result or (1L shl ((a * b) % m))
        }
    }
    return result
}

private fun modPow(base: Int, exp: Int, m: Int): Int {
    var result = 1
    var b = base % m
    var e = exp
    while (e > 0) {
        if ((e and 1) != 0) result = (result * b) % m
        e = e ushr 1
        if (e > 0) b = (b * b) % m
    }
    return result
}
