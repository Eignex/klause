package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.theory.qfnra.PolynomialSigns.NEGATIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.NONZERO_SIGNS
import com.eignex.klause.theory.qfnra.PolynomialSigns.POSITIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.ZERO_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.negateSigns
import com.eignex.klause.theory.qfnra.PolynomialSigns.relationSigns
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

// Bounded cross-node store of unconditionally unsatisfiable conjunctions of polynomial atoms over the store's
// integer coordinates. Each stored clause [a_1, ..., a_k] certifies that no point in R^n (with integer values on
// [integerCoordinates]) satisfies all a_i simultaneously, so its negation is sound at every B&B node.
internal class PolynomialLearnedClauseStore(
    val integerCoordinates: Set<Int> = emptySet(),
    private val maxClauses: Int = MAX_SHARED_THEORY_CLAUSES,
    private val maxWidth: Int = MAX_SHARED_THEORY_CLAUSE_WIDTH,
) {
    private val clauses = ArrayList<List<PolynomialAtom>>()
    private val seen = HashSet<Set<PolynomialAtom>>()

    val size: Int get() = clauses.size
    var importedClauses: Long = 0L
        private set
    var rootRefutations: Long = 0L
        private set

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    fun record(
        atoms: List<PolynomialAtom>,
        fixed: Map<Int, BigFraction>,
        arithmetic: PolynomialArithmetic,
    ) {
        if (clauses.size >= maxClauses || atoms.isEmpty()) return
        try {
            val collected = LinkedHashSet<PolynomialAtom>(atoms.size)
            val extraFixed = if (fixed.isEmpty()) null else LinkedHashSet<Int>()
            for (i in atoms.indices) {
                arithmetic.step()
                val atom = atoms[i]
                if (atom.polynomial.variables.isEmpty()) {
                    if (!atom.constantTruth()) return
                    continue
                }
                if (extraFixed != null) {
                    for (v in atom.polynomial.variables) {
                        arithmetic.step()
                        if (v in fixed) extraFixed.add(v)
                    }
                }
                collected.add(canonicalAtom(atom, arithmetic))
                if (collected.size > maxWidth) return
            }
            if (extraFixed != null && extraFixed.isNotEmpty()) {
                for (v in extraFixed) {
                    arithmetic.step()
                    val eq = PolynomialAtom(
                        arithmetic.subtract(Polynomial.variable(v), Polynomial.constant(fixed.getValue(v))),
                        PolynomialRelation.EQ,
                    )
                    collected.add(canonicalAtom(eq, arithmetic))
                    if (collected.size > maxWidth) return
                }
            }
            if (collected.isEmpty() || !seen.add(collected)) return
            clauses.add(collected.toList())
        } catch (_: PolynomialResourceLimit) {
            return
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    fun importInto(
        nodes: List<FormulaNode>,
        atoms: List<PolynomialAtom>,
        fixed: Map<Int, BigFraction>,
        condition: PolynomialCondition,
        state: PolynomialBooleanPropagation,
        arithmetic: PolynomialArithmetic,
        eliminatedVariables: Set<Int> = emptySet(),
        substituteForward: ((Polynomial) -> Polynomial)? = null,
    ): Boolean {
        if (clauses.isEmpty()) return true
        val atomToFalseLit = HashMap<PolynomialAtom, Int>(atoms.size * 2)
        for (nodeIdx in nodes.indices) {
            arithmetic.step()
            val node = nodes[nodeIdx] as? FormulaNode.Atom ?: continue
            val atom = atoms[node.atom]
            if (atom.polynomial.variables.isEmpty()) continue
            val canon = canonicalAtom(atom, arithmetic)
            if (canon !in atomToFalseLit) {
                atomToFalseLit[canon] = PolynomialBooleanPropagation.lit(nodeIdx, PolynomialFormula.FALSE)
                atomToFalseLit[canon.complemented()] =
                    PolynomialBooleanPropagation.lit(nodeIdx, PolynomialFormula.TRUE)
            }
        }
        val useForward = substituteForward != null && eliminatedVariables.isNotEmpty()
        val polyCache = if (fixed.isEmpty() && !useForward) null else HashMap<Polynomial, Polynomial>()
        val lits = IntArrayList(maxWidth)
        for (cIdx in clauses.indices) {
            arithmetic.step()
            val clause = clauses[cIdx]
            lits.clear()
            var satisfied = false
            var applicable = true
            for (aIdx in clause.indices) {
                arithmetic.step()
                val raw = clause[aIdx]
                val needsRewrite = polyCache != null && (
                    hasAnyFixed(raw.polynomial, fixed, arithmetic) ||
                        (useForward && hasAnyVar(raw.polynomial, eliminatedVariables, arithmetic))
                    )
                val specialized = if (needsRewrite) {
                    val rewritten = try {
                        rewritePoly(
                            raw.polynomial, fixed, eliminatedVariables, substituteForward, polyCache, arithmetic,
                        )
                    } catch (_: PolynomialResourceLimit) {
                        applicable = false
                        break
                    }
                    PolynomialAtom(rewritten, raw.relation)
                } else {
                    raw
                }
                if (specialized.polynomial.variables.isEmpty()) {
                    if (specialized.constantTruth()) continue
                    satisfied = true
                    break
                }
                val implied = impliedByCondition(specialized, condition, arithmetic)
                if (implied != null) {
                    if (implied) continue
                    satisfied = true
                    break
                }
                val lookup = if (specialized === raw) {
                    raw
                } else {
                    try {
                        canonicalAtom(specialized, arithmetic)
                    } catch (_: PolynomialResourceLimit) {
                        applicable = false
                        break
                    }
                }
                val lit = atomToFalseLit[lookup]
                if (lit == null) {
                    applicable = false
                    break
                }
                lits.add(lit)
            }
            if (satisfied || !applicable) continue
            if (lits.size == 0) {
                rootRefutations++
                return false
            }
            importedClauses++
            if (!state.addInitialClause(lits.toIntArray())) {
                rootRefutations++
                return false
            }
        }
        return true
    }

    fun clear() {
        clauses.clear()
        seen.clear()
    }
}

private fun hasAnyFixed(
    polynomial: Polynomial,
    fixed: Map<Int, BigFraction>,
    arithmetic: PolynomialArithmetic,
): Boolean {
    for (v in polynomial.variables) {
        arithmetic.step()
        if (v in fixed) return true
    }
    return false
}

private fun hasAnyVar(
    polynomial: Polynomial,
    variables: Set<Int>,
    arithmetic: PolynomialArithmetic,
): Boolean {
    for (v in polynomial.variables) {
        arithmetic.step()
        if (v in variables) return true
    }
    return false
}

@Suppress("LongParameterList")
private fun rewritePoly(
    polynomial: Polynomial,
    fixed: Map<Int, BigFraction>,
    eliminatedVariables: Set<Int>,
    substituteForward: ((Polynomial) -> Polynomial)?,
    cache: HashMap<Polynomial, Polynomial>,
    arithmetic: PolynomialArithmetic,
): Polynomial {
    cache[polynomial]?.let { return it }
    var current = polynomial
    if (substituteForward != null && eliminatedVariables.isNotEmpty() &&
        hasAnyVar(current, eliminatedVariables, arithmetic)
    ) {
        current = substituteForward(current)
    }
    if (fixed.isNotEmpty()) {
        for (v in current.variables) {
            arithmetic.step()
            val value = fixed[v] ?: continue
            current = arithmetic.substitute(current, v, Polynomial.constant(value))
        }
    }
    cache[polynomial] = current
    return current
}

@Suppress("ReturnCount")
private fun canonicalAtom(atom: PolynomialAtom, arithmetic: PolynomialArithmetic): PolynomialAtom {
    val terms = atom.polynomial.terms
    if (terms.isEmpty() || terms.singleOrNull()?.monomial == Monomial.ONE) return atom
    val lead = terms.first().coefficient
    if (lead == BigFraction.ONE) return atom
    val scaled = arithmetic.scale(atom.polynomial, lead.reciprocal())
    if (lead.signum() > 0) return PolynomialAtom(scaled, atom.relation)
    val flipped = relationForSigns(negateSigns(relationSigns(atom.relation)))
    return PolynomialAtom(scaled, flipped)
}

private fun relationForSigns(signs: Int): PolynomialRelation = when (signs) {
    ZERO_SIGN -> PolynomialRelation.EQ
    NONZERO_SIGNS -> PolynomialRelation.NE
    NEGATIVE_SIGN -> PolynomialRelation.LT
    NEGATIVE_SIGN or ZERO_SIGN -> PolynomialRelation.LE
    POSITIVE_SIGN -> PolynomialRelation.GT
    POSITIVE_SIGN or ZERO_SIGN -> PolynomialRelation.GE
    else -> error("unexpected canonical relation sign mask $signs")
}

@Suppress("CyclomaticComplexMethod", "ReturnCount")
private fun impliedByCondition(
    atom: PolynomialAtom,
    condition: PolynomialCondition,
    arithmetic: PolynomialArithmetic,
): Boolean? {
    if (condition.lower.isEmpty() && condition.upper.isEmpty()) return null
    val vars = atom.polynomial.variables
    if (vars.size != 1) return null
    val v = vars[0]
    val lo = condition.lower[v]
    val hi = condition.upper[v]
    if (lo == null && hi == null) return null
    if (atom.polynomial.degree(v) != 1) return null
    var linearCoeff = BigFraction.ZERO
    var constCoeff = BigFraction.ZERO
    for (term in atom.polynomial.terms) {
        arithmetic.step()
        if (term.monomial.exponent(v) == 1) linearCoeff = term.coefficient else constCoeff = term.coefficient
    }
    if (linearCoeff.isZero) return null
    val bound = constCoeff.negated() * linearCoeff.reciprocal()
    val rel = if (linearCoeff.signum() > 0) {
        atom.relation
    } else {
        relationForSigns(negateSigns(relationSigns(atom.relation)))
    }
    return when (rel) {
        PolynomialRelation.GE -> when {
            lo != null && lo >= bound -> true
            hi != null && hi < bound -> false
            else -> null
        }
        PolynomialRelation.GT -> when {
            lo != null && lo > bound -> true
            hi != null && hi <= bound -> false
            else -> null
        }
        PolynomialRelation.LE -> when {
            hi != null && hi <= bound -> true
            lo != null && lo > bound -> false
            else -> null
        }
        PolynomialRelation.LT -> when {
            hi != null && hi < bound -> true
            lo != null && lo >= bound -> false
            else -> null
        }
        PolynomialRelation.EQ -> when {
            lo != null && hi != null && lo == bound && hi == bound -> true
            (lo != null && lo > bound) || (hi != null && hi < bound) -> false
            else -> null
        }
        PolynomialRelation.NE -> when {
            (lo != null && lo > bound) || (hi != null && hi < bound) -> true
            lo != null && hi != null && lo == bound && hi == bound -> false
            else -> null
        }
    }
}
