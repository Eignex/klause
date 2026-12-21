package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.util.collections.IntArrayList

internal class PolynomialAffineReduction private constructor(
    val atoms: List<PolynomialAtom>,
    private val fibres: List<AffineFibre>,
    val inconsistent: Boolean,
    val changed: Boolean,
) {
    val eliminatedCount: Int get() = fibres.size

    fun prepareReconstruction(
        assignment: QfNraAssignment,
        arithmetic: PolynomialArithmetic,
        algebraic: AlgebraicArithmetic,
    ): Iterator<Map<Int, AlgebraicReal>?> = arithmetic.execution.iterator(sequence {
        val point = HashMap<Int, AlgebraicReal>()
        for (id in 0 until assignment.realCount) {
            arithmetic.step()
            point[id] = assignment.realValue(id)
        }
        for (fibre in fibres.asReversed()) {
            yield(null)
            arithmetic.step()
            val graph = fibre.point
            if (graph != null) {
                point[fibre.variable] = algebraic.evaluate(graph, point)
                continue
            }
            val lower = endpoint(fibre.lower, point, true, arithmetic, algebraic)
            val upper = endpoint(fibre.upper, point, false, arithmetic, algebraic)
            check(lower != null || upper != null)
            val comparison = if (lower != null && upper != null) algebraic.compare(lower.value, upper.value) else -1
            check(comparison < 0 || (comparison == 0 && !checkNotNull(lower).strict && !checkNotNull(upper).strict))
            point[fibre.variable] = if (comparison == 0) checkNotNull(lower).value
            else algebraic.rational(algebraic.sampleBetween(lower?.value, upper?.value))
        }
        arithmetic.step()
        yield(point)
    }.iterator())

    companion object {
        fun prepare(
            formula: PolynomialFormula,
            region: PolynomialBooleanRegion,
            realCount: Int,
            arithmetic: PolynomialArithmetic,
            onGraph: (() -> Unit)? = null,
        ): Iterator<PolynomialAffineReduction?> = sequence {
            var current = region.atoms.map { (index, truth) ->
                arithmetic.step()
                val atom = formula.atoms[index]
                if (truth) atom else atom.complemented()
            }
            val signChecking = preparePolynomialSignRefutation(current, realCount, arithmetic)
            var signConflict: Boolean? = null
            while (signConflict == null) {
                signConflict = signChecking.next()
                if (signConflict == null) yield(null)
            }
            if (signConflict) {
                arithmetic.step()
                yield(PolynomialAffineReduction(current, emptyList(), true, false))
                return@sequence
            }
            val fibres = ArrayList<AffineFibre>()
            var inconsistent = false
            var normalizeConjunction = true
            var graphChanges = false
            var predicatesChanged = false
            var indexed: IndexedAffineAtoms? = null
            while (true) {
                if (normalizeConjunction) {
                    val preparation = preparePolynomialConjunction(current, arithmetic)
                    var conjunction: PolynomialConjunction? = null
                    while (conjunction == null) {
                        conjunction = preparation.next()
                        if (conjunction == null) yield(null)
                    }
                    inconsistent = conjunction.inconsistent
                    val changed = conjunction.changed
                    predicatesChanged = predicatesChanged || changed
                    current = conjunction.atoms
                    if (inconsistent || (!changed && graphChanges)) break
                    normalizeConjunction = false
                    graphChanges = false
                    indexed = IndexedAffineAtoms(current, realCount, arithmetic)
                    if (indexed.inconsistent) {
                        inconsistent = true
                        break
                    }
                }
                val table = checkNotNull(indexed)
                val graph = table.nextSection()
                if (graph == null) {
                    current = table.compact()
                    indexed = null
                    if (!graphChanges) break
                    normalizeConjunction = true
                    continue
                }
                val ok = substituteIndexed(table, graph.variable, graph.replacement)
                onGraph?.invoke()
                if (!ok) {
                    inconsistent = true
                    break
                }
                arithmetic.step()
                fibres.add(AffineFibre(graph.variable, graph.replacement, emptyList(), emptyList()))
                graphChanges = true
                yield(null)
            }
            if (!inconsistent && indexed != null) current = indexed.compact()
            if (!inconsistent) {
                val deriving = preparePolynomialAffineConsequences(current, arithmetic)
                var consequences: List<PolynomialAtom>? = null
                while (consequences == null) {
                    consequences = deriving.next()
                    if (consequences == null) yield(null)
                }
                if (consequences.isNotEmpty()) {
                    val preparation = preparePolynomialConjunction(consequences + current, arithmetic)
                    var conjunction: PolynomialConjunction? = null
                    while (conjunction == null) {
                        conjunction = preparation.next()
                        if (conjunction == null) yield(null)
                    }
                    current = conjunction.atoms
                    inconsistent = conjunction.inconsistent
                    predicatesChanged = true
                }
            }
            if (!inconsistent) {
                val quadraticChecking = preparePolynomialQuadraticRefutation(current, arithmetic)
                var quadraticConflict: Boolean? = null
                while (quadraticConflict == null) {
                    quadraticConflict = quadraticChecking.next()
                    if (quadraticConflict == null) yield(null)
                }
                inconsistent = quadraticConflict
            }
            if (!inconsistent) {
                val consequenceChecking = preparePolynomialConsequenceRefutation(current, arithmetic)
                var consequenceConflict: Boolean? = null
                while (consequenceConflict == null) {
                    consequenceConflict = consequenceChecking.next()
                    if (consequenceConflict == null) yield(null)
                }
                inconsistent = consequenceConflict
            }
            while (!inconsistent) {
                val variable = affineCoordinate(current, realCount, arithmetic)
                if (variable < 0) break
                val monomial = Monomial.of(mapOf(variable to 1))
                val coordinate = Polynomial.variable(variable)
                val lower = ArrayList<AffineBound>()
                val upper = ArrayList<AffineBound>()
                val next = ArrayList<PolynomialAtom>()
                for (atom in current) {
                    arithmetic.step()
                    val coefficient = atom.polynomial.coefficient(monomial)
                    if (coefficient.isZero) {
                        next.add(atom)
                        continue
                    }
                    val remainder = arithmetic.subtract(atom.polynomial, arithmetic.scale(coordinate, coefficient))
                    val bound = AffineBound(arithmetic.scale(remainder, coefficient.reciprocal().negated()),
                        atom.relation == PolynomialRelation.GT || atom.relation == PolynomialRelation.LT)
                    val increasing = atom.relation == PolynomialRelation.GE || atom.relation == PolynomialRelation.GT
                    if ((coefficient.signum() > 0) == increasing) lower.add(bound) else upper.add(bound)
                }
                // Pairwise bounds characterize the fibre, including strict or coincident endpoints.
                for (a in lower) {
                    for (b in upper) {
                        arithmetic.step()
                        next.add(PolynomialAtom(arithmetic.subtract(b.polynomial, a.polynomial),
                            if (a.strict || b.strict) PolynomialRelation.GT else PolynomialRelation.GE))
                        yield(null)
                    }
                }
                arithmetic.step()
                fibres.add(AffineFibre(variable, null, lower.toList(), upper.toList()))
                current = next
                yield(null)
            }
            arithmetic.step()
            yield(PolynomialAffineReduction(current.toList(), fibres.toList(), inconsistent,
                predicatesChanged || fibres.isNotEmpty()))
        }.iterator()
    }
}

private class IndexedAffineAtoms(
    initial: List<PolynomialAtom>,
    realCount: Int,
    private val arithmetic: PolynomialArithmetic,
) {
    private val atoms = ArrayList<PolynomialAtom?>(initial.size)
    private val byVariable = Array(realCount) { IntArrayList() }
    private val occurrences = IntArray(realCount)
    private val linearEquations = IntArrayList()
    private val isLinearEquation = BooleanArray(initial.size)
    var inconsistent: Boolean = false
        private set

    init {
        for ((slot, atom) in initial.withIndex()) {
            arithmetic.step()
            val polynomial = atom.polynomial
            if (polynomial.isZero) {
                if (!atom.holds(0)) {
                    inconsistent = true
                    break
                }
                atoms.add(null)
                continue
            }
            if (polynomial.variables.isEmpty()) {
                if (!atom.holds(polynomial.coefficient(Monomial.ONE).signum())) {
                    inconsistent = true
                    break
                }
                atoms.add(null)
                continue
            }
            atoms.add(atom)
            for (variable in polynomial.variables) {
                arithmetic.step()
                occurrences[variable]++
                byVariable[variable].add(slot)
            }
            if (atom.relation == PolynomialRelation.EQ && hasLinearPivot(polynomial, arithmetic)) {
                isLinearEquation[slot] = true
                linearEquations.add(slot)
            }
        }
    }

    fun nextSection(): PolynomialEquationalProjection? {
        val equations = ArrayList<Polynomial>(linearEquations.size)
        var write = 0
        for (read in 0 until linearEquations.size) {
            arithmetic.step()
            val slot = linearEquations[read]
            if (!isLinearEquation[slot]) continue
            val atom = atoms[slot] ?: continue
            linearEquations[write++] = slot
            equations.add(atom.polynomial)
        }
        linearEquations.truncateTo(write)
        return equationalSection(equations, { occurrences[it] }, arithmetic)
    }

    fun affectedSlots(variable: Int): IntArrayList = byVariable[variable]

    fun substituteSlot(
        slot: Int,
        variable: Int,
        replacement: Polynomial,
        cache: HashMap<Polynomial, Polynomial>,
    ): SlotSubstitution {
        val atom = atoms[slot] ?: return SlotSubstitution.SKIPPED
        val oldPoly = atom.polynomial
        if (variable !in oldPoly.variables) return SlotSubstitution.SKIPPED
        val newPoly = cache[oldPoly] ?: arithmetic.substitute(oldPoly, variable, replacement).also {
            cache[oldPoly] = it
        }
        for (oldVar in oldPoly.variables) {
            arithmetic.step()
            occurrences[oldVar]--
        }
        if (newPoly.isZero) {
            atoms[slot] = null
            isLinearEquation[slot] = false
            if (!atom.holds(0)) {
                inconsistent = true
                return SlotSubstitution.INCONSISTENT
            }
            return SlotSubstitution.UPDATED
        }
        if (newPoly.variables.isEmpty()) {
            atoms[slot] = null
            isLinearEquation[slot] = false
            if (!atom.holds(newPoly.coefficient(Monomial.ONE).signum())) {
                inconsistent = true
                return SlotSubstitution.INCONSISTENT
            }
            return SlotSubstitution.UPDATED
        }
        atoms[slot] = PolynomialAtom(newPoly, atom.relation)
        for (newVar in newPoly.variables) {
            arithmetic.step()
            occurrences[newVar]++
            if (newVar !in oldPoly.variables) byVariable[newVar].add(slot)
        }
        if (atom.relation == PolynomialRelation.EQ) {
            val pivotable = hasLinearPivot(newPoly, arithmetic)
            if (pivotable && !isLinearEquation[slot]) {
                isLinearEquation[slot] = true
                linearEquations.add(slot)
            } else if (!pivotable) {
                isLinearEquation[slot] = false
            }
        }
        return SlotSubstitution.UPDATED
    }

    fun clearVariable(variable: Int) {
        byVariable[variable].truncateTo(0)
    }

    fun compact(): List<PolynomialAtom> {
        val result = ArrayList<PolynomialAtom>(atoms.size)
        for (atom in atoms) {
            arithmetic.step()
            if (atom != null) result.add(atom)
        }
        return result
    }
}

private enum class SlotSubstitution { SKIPPED, UPDATED, INCONSISTENT }

private suspend fun SequenceScope<PolynomialAffineReduction?>.substituteIndexed(
    table: IndexedAffineAtoms,
    variable: Int,
    replacement: Polynomial,
): Boolean {
    val affected = table.affectedSlots(variable)
    val cache = HashMap<Polynomial, Polynomial>()
    for (i in 0 until affected.size) {
        when (table.substituteSlot(affected[i], variable, replacement, cache)) {
            SlotSubstitution.SKIPPED -> Unit
            SlotSubstitution.UPDATED -> yield(null)
            SlotSubstitution.INCONSISTENT -> return false
        }
    }
    table.clearVariable(variable)
    return true
}

private class AffineBound(val polynomial: Polynomial, val strict: Boolean)
private class AffineFibre(
    val variable: Int,
    val point: Polynomial?,
    val lower: List<AffineBound>,
    val upper: List<AffineBound>,
)
private class AffineEndpoint(val value: AlgebraicReal, val strict: Boolean)

private fun endpoint(
    bounds: List<AffineBound>,
    point: Map<Int, AlgebraicReal>,
    lower: Boolean,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
): AffineEndpoint? {
    var result: AffineEndpoint? = null
    for (bound in bounds) {
        arithmetic.step()
        val value = algebraic.evaluate(bound.polynomial, point)
        val previous = result
        if (previous == null) {
            result = AffineEndpoint(value, bound.strict)
            continue
        }
        val comparison = algebraic.compare(value, previous.value)
        if (if (lower) comparison > 0 else comparison < 0) result = AffineEndpoint(value, bound.strict)
        else if (comparison == 0) result = AffineEndpoint(previous.value, previous.strict || bound.strict)
    }
    return result
}

private fun affineCoordinate(atoms: List<PolynomialAtom>, realCount: Int, arithmetic: PolynomialArithmetic): Int {
    val blocked = BooleanArray(realCount) {
        arithmetic.step()
        false
    }
    val lower = IntArray(realCount) {
        arithmetic.step()
        0
    }
    val upper = IntArray(realCount) {
        arithmetic.step()
        0
    }
    for (atom in atoms) {
        arithmetic.step()
        val inequality = atom.relation != PolynomialRelation.EQ && atom.relation != PolynomialRelation.NE
        val increasing = atom.relation == PolynomialRelation.GE || atom.relation == PolynomialRelation.GT
        for (term in atom.polynomial.terms) {
            arithmetic.step()
            val variables = term.monomial.variables
            val affine = inequality && variables.size == 1 && term.monomial.exponent(variables.single()) == 1
            for (variable in variables) {
                arithmetic.step()
                if (!affine) blocked[variable] = true
                else if ((term.coefficient.signum() > 0) == increasing) lower[variable]++ else upper[variable]++
            }
        }
    }
    var best = -1
    var bestPairs = Long.MAX_VALUE
    var bestOccurrences = -1
    for (variable in 0 until realCount) {
        arithmetic.step()
        val occurrences = lower[variable].toLong() + upper[variable]
        val pairs = lower[variable].toLong() * upper[variable]
        // Larger affine projections retain their original constraints for CAD.
        if (blocked[variable] || occurrences == 0L || pairs > occurrences) continue
        if (pairs < bestPairs || (pairs == bestPairs && occurrences > bestOccurrences)) {
            best = variable
            bestPairs = pairs
            bestOccurrences = occurrences.toInt()
        }
    }
    return best
}
