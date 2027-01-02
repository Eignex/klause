package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.work.awaitResult

internal class PolynomialAffineReduction private constructor(
    val atoms: List<PolynomialAtom>,
    private val fibres: List<AffineFibre>,
    val inconsistent: Boolean,
    val changed: Boolean,
    val atomSources: List<IntArray> = emptyList(),
    val conflictCore: IntArray? = null,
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
            else sampleInFeasibleInterval(
                lower = lower?.value,
                lowerClosed = lower != null && !lower.strict,
                upper = upper?.value,
                upperClosed = upper != null && !upper.strict,
                algebraic = algebraic,
            )
        }
        arithmetic.step()
        yield(point)
    }.iterator())

    companion object {
        @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
        fun prepare(
            formula: PolynomialFormula,
            region: PolynomialBooleanRegion,
            realCount: Int,
            arithmetic: PolynomialArithmetic,
            initialAtomIds: IntArray? = null,
            onGraph: (() -> Unit)? = null,
        ): Iterator<PolynomialAffineReduction?> = sequence {
            var current = region.atoms.map { (index, truth) ->
                arithmetic.step()
                formula.atoms[index].asserted(truth)
            }
            require(initialAtomIds == null || initialAtomIds.size == current.size)
            val signProp = PolynomialSignPropagation(realCount, arithmetic)
            val signConflict = awaitResult(
                if (initialAtomIds != null) signProp.prepare(current, initialAtomIds) else signProp.prepare(current),
            )
            if (signConflict) {
                arithmetic.step()
                yield(
                    PolynomialAffineReduction(
                        current, emptyList(), inconsistent = true, changed = false,
                        conflictCore = initialAtomIds?.let { signProp.conflictCoreTags() },
                    ),
                )
                return@sequence
            }
            var currentSources: List<IntArray>? = initialAtomIds?.let { ids ->
                List(ids.size) { intArrayOf(ids[it]) }
            }
            val fibres = ArrayList<AffineFibre>()
            var inconsistent = false
            var conflictCore: IntArray? = null
            var normalizeConjunction = true
            var graphChanges = false
            var predicatesChanged = false
            var table: PolynomialEliminationTable? = null
            while (true) {
                if (normalizeConjunction) {
                    val conjunction = awaitResult(preparePolynomialConjunction(current, arithmetic, currentSources))
                    inconsistent = conjunction.inconsistent
                    if (inconsistent) conflictCore = conjunction.conflictCore
                    val changed = conjunction.changed
                    predicatesChanged = predicatesChanged || changed
                    current = conjunction.atoms
                    if (currentSources != null) currentSources = conjunction.sources
                    if (inconsistent || (!changed && graphChanges)) break
                    normalizeConjunction = false
                    graphChanges = false
                    table = current.eliminationTable(realCount, arithmetic, currentSources)
                }
                val indexed = checkNotNull(table)
                val graph = indexed.nextSection()
                if (graph == null) {
                    val rewritten = current.rewrittenWithSources(indexed, currentSources != null, arithmetic)
                    current = rewritten.first
                    if (currentSources != null) currentSources = rewritten.second
                    table = null
                    if (!graphChanges) break
                    normalizeConjunction = true
                    continue
                }
                val consistent = awaitResult(indexed.prepareSubstitution(graph))
                onGraph?.invoke()
                if (!consistent) {
                    inconsistent = true
                    conflictCore = indexed.lastConflictCore
                    break
                }
                arithmetic.step()
                fibres.add(AffineFibre(graph.variable, graph.replacement, emptyList(), emptyList()))
                graphChanges = true
                yield(null)
            }
            if (!inconsistent && table != null) {
                val rewritten = current.rewrittenWithSources(table, currentSources != null, arithmetic)
                current = rewritten.first
                if (currentSources != null) currentSources = rewritten.second
            }
            if (!inconsistent) {
                val consequences = awaitResult(preparePolynomialAffineConsequences(current, arithmetic))
                if (consequences.isNotEmpty()) {
                    val combinedSources = currentSources?.let { existing ->
                        val all = unionAllAtomIds(existing)
                        List(consequences.size) { all } + existing
                    }
                    val conjunction = awaitResult(
                        preparePolynomialConjunction(consequences + current, arithmetic, combinedSources),
                    )
                    current = conjunction.atoms
                    if (currentSources != null) currentSources = conjunction.sources
                    inconsistent = conjunction.inconsistent
                    if (inconsistent) conflictCore = conjunction.conflictCore
                    predicatesChanged = true
                }
            }
            if (!inconsistent) {
                inconsistent = awaitResult(preparePolynomialQuadraticRefutation(current, arithmetic))
                if (inconsistent) conflictCore = currentSources?.let(::unionAllAtomIds)
            }
            if (!inconsistent) {
                inconsistent = awaitResult(preparePolynomialConsequenceRefutation(current, arithmetic))
                if (inconsistent) conflictCore = currentSources?.let(::unionAllAtomIds)
            }
            val counts = if (!inconsistent && current.isNotEmpty() && realCount > 0) {
                IntArray(realCount * AFFINE_COUNT_STRIDE).also { table ->
                    for (index in 0 until current.size) {
                        arithmetic.step()
                        adjustAffineCounts(current[index], 1, table, arithmetic)
                    }
                }
            } else {
                null
            }
            while (!inconsistent && counts != null) {
                val variable = selectAffineCoordinate(counts, realCount, arithmetic)
                if (variable < 0) break
                val monomial = Monomial.variable(variable)
                val coordinate = Polynomial.variable(variable)
                val lower = ArrayList<AffineBound>()
                val upper = ArrayList<AffineBound>()
                val next = ArrayList<PolynomialAtom>(current.size)
                val nextSources = if (currentSources != null) ArrayList<IntArray>(current.size) else null
                for (idx in current.indices) {
                    arithmetic.step()
                    val atom = current[idx]
                    val atomSource = currentSources?.get(idx) ?: EMPTY_ATOM_SOURCES
                    val coefficient = atom.polynomial.coefficient(monomial)
                    if (coefficient.isZero) {
                        next.add(atom)
                        nextSources?.add(atomSource)
                        continue
                    }
                    adjustAffineCounts(atom, -1, counts, arithmetic)
                    val remainder = arithmetic.subtract(atom.polynomial, arithmetic.scale(coordinate, coefficient))
                    val bound = AffineBound(
                        arithmetic.scale(remainder, coefficient.reciprocal().negated()),
                        atom.relation == PolynomialRelation.GT || atom.relation == PolynomialRelation.LT,
                        atomSource,
                    )
                    val increasing = atom.relation == PolynomialRelation.GE || atom.relation == PolynomialRelation.GT
                    if ((coefficient.signum() > 0) == increasing) lower.add(bound) else upper.add(bound)
                }
                val retainedCount = next.size
                // Pairwise bounds characterize the fibre, including strict or coincident endpoints.
                for (a in lower) {
                    for (b in upper) {
                        arithmetic.step()
                        next.add(PolynomialAtom(arithmetic.subtract(b.polynomial, a.polynomial),
                            if (a.strict || b.strict) PolynomialRelation.GT else PolynomialRelation.GE))
                        nextSources?.add(mergeSortedAtomIds(a.sources, b.sources))
                        yield(null)
                    }
                }
                arithmetic.step()
                fibres.add(AffineFibre(variable, null, lower.toList(), upper.toList()))
                if (lower.isEmpty() || upper.isEmpty()) {
                    // Dropping one-sided inequalities from a normalized conjunction leaves every other atom valid.
                    current = next
                    if (currentSources != null) currentSources = nextSources
                } else {
                    val conjunction = awaitResult(preparePolynomialConjunction(next, arithmetic, nextSources))
                    current = conjunction.atoms
                    if (currentSources != null) currentSources = conjunction.sources
                    inconsistent = conjunction.inconsistent
                    if (inconsistent) conflictCore = conjunction.conflictCore
                    else syncAffineCounts(next, retainedCount, current, counts, arithmetic)
                }
                yield(null)
            }
            arithmetic.step()
            yield(
                PolynomialAffineReduction(
                    current.toList(),
                    fibres.toList(),
                    inconsistent,
                    predicatesChanged || fibres.isNotEmpty(),
                    currentSources ?: emptyList(),
                    conflictCore,
                ),
            )
        }.iterator()
    }
}

private fun List<PolynomialAtom>.eliminationTable(
    realCount: Int,
    arithmetic: PolynomialArithmetic,
    sources: List<IntArray>?,
): PolynomialEliminationTable = PolynomialEliminationTable(
    map { it.polynomial }, realCount, arithmetic,
    isCounted = { true },
    isEquation = { this[it].relation == PolynomialRelation.EQ },
    mayBecome = { slot, constant -> PolynomialAtom(constant, this[slot].relation).constantTruth() },
    initialSources = sources,
)

// These atoms with the polynomials of [table], without the ones that became true, keeping source provenance aligned.
private fun List<PolynomialAtom>.rewrittenWithSources(
    table: PolynomialEliminationTable,
    trackSources: Boolean,
    arithmetic: PolynomialArithmetic,
): Pair<List<PolynomialAtom>, List<IntArray>> {
    val atoms = ArrayList<PolynomialAtom>(size)
    val sources = if (trackSources) ArrayList<IntArray>(size) else emptyList<IntArray>()
    for (slot in indices) {
        arithmetic.step()
        val poly = table[slot]
        if (poly.variables.isNotEmpty()) {
            atoms.add(PolynomialAtom(poly, this[slot].relation))
            if (trackSources) (sources as ArrayList<IntArray>).add(table.sourcesOf(slot))
        }
    }
    return atoms to sources
}

private class AffineBound(val polynomial: Polynomial, val strict: Boolean, val sources: IntArray)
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

private const val AFFINE_COUNT_STRIDE = 3

private fun sameAtom(left: PolynomialAtom, right: PolynomialAtom): Boolean =
    left.polynomial === right.polynomial && left.relation == right.relation

private fun adjustAffineCounts(
    atom: PolynomialAtom,
    delta: Int,
    counts: IntArray,
    arithmetic: PolynomialArithmetic,
) {
    val inequality = atom.relation != PolynomialRelation.EQ && atom.relation != PolynomialRelation.NE
    val increasing = atom.relation == PolynomialRelation.GE || atom.relation == PolynomialRelation.GT
    val terms = atom.polynomial.terms
    for (termIndex in 0 until terms.size) {
        arithmetic.step()
        val term = terms[termIndex]
        val monomial = term.monomial
        val variableCount = monomial.variableCount
        if (variableCount == 0) continue
        if (inequality && variableCount == 1 && monomial.degreeAt(0) == 1) {
            val base = monomial.variableAt(0) * AFFINE_COUNT_STRIDE
            arithmetic.step()
            counts[base + if ((term.coefficient.signum() > 0) == increasing) 1 else 2] += delta
        } else {
            for (varIndex in 0 until variableCount) {
                arithmetic.step()
                counts[monomial.variableAt(varIndex) * AFFINE_COUNT_STRIDE] += delta
            }
        }
    }
}

private fun syncAffineCounts(
    previous: List<PolynomialAtom>,
    previousSize: Int,
    updated: List<PolynomialAtom>,
    counts: IntArray,
    arithmetic: PolynomialArithmetic,
) {
    var oldIndex = 0
    var newIndex = 0
    while (oldIndex < previousSize && newIndex < updated.size) {
        arithmetic.step()
        val oldAtom = previous[oldIndex]
        val newAtom = updated[newIndex]
        when {
            sameAtom(oldAtom, newAtom) -> {
                oldIndex++
                newIndex++
            }
            oldIndex + 1 < previousSize && sameAtom(previous[oldIndex + 1], newAtom) -> {
                adjustAffineCounts(oldAtom, -1, counts, arithmetic)
                oldIndex++
            }
            else -> {
                adjustAffineCounts(oldAtom, -1, counts, arithmetic)
                adjustAffineCounts(newAtom, 1, counts, arithmetic)
                oldIndex++
                newIndex++
            }
        }
    }
    while (oldIndex < previousSize) {
        arithmetic.step()
        adjustAffineCounts(previous[oldIndex++], -1, counts, arithmetic)
    }
    while (newIndex < updated.size) {
        arithmetic.step()
        adjustAffineCounts(updated[newIndex++], 1, counts, arithmetic)
    }
}

private fun selectAffineCoordinate(counts: IntArray, realCount: Int, arithmetic: PolynomialArithmetic): Int {
    var best = -1
    var bestPairs = Long.MAX_VALUE
    var bestOccurrences = -1L
    for (variable in 0 until realCount) {
        arithmetic.step()
        val base = variable * AFFINE_COUNT_STRIDE
        if (counts[base] > 0) continue
        val lower = counts[base + 1].toLong()
        val upper = counts[base + 2].toLong()
        val occurrences = lower + upper
        val pairs = lower * upper
        // Larger affine projections retain their original constraints for CAD.
        if (occurrences == 0L || pairs > occurrences) continue
        if (pairs < bestPairs || (pairs == bestPairs && occurrences > bestOccurrences)) {
            best = variable
            bestPairs = pairs
            bestOccurrences = occurrences
        }
    }
    return best
}
