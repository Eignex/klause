package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.work.awaitResult
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.siftHeapDown
import com.eignex.util.collections.siftHeapUp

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
                AffineCoordinateCounts(realCount, arithmetic).also { it.addAll(current) }
            } else {
                null
            }
            while (!inconsistent && counts != null) {
                val variable = counts.select()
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
                    counts.remove(atom)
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
                    else counts.sync(next, retainedCount, current)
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

private fun sameAtom(left: PolynomialAtom, right: PolynomialAtom): Boolean =
    left.polynomial === right.polynomial && left.relation == right.relation

// Incremental affine-occurrence counts and candidate heap across projections; heap keys stay at their last
// refreshed score until refresh updates each dirty coordinate one at a time.
private class AffineCoordinateCounts(
    realCount: Int,
    private val arithmetic: PolynomialArithmetic,
) {
    private val blocked = IntArray(realCount)
    private val lower = IntArray(realCount)
    private val upper = IntArray(realCount)
    private val queued = BooleanArray(realCount)
    private val dirty = IntArrayList()
    private val heap = IntArray(realCount)
    private val positions = IntArray(realCount) { -1 }
    private val heapPairs = LongArray(realCount)
    private val heapOccurrences = LongArray(realCount)
    private var heapSize = 0

    fun addAll(atoms: List<PolynomialAtom>) {
        for (index in 0 until atoms.size) {
            arithmetic.step()
            adjustAtom(atoms[index], 1)
        }
    }

    fun remove(atom: PolynomialAtom) = adjustAtom(atom, -1)

    fun sync(previous: List<PolynomialAtom>, previousSize: Int, updated: List<PolynomialAtom>) {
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
                    adjustAtom(oldAtom, -1)
                    oldIndex++
                }
                else -> {
                    adjustAtom(oldAtom, -1)
                    adjustAtom(newAtom, 1)
                    oldIndex++
                    newIndex++
                }
            }
        }
        while (oldIndex < previousSize) {
            arithmetic.step()
            adjustAtom(previous[oldIndex++], -1)
        }
        while (newIndex < updated.size) {
            arithmetic.step()
            adjustAtom(updated[newIndex++], 1)
        }
    }

    fun select(): Int {
        refresh()
        return if (heapSize == 0) -1 else heap[0]
    }

    private fun adjustAtom(atom: PolynomialAtom, delta: Int) {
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
                val variable = monomial.variableAt(0)
                arithmetic.step()
                val target = if ((term.coefficient.signum() > 0) == increasing) lower else upper
                target[variable] += delta
                markDirty(variable)
            } else {
                for (varIndex in 0 until variableCount) {
                    arithmetic.step()
                    val variable = monomial.variableAt(varIndex)
                    blocked[variable] += delta
                    markDirty(variable)
                }
            }
        }
    }

    private fun markDirty(variable: Int) {
        if (queued[variable]) return
        queued[variable] = true
        dirty.add(variable)
    }

    private fun refresh() {
        for (index in 0 until dirty.size) {
            arithmetic.step()
            val variable = dirty[index]
            queued[variable] = false
            val occurrences = lower[variable].toLong() + upper[variable]
            val pairs = lower[variable].toLong() * upper[variable]
            // Larger affine projections retain their original constraints for CAD.
            if (blocked[variable] > 0 || occurrences == 0L || pairs > occurrences) {
                removeFromHeap(variable)
            } else {
                putInHeap(variable, pairs, occurrences)
            }
        }
        dirty.truncateTo(0)
    }

    private fun putInHeap(variable: Int, pairs: Long, occurrences: Long) {
        heapPairs[variable] = pairs
        heapOccurrences[variable] = occurrences
        if (positions[variable] < 0) place(variable, heapSize++)
        siftHeapUp(positions[variable], ::ahead, ::swap) { arithmetic.step() }
        siftHeapDown(positions[variable], heapSize, ::ahead, ::swap) { arithmetic.step() }
    }

    private fun removeFromHeap(variable: Int) {
        val position = positions[variable]
        if (position < 0) return
        positions[variable] = -1
        val moved = heap[--heapSize]
        if (moved == variable) return
        place(moved, position)
        siftHeapUp(position, ::ahead, ::swap) { arithmetic.step() }
        siftHeapDown(positions[moved], heapSize, ::ahead, ::swap) { arithmetic.step() }
    }

    private fun ahead(left: Int, right: Int): Boolean {
        val a = heap[left]
        val b = heap[right]
        val leftPairs = heapPairs[a]
        val rightPairs = heapPairs[b]
        return when {
            leftPairs != rightPairs -> leftPairs < rightPairs
            heapOccurrences[a] != heapOccurrences[b] -> heapOccurrences[a] > heapOccurrences[b]
            else -> a < b
        }
    }

    private fun swap(left: Int, right: Int) {
        val variable = heap[left]
        place(heap[right], left)
        place(variable, right)
    }

    private fun place(variable: Int, position: Int) {
        heap[position] = variable
        positions[variable] = position
    }
}
