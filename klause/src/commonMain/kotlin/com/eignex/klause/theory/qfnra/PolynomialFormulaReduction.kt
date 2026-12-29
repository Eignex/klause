package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.awaitResult
import com.eignex.klause.util.complete
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

internal class PreparedPolynomialRoot(
    val normalized: PolynomialFormula,
    reduction: PolynomialFormulaReduction? = null,
    val rootCondition: PolynomialCondition = PolynomialCondition(),
) {
    var reduction: PolynomialFormulaReduction? = reduction
        private set

    fun recordReduction(stage: PolynomialFormulaReduction) {
        if (!stage.inconsistent) reduction = stage
    }
}

internal class PolynomialFormulaReduction private constructor(
    val formula: PolynomialFormula,
    private val fibres: FormulaFibre?,
    val inconsistent: Boolean,
    val booleanDefinitions: Map<Int, PolynomialBooleanDefinition>,
    val finished: Boolean,
) {
    private val forwardFibres: Array<FormulaFibre> = run {
        val count = fibres?.count ?: 0
        if (count == 0) {
            emptyArray()
        } else {
            val ordered = arrayOfNulls<FormulaFibre>(count)
            var index = count - 1
            var cursor = fibres
            while (cursor != null) {
                ordered[index--] = cursor
                cursor = cursor.previous
            }
            @Suppress("UNCHECKED_CAST")
            ordered as Array<FormulaFibre>
        }
    }

    val eliminatedCount: Int get() = fibres?.count ?: 0
    val requiresOriginalCheck: Boolean get() = booleanDefinitions.isNotEmpty() || fibres != null
    val eliminatedVariables: Set<Int> = if (forwardFibres.isEmpty()) {
        emptySet()
    } else {
        forwardFibres.mapTo(HashSet(forwardFibres.size)) { it.variable }
    }

    // The reduced formula under what [delta] adds to the root condition, or null over the resource limit. [fixed] holds
    // values of variables that were not eliminated.
    fun under(
        delta: PolynomialCondition,
        boolCount: Int,
        realCount: Int,
        arithmetic: PolynomialArithmetic,
        fixed: Map<Int, BigFraction>,
    ): PolynomialFormula? = if (delta.isEmpty) formula else try {
        formula.conjoinCondition(delta, boolCount, realCount, arithmetic, fixed, booleanDefinitions) {
            substituteForward(it, arithmetic)
        }
    } catch (_: PolynomialResourceLimit) {
        null
    }

    fun substituteForward(polynomial: Polynomial, arithmetic: PolynomialArithmetic): Polynomial {
        if (forwardFibres.isEmpty()) return polynomial
        var current = polynomial
        for (fibre in forwardFibres) {
            arithmetic.step()
            if (fibre.variable in current.variables) {
                current = arithmetic.substitute(current, fibre.variable, fibre.replacement)
            }
        }
        return current
    }

    fun reconstruct(
        assignment: QfNraAssignment,
        arithmetic: PolynomialArithmetic,
        algebraic: AlgebraicArithmetic,
    ): Map<Int, AlgebraicReal> = prepareReconstruction(assignment, arithmetic, algebraic).complete()

    fun prepareReconstruction(
        assignment: QfNraAssignment,
        arithmetic: PolynomialArithmetic,
        algebraic: AlgebraicArithmetic,
    ): Iterator<Map<Int, AlgebraicReal>?> = prepareReconstruction(
        (0 until assignment.realCount).associateWith { assignment.realValue(it) }, arithmetic, algebraic,
    )

    fun prepareReconstruction(
        initial: Map<Int, AlgebraicReal>,
        arithmetic: PolynomialArithmetic,
        algebraic: AlgebraicArithmetic,
    ): Iterator<Map<Int, AlgebraicReal>?> = arithmetic.execution.iterator(sequence {
        val point = HashMap<Int, AlgebraicReal>(initial.size + eliminatedCount)
        for ((id, value) in initial) {
            arithmetic.step()
            point[id] = value
        }
        var fibre = fibres
        while (fibre != null) {
            arithmetic.step()
            point[fibre.variable] = algebraic.evaluate(fibre.replacement, point)
            fibre = fibre.previous
            if (fibre != null) yield(null)
        }
        arithmetic.step()
        yield(point)
    }.iterator())

    companion object {
        fun prepare(
            formula: PolynomialFormula,
            realCount: Int,
            arithmetic: PolynomialArithmetic,
            onGraph: (() -> Unit)? = null,
        ): Iterator<PolynomialFormulaReduction?> = stages(formula, realCount, arithmetic, onGraph)
            .asSequence().map { it?.takeIf { stage -> stage.finished } }.iterator()

        fun stages(
            formula: PolynomialFormula,
            realCount: Int,
            arithmetic: PolynomialArithmetic,
            onGraph: (() -> Unit)? = null,
        ): Iterator<PolynomialFormulaReduction?> = sequence {
            var current = formula
            var fibres: FormulaFibre? = null
            var inconsistent = false
            var signsChecked = false
            var booleanDefinitions: Map<Int, PolynomialBooleanDefinition> = emptyMap()

            // A representation decline before the assignments leaves the last completed stage in place.
            fun commit(rewritten: List<PolynomialAtom>, sections: List<Pair<Int, Polynomial>>) {
                val rewrittenFormula = current.withAtoms(rewritten, arithmetic)
                var rewrittenFibres = fibres
                for ((variable, replacement) in sections) {
                    arithmetic.step()
                    rewrittenFibres = FormulaFibre(variable, replacement, rewrittenFibres)
                }
                arithmetic.step()
                current = rewrittenFormula
                fibres = rewrittenFibres
                repeat(sections.size) {
                    arithmetic.step()
                    onGraph?.invoke()
                }
            }

            yield(PolynomialFormulaReduction(current, fibres, false, booleanDefinitions, false))
            try {
                while (true) {
                    arithmetic.step()
                    val reducedBooleans = current.reduceBooleanDefinitionsWithMap(arithmetic)
                    if (reducedBooleans != null) {
                        current = reducedBooleans.first
                        booleanDefinitions = if (booleanDefinitions.isEmpty()) {
                            reducedBooleans.second
                        } else {
                            booleanDefinitions + reducedBooleans.second
                        }
                        yield(null)
                    }
                    val forced = current.forcedAtoms(arithmetic)
                    if (forced == null) {
                        inconsistent = true
                        break
                    }
                    if (!signsChecked) {
                        val conflict = awaitResult(preparePolynomialSignRefutation(forced, realCount, arithmetic))
                        if (conflict) {
                            inconsistent = true
                            break
                        }
                        signsChecked = true
                    }
                    val conjunction = awaitResult(preparePolynomialConjunction(forced, arithmetic))
                    if (conjunction.inconsistent) {
                        inconsistent = true
                        break
                    }
                    val equations = conjunction.atoms.mapNotNull { atom ->
                        arithmetic.step()
                        if (atom.relation == PolynomialRelation.EQ) atom.polynomial else null
                    }
                    val replacements = LinkedHashMap<Int, Polynomial>()
                    for (equation in equations) {
                        arithmetic.step()
                        val variable = equation.variables.singleOrNull() ?: continue
                        if (equation.degree(variable) != 1) continue
                        val graph = equationalSection(listOf(equation), emptyList(), arithmetic) ?: continue
                        val previous = replacements.put(graph.variable, graph.replacement)
                        if (previous != null && previous != graph.replacement) {
                            inconsistent = true
                            break
                        }
                    }
                    if (inconsistent) break
                    if (replacements.isNotEmpty()) {
                        val rewritten = ArrayList<PolynomialAtom>(current.atoms.size)
                        val cache = HashMap<Polynomial, Polynomial>()
                        for (atom in current.atoms) {
                            arithmetic.step()
                            val polynomial = cache[atom.polynomial] ?: run {
                                var value = atom.polynomial
                                for (variable in atom.polynomial.variables) {
                                    arithmetic.step()
                                    val replacement = replacements[variable] ?: continue
                                    value = arithmetic.substitute(value, variable, replacement)
                                }
                                cache[atom.polynomial] = value
                                value
                            }
                            rewritten.add(PolynomialAtom(polynomial, atom.relation))
                            yield(null)
                        }
                        commit(rewritten, replacements.toList())
                        yield(PolynomialFormulaReduction(current, fibres, false, booleanDefinitions, false))
                        continue
                    }
                    if (equations.isEmpty()) {
                        if (reducedBooleans != null) {
                            yield(null)
                            continue
                        }
                        break
                    }
                    val indexed = IndexedFormulaElimination(current.atoms, equations, realCount, arithmetic)
                    val batch = ArrayList<Pair<Int, Polynomial>>()
                    var limitHit = false
                    while (true) {
                        val graph = indexed.nextSection() ?: break
                        val outcome = try {
                            applyIndexedSection(indexed, graph.variable, graph.replacement)
                        } catch (_: PolynomialResourceLimit) {
                            limitHit = true
                            break
                        }
                        if (outcome == SectionOutcome.INCONSISTENT) {
                            inconsistent = true
                            break
                        }
                        batch.add(graph.variable to graph.replacement)
                        yield(null)
                    }
                    if (inconsistent) break
                    if (batch.isEmpty()) {
                        if (limitHit) break
                        if (reducedBooleans != null) {
                            yield(null)
                            continue
                        }
                        break
                    }
                    commit(indexed.buildAtoms(current.atoms), batch)
                    yield(PolynomialFormulaReduction(current, fibres, false, booleanDefinitions, false))
                    if (limitHit) break
                }
            } catch (_: PolynomialResourceLimit) {
                // Only completed total substitutions and their reverse fibres survive a representation decline.
            }
            arithmetic.step()
            yield(PolynomialFormulaReduction(current, fibres, inconsistent, booleanDefinitions, true))
        }.iterator()
    }
}

private enum class SectionOutcome { APPLIED, INCONSISTENT }

private class IndexedFormulaElimination(
    atoms: List<PolynomialAtom>,
    initialEquations: List<Polynomial>,
    realCount: Int,
    private val arithmetic: PolynomialArithmetic,
) {
    private val atomPolys = Array(atoms.size) {
        arithmetic.step()
        atoms[it].polynomial
    }
    private val atomByVar = Array(realCount) { IntArrayList() }
    private val eqPolys = Array<Polynomial?>(initialEquations.size) {
        arithmetic.step()
        initialEquations[it]
    }
    private val eqByVar = Array(realCount) { IntArrayList() }
    private val pivots = PolynomialPivotIndex(initialEquations.size, realCount, arithmetic)
    private val seenAtom = IntArray(atoms.size)
    private val seenEq = IntArray(initialEquations.size)
    private var stamp = 0

    init {
        for (slot in atomPolys.indices) {
            for (variable in atomPolys[slot].variables) {
                arithmetic.step()
                pivots.changeOccurrences(variable, 1)
                atomByVar[variable].add(slot)
            }
        }
        for (slot in eqPolys.indices) {
            val polynomial = eqPolys[slot] ?: continue
            for (variable in polynomial.variables) {
                arithmetic.step()
                eqByVar[variable].add(slot)
            }
            pivots.put(slot, polynomial)
        }
    }

    fun nextSection(): PolynomialEquationalProjection? = pivots.nextSection()

    fun beginStamp(): Int = ++stamp

    fun affectedAtoms(variable: Int): IntArrayList = atomByVar[variable]

    fun affectedEquations(variable: Int): IntArrayList = eqByVar[variable]

    // The polynomial of an atom or equation after substituting `variable`, or null when the slot needs no change.
    fun stage(
        equation: Boolean,
        slot: Int,
        variable: Int,
        replacement: Polynomial,
        currentStamp: Int,
        cache: HashMap<Polynomial, Polynomial>,
    ): Polynomial? {
        arithmetic.step()
        val seen = if (equation) seenEq else seenAtom
        if (seen[slot] == currentStamp) return null
        seen[slot] = currentStamp
        val oldPoly = (if (equation) eqPolys[slot] else atomPolys[slot]) ?: return null
        if (variable !in oldPoly.variables) return null
        return cache[oldPoly] ?: arithmetic.substitute(oldPoly, variable, replacement).also {
            cache[oldPoly] = it
        }
    }

    fun commitSection(
        variable: Int,
        atomSlots: IntArrayList,
        atomNext: ArrayList<Polynomial>,
        eqSlots: IntArrayList,
        eqNext: ArrayList<Polynomial>,
    ) {
        // Commit staged updates only after every substitution succeeds within representation limits.
        for (i in 0 until atomSlots.size) {
            val slot = atomSlots[i]
            val oldPoly = atomPolys[slot]
            val newPoly = atomNext[i]
            for (oldVar in oldPoly.variables) {
                arithmetic.step()
                pivots.changeOccurrences(oldVar, -1)
            }
            atomPolys[slot] = newPoly
            for (newVar in newPoly.variables) {
                arithmetic.step()
                pivots.changeOccurrences(newVar, 1)
                if (newVar !in oldPoly.variables) atomByVar[newVar].add(slot)
            }
        }
        atomByVar[variable].truncateTo(0)
        for (i in 0 until eqSlots.size) {
            val slot = eqSlots[i]
            val oldPoly = checkNotNull(eqPolys[slot])
            val newPoly = eqNext[i]
            if (newPoly.isZero) {
                eqPolys[slot] = null
                pivots.remove(slot)
                continue
            }
            eqPolys[slot] = newPoly
            for (newVar in newPoly.variables) {
                arithmetic.step()
                if (newVar !in oldPoly.variables) eqByVar[newVar].add(slot)
            }
            pivots.put(slot, newPoly)
        }
        eqByVar[variable].truncateTo(0)
    }

    fun buildAtoms(original: List<PolynomialAtom>): List<PolynomialAtom> = List(original.size) { slot ->
        arithmetic.step()
        PolynomialAtom(atomPolys[slot], original[slot].relation)
    }
}

private suspend fun SequenceScope<PolynomialFormulaReduction?>.applyIndexedSection(
    indexed: IndexedFormulaElimination,
    variable: Int,
    replacement: Polynomial,
): SectionOutcome {
    val currentStamp = indexed.beginStamp()
    val cache = HashMap<Polynomial, Polynomial>()
    val affectedAtoms = indexed.affectedAtoms(variable)
    val atomSlots = IntArrayList(affectedAtoms.size)
    val atomNext = ArrayList<Polynomial>(affectedAtoms.size)
    for (i in 0 until affectedAtoms.size) {
        val slot = affectedAtoms[i]
        val newPoly = indexed.stage(equation = false, slot, variable, replacement, currentStamp, cache) ?: continue
        atomSlots.add(slot)
        atomNext.add(newPoly)
        yield(null)
    }
    val affectedEqs = indexed.affectedEquations(variable)
    val eqSlots = IntArrayList(affectedEqs.size)
    val eqNext = ArrayList<Polynomial>(affectedEqs.size)
    for (i in 0 until affectedEqs.size) {
        val slot = affectedEqs[i]
        val newPoly = indexed.stage(equation = true, slot, variable, replacement, currentStamp, cache) ?: continue
        if (!newPoly.isZero && newPoly.variables.isEmpty()) return SectionOutcome.INCONSISTENT
        eqSlots.add(slot)
        eqNext.add(newPoly)
        yield(null)
    }
    indexed.commitSection(variable, atomSlots, atomNext, eqSlots, eqNext)
    return SectionOutcome.APPLIED
}

private class FormulaFibre(val variable: Int, val replacement: Polynomial, val previous: FormulaFibre?) {
    val count: Int = (previous?.count ?: 0) + 1
}
