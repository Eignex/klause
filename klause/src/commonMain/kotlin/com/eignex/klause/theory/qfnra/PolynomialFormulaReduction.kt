package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.util.collections.IntArrayList

internal class PolynomialFormulaReduction private constructor(
    val formula: PolynomialFormula,
    private val fibres: FormulaFibre?,
    val inconsistent: Boolean,
    private val booleansReduced: Boolean,
    val finished: Boolean,
) {
    val eliminatedCount: Int get() = fibres?.count ?: 0
    val requiresOriginalCheck: Boolean get() = booleansReduced || fibres != null

    fun reconstruct(
        assignment: QfNraAssignment,
        arithmetic: PolynomialArithmetic,
        algebraic: AlgebraicArithmetic,
    ): Map<Int, AlgebraicReal> {
        val cursor = prepareReconstruction(assignment, arithmetic, algebraic)
        while (true) cursor.next()?.let { return it }
    }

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
            var booleansReduced = false
            yield(PolynomialFormulaReduction(current, fibres, false, booleansReduced, false))
            try {
                while (true) {
                    arithmetic.step()
                    val reducedBooleans = current.reduceBooleanDefinitions(arithmetic)
                    if (reducedBooleans != null) {
                        current = reducedBooleans
                        booleansReduced = true
                        yield(null)
                    }
                    val forced = current.forcedAtoms(arithmetic)
                    if (forced == null) {
                        inconsistent = true
                        break
                    }
                    if (!signsChecked) {
                        val checking = preparePolynomialSignRefutation(forced, realCount, arithmetic)
                        var conflict: Boolean? = null
                        while (conflict == null) {
                            conflict = checking.next()
                            if (conflict == null) yield(null)
                        }
                        if (conflict) {
                            inconsistent = true
                            break
                        }
                        signsChecked = true
                    }
                    val preparing = preparePolynomialConjunction(forced, arithmetic)
                    var conjunction: PolynomialConjunction? = null
                    while (conjunction == null) {
                        conjunction = preparing.next()
                        if (conjunction == null) yield(null)
                    }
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
                        val rewrittenFormula = current.withAtoms(rewritten, arithmetic)
                        var rewrittenFibres = fibres
                        for ((variable, replacement) in replacements) {
                            arithmetic.step()
                            rewrittenFibres = FormulaFibre(variable, replacement, rewrittenFibres)
                        }
                        arithmetic.step()
                        current = rewrittenFormula
                        fibres = rewrittenFibres
                        repeat(replacements.size) {
                            arithmetic.step()
                            onGraph?.invoke()
                        }
                        yield(PolynomialFormulaReduction(current, fibres, false, booleansReduced, false))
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
                    val rewritten = indexed.buildAtoms(current.atoms)
                    val rewrittenFormula = current.withAtoms(rewritten, arithmetic)
                    var rewrittenFibres = fibres
                    for ((variable, replacement) in batch) {
                        arithmetic.step()
                        rewrittenFibres = FormulaFibre(variable, replacement, rewrittenFibres)
                    }
                    arithmetic.step()
                    current = rewrittenFormula
                    fibres = rewrittenFibres
                    repeat(batch.size) {
                        arithmetic.step()
                        onGraph?.invoke()
                    }
                    yield(PolynomialFormulaReduction(current, fibres, false, booleansReduced, false))
                    if (limitHit) break
                }
            } catch (_: PolynomialResourceLimit) {
                // Only completed total substitutions and their reverse fibres survive a representation decline.
            }
            arithmetic.step()
            yield(PolynomialFormulaReduction(current, fibres, inconsistent, booleansReduced, true))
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
    private val atomOccurrences = IntArray(realCount)
    private val eqPolys = Array<Polynomial?>(initialEquations.size) {
        arithmetic.step()
        initialEquations[it]
    }
    private val eqByVar = Array(realCount) { IntArrayList() }
    private val linearEqs = IntArrayList()
    private val isLinearEq = BooleanArray(initialEquations.size)
    private val seenAtom = IntArray(atoms.size)
    private val seenEq = IntArray(initialEquations.size)
    private var stamp = 0

    init {
        for (slot in atomPolys.indices) {
            for (variable in atomPolys[slot].variables) {
                arithmetic.step()
                atomOccurrences[variable]++
                atomByVar[variable].add(slot)
            }
        }
        for (slot in eqPolys.indices) {
            val polynomial = eqPolys[slot] ?: continue
            for (variable in polynomial.variables) {
                arithmetic.step()
                eqByVar[variable].add(slot)
            }
            if (hasLinearPivot(polynomial, arithmetic)) {
                isLinearEq[slot] = true
                linearEqs.add(slot)
            }
        }
    }

    fun nextSection(): PolynomialEquationalProjection? {
        val candidates = ArrayList<Polynomial>(linearEqs.size)
        var write = 0
        for (read in 0 until linearEqs.size) {
            arithmetic.step()
            val slot = linearEqs[read]
            if (!isLinearEq[slot]) continue
            val polynomial = eqPolys[slot] ?: continue
            linearEqs[write++] = slot
            candidates.add(polynomial)
        }
        linearEqs.truncateTo(write)
        return equationalSection(candidates, { atomOccurrences[it] }, arithmetic)
    }

    fun beginStamp(): Int = ++stamp

    fun affectedAtoms(variable: Int): IntArrayList = atomByVar[variable]

    fun affectedEquations(variable: Int): IntArrayList = eqByVar[variable]

    fun stageAtom(
        slot: Int,
        variable: Int,
        replacement: Polynomial,
        currentStamp: Int,
        cache: HashMap<Polynomial, Polynomial>,
    ): Polynomial? {
        arithmetic.step()
        if (seenAtom[slot] == currentStamp) return null
        seenAtom[slot] = currentStamp
        val oldPoly = atomPolys[slot]
        if (variable !in oldPoly.variables) return null
        return cache[oldPoly] ?: arithmetic.substitute(oldPoly, variable, replacement).also {
            cache[oldPoly] = it
        }
    }

    fun stageEquation(
        slot: Int,
        variable: Int,
        replacement: Polynomial,
        currentStamp: Int,
        cache: HashMap<Polynomial, Polynomial>,
    ): Polynomial? {
        arithmetic.step()
        if (seenEq[slot] == currentStamp) return null
        seenEq[slot] = currentStamp
        val oldPoly = eqPolys[slot] ?: return null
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
                atomOccurrences[oldVar]--
            }
            atomPolys[slot] = newPoly
            for (newVar in newPoly.variables) {
                arithmetic.step()
                atomOccurrences[newVar]++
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
                isLinearEq[slot] = false
                continue
            }
            eqPolys[slot] = newPoly
            for (newVar in newPoly.variables) {
                arithmetic.step()
                if (newVar !in oldPoly.variables) eqByVar[newVar].add(slot)
            }
            val pivotable = hasLinearPivot(newPoly, arithmetic)
            if (pivotable && !isLinearEq[slot]) {
                isLinearEq[slot] = true
                linearEqs.add(slot)
            } else if (!pivotable) {
                isLinearEq[slot] = false
            }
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
        val newPoly = indexed.stageAtom(slot, variable, replacement, currentStamp, cache) ?: continue
        atomSlots.add(slot)
        atomNext.add(newPoly)
        yield(null)
    }
    val affectedEqs = indexed.affectedEquations(variable)
    val eqSlots = IntArrayList(affectedEqs.size)
    val eqNext = ArrayList<Polynomial>(affectedEqs.size)
    for (i in 0 until affectedEqs.size) {
        val slot = affectedEqs[i]
        val newPoly = indexed.stageEquation(slot, variable, replacement, currentStamp, cache) ?: continue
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
