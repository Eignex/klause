package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.work.awaitResult
import com.eignex.klause.util.work.complete
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class PreparedPolynomialRoot(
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

@InternalKlauseApi
class PolynomialFormulaReduction private constructor(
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
        return arithmetic.execution.operation {
            forwardFibres.fold(polynomial) { current, fibre ->
                arithmetic.step()
                if (fibre.variable in current.variables) {
                    arithmetic.substitute(current, fibre.variable, fibre.replacement)
                } else current
            }
        }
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

    @InternalKlauseApi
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
                        val graph = equationalSection(equation, arithmetic) ?: continue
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
                    val atomCount = current.atoms.size
                    val table = PolynomialEliminationTable(
                        current.atoms.map { it.polynomial } + equations, realCount, arithmetic,
                        isCounted = { it < atomCount },
                        isEquation = { it >= atomCount },
                        mayBecome = { slot, constant -> slot < atomCount || constant.isZero },
                    )
                    val batch = ArrayList<Pair<Int, Polynomial>>()
                    var limitHit = false
                    while (true) {
                        val graph = table.nextSection() ?: break
                        val consistent = try {
                            awaitResult(table.prepareSubstitution(graph))
                        } catch (_: PolynomialResourceLimit) {
                            limitHit = true
                            break
                        }
                        if (!consistent) {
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
                    val rewritten = current.atoms.mapIndexed { slot, atom ->
                        arithmetic.step()
                        PolynomialAtom(table[slot], atom.relation)
                    }
                    commit(rewritten, batch)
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

private class FormulaFibre(val variable: Int, val replacement: Polynomial, val previous: FormulaFibre?) {
    val count: Int = (previous?.count ?: 0) + 1
}
