package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialRemainder
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.theory.qfnra.PolynomialSigns.negateSigns
import com.eignex.klause.theory.qfnra.PolynomialSigns.relationSigns
import com.eignex.klause.util.work.awaitResult

@InternalKlauseApi
class PolynomialConjunction(
    val atoms: List<PolynomialAtom>,
    val inconsistent: Boolean,
    val changed: Boolean,
    val sources: List<IntArray> = emptyList(),
    val conflictCore: IntArray? = null,
)

@InternalKlauseApi
fun preparePolynomialConjunction(
    atoms: List<PolynomialAtom>,
    arithmetic: PolynomialArithmetic,
    initialSources: List<IntArray>? = null,
): Iterator<PolynomialConjunction?> = sequence {
    val initial = awaitResult(prepareMergedConjunction(atoms, initialSources, arithmetic))
    var current = initial.atoms
    var currentSources = if (initialSources != null) initial.sources else null
    var inconsistent = initial.inconsistent
    var changed = initial.changed
    var conflictCore = initial.conflictCore
    var equationCount = if (inconsistent) 0 else countEquations(current, arithmetic)
    while (!inconsistent) {
        val reduced = awaitResult(prepareEqualityRemainders(current, currentSources, arithmetic))
        if (reduced.inconsistent) {
            inconsistent = true
            changed = true
            conflictCore = reduced.conflictCore
            break
        }
        if (!reduced.changed) break
        changed = true
        val remerged = awaitResult(
            prepareMergedConjunction(reduced.atoms, if (currentSources != null) reduced.sources else null, arithmetic),
        )
        if (remerged.inconsistent) {
            inconsistent = true
            conflictCore = remerged.conflictCore
            break
        }
        current = remerged.atoms
        if (currentSources != null) currentSources = remerged.sources
        val nextEquations = countEquations(current, arithmetic)
        if (nextEquations <= equationCount) break
        equationCount = nextEquations
    }
    arithmetic.step()
    yield(
        PolynomialConjunction(
            atoms = if (inconsistent) emptyList() else current,
            inconsistent = inconsistent,
            changed = changed,
            sources = if (inconsistent || currentSources == null) emptyList() else currentSources,
            conflictCore = conflictCore,
        ),
    )
}.iterator()

private fun countEquations(atoms: List<PolynomialAtom>, arithmetic: PolynomialArithmetic): Int {
    var count = 0
    for (atom in atoms) {
        arithmetic.step()
        if (atom.relation == PolynomialRelation.EQ) count++
    }
    return count
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
private fun prepareMergedConjunction(
    atoms: List<PolynomialAtom>,
    sources: List<IntArray>?,
    arithmetic: PolynomialArithmetic,
): Iterator<PolynomialConjunction?> = sequence {
    val groups = LinkedHashMap<Polynomial, ConjunctiveSigns>()
    var changed = false
    for (idx in atoms.indices) {
        arithmetic.step()
        val atom = atoms[idx]
        val atomSource = sources?.get(idx) ?: EMPTY_ATOM_SOURCES
        val polynomial = atom.polynomial
        if (polynomial.variables.isEmpty()) {
            if (!atom.constantTruth()) {
                arithmetic.step()
                yield(
                    PolynomialConjunction(
                        emptyList(), inconsistent = true, changed = true,
                        conflictCore = if (sources != null) atomSource else null,
                    ),
                )
                return@sequence
            }
            changed = true
        } else {
            val coefficient = polynomial.terms.first().coefficient
            val key = arithmetic.scale(polynomial, coefficient.reciprocal())
            val positive = coefficient.signum() > 0
            val signs = relationSigns(atom.relation).let { if (positive) it else negateSigns(it) }
            val previous = groups[key]
            if (previous == null) groups[key] = ConjunctiveSigns(polynomial, positive, signs, atomSource)
            else {
                previous.signs = previous.signs and signs
                if (sources != null) previous.sources = mergeSortedAtomIds(previous.sources, atomSource)
                changed = true
                if (previous.signs == 0) {
                    arithmetic.step()
                    yield(
                        PolynomialConjunction(
                            emptyList(), inconsistent = true, changed = true,
                            conflictCore = if (sources != null) previous.sources else null,
                        ),
                    )
                    return@sequence
                }
            }
        }
        yield(null)
    }
    val result = ArrayList<PolynomialAtom>(groups.size)
    val resultSources = if (sources != null) ArrayList<IntArray>(groups.size) else null
    for (entry in groups.values) {
        arithmetic.step()
        val signs = if (entry.positive) entry.signs else negateSigns(entry.signs)
        result.add(PolynomialAtom(entry.polynomial, conjunctionRelation(signs)))
        resultSources?.add(entry.sources)
    }
    arithmetic.step()
    yield(
        PolynomialConjunction(result, inconsistent = false, changed = changed, sources = resultSources ?: emptyList()),
    )
}.iterator()

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
private fun prepareEqualityRemainders(
    atoms: List<PolynomialAtom>,
    sources: List<IntArray>?,
    arithmetic: PolynomialArithmetic,
): Iterator<PolynomialConjunction?> = sequence {
    val equations = ArrayList<Polynomial>()
    var eqSources = EMPTY_ATOM_SOURCES
    for (idx in atoms.indices) {
        arithmetic.step()
        if (atoms[idx].relation == PolynomialRelation.EQ) {
            equations.add(atoms[idx].polynomial)
            if (sources != null) eqSources = mergeSortedAtomIds(eqSources, sources[idx])
        }
    }
    if (equations.isEmpty()) {
        yield(PolynomialConjunction(atoms, inconsistent = false, changed = false, sources = sources ?: emptyList()))
        return@sequence
    }
    val result = ArrayList<PolynomialAtom>(atoms.size)
    val resultSources = if (sources != null) ArrayList<IntArray>(atoms.size) else null
    var changed = false
    val remainders = PolynomialRemainder(equations, arithmetic)
    for (idx in atoms.indices) {
        arithmetic.step()
        val atom = atoms[idx]
        val atomSource = sources?.get(idx) ?: EMPTY_ATOM_SOURCES
        if (atom.relation == PolynomialRelation.EQ) {
            result.add(atom)
            resultSources?.add(atomSource)
            continue
        }
        val polynomial = try {
            awaitResult(remainders.prepare(atom.polynomial))
        } catch (_: PolynomialResourceLimit) {
            atom.polynomial
        }
        if (polynomial == atom.polynomial) {
            result.add(atom)
            resultSources?.add(atomSource)
            continue
        }
        changed = true
        val combinedSource = if (sources != null) mergeSortedAtomIds(atomSource, eqSources) else EMPTY_ATOM_SOURCES
        val reduced = PolynomialAtom(polynomial, atom.relation)
        if (polynomial.variables.isEmpty()) {
            if (!reduced.constantTruth()) {
                yield(
                    PolynomialConjunction(
                        emptyList(), inconsistent = true, changed = true,
                        conflictCore = if (sources != null) combinedSource else null,
                    ),
                )
                return@sequence
            }
        } else {
            result.add(reduced)
            resultSources?.add(combinedSource)
        }
        yield(null)
    }
    yield(
        PolynomialConjunction(result, inconsistent = false, changed = changed, sources = resultSources ?: emptyList()),
    )
}.iterator()

private class ConjunctiveSigns(
    val polynomial: Polynomial,
    val positive: Boolean,
    var signs: Int,
    var sources: IntArray,
)

private fun conjunctionRelation(signs: Int): PolynomialRelation =
    PolynomialRelation.entries.first { relationSigns(it) == signs }

internal val EMPTY_ATOM_SOURCES: IntArray = IntArray(0)

@Suppress("ReturnCount")
internal fun mergeSortedAtomIds(first: IntArray, second: IntArray): IntArray {
    if (first.isEmpty()) return second
    if (second.isEmpty() || first === second) return first
    val out = IntArray(first.size + second.size)
    var i = 0
    var j = 0
    var len = 0
    while (i < first.size && j < second.size) {
        val a = first[i]
        val b = second[j]
        when {
            a < b -> {
                out[len++] = a
                i++
            }
            b < a -> {
                out[len++] = b
                j++
            }
            else -> {
                out[len++] = a
                i++
                j++
            }
        }
    }
    while (i < first.size) out[len++] = first[i++]
    while (j < second.size) out[len++] = second[j++]
    return if (len == out.size) out else out.copyOf(len)
}

internal fun unionAllAtomIds(sources: List<IntArray>): IntArray {
    var acc = EMPTY_ATOM_SOURCES
    for (s in sources) acc = mergeSortedAtomIds(acc, s)
    return acc
}
