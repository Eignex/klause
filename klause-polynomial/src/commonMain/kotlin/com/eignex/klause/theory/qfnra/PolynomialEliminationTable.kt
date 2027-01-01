package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList

// Polynomials indexed by variable, for eliminating variables through linear sections of the equations among them.
// Each slot keeps its place, also when its polynomial becomes constant. Only the initial atoms weigh the pivot choice.
@Suppress("LongParameterList")
internal class PolynomialEliminationTable(
    initial: List<Polynomial>,
    realCount: Int,
    private val arithmetic: PolynomialArithmetic,
    private val atomCount: Int = initial.size,
    private val isEquation: (slot: Int) -> Boolean,
    private val mayBecome: (slot: Int, constant: Polynomial) -> Boolean,
    initialSources: List<IntArray>? = null,
) {
    private val polynomials = Array(initial.size) {
        arithmetic.step()
        initial[it]
    }
    private val slotSources: Array<IntArray>? = initialSources?.let { Array(it.size) { i -> it[i] } }
    private val byVariable = Array(realCount) { IntArrayList() }
    private val pivots = PolynomialPivotIndex(initial.size, realCount, arithmetic)
    private val staged = GenerationMarks(initial.size)

    var lastConflictCore: IntArray? = null
        private set

    init {
        for ((slot, polynomial) in polynomials.withIndex()) {
            for (variable in polynomial.variables) {
                arithmetic.step()
                if (slot < atomCount) pivots.changeOccurrences(variable, 1)
                byVariable[variable].add(slot)
            }
            if (isEquation(slot)) pivots.put(slot, polynomial)
        }
    }

    operator fun get(slot: Int): Polynomial = polynomials[slot]

    fun sourcesOf(slot: Int): IntArray = slotSources?.get(slot) ?: EMPTY_ATOM_SOURCES

    fun nextSection(): PolynomialEquationalProjection? = pivots.nextSection()

    // Eliminates the variable of [section], or gives false when a slot becomes a constant that contradicts it. The
    // table changes only after every substitution succeeds within representation limits.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    fun prepareSubstitution(section: PolynomialEquationalProjection): Iterator<Boolean?> = sequence {
        staged.clear()
        val cache = HashMap<Polynomial, Polynomial>()
        val affected = byVariable[section.variable]
        val slots = IntArrayList(affected.size)
        val next = ArrayList<Polynomial>(affected.size)
        val pivotSource = if (slotSources != null && section.slot >= 0) slotSources[section.slot] else null
        for (i in 0 until affected.size) {
            arithmetic.step()
            val slot = affected[i]
            if (!staged.add(slot)) continue
            val previous = polynomials[slot]
            if (section.variable !in previous.variables) continue
            val replaced = cache.getOrPut(previous) {
                arithmetic.substitute(previous, section.variable, section.replacement)
            }
            if (replaced.variables.isEmpty() && !mayBecome(slot, replaced)) {
                if (slotSources != null) {
                    lastConflictCore = if (pivotSource != null) {
                        mergeSortedAtomIds(slotSources[slot], pivotSource)
                    } else {
                        slotSources[slot]
                    }
                }
                yield(false)
                return@sequence
            }
            slots.add(slot)
            next.add(replaced)
            yield(null)
        }
        for (i in next.indices) {
            val slot = slots[i]
            replace(slot, next[i])
            if (slotSources != null && pivotSource != null) {
                slotSources[slot] = mergeSortedAtomIds(slotSources[slot], pivotSource)
            }
        }
        affected.truncateTo(0)
        yield(true)
    }.iterator()

    private fun replace(slot: Int, polynomial: Polynomial) {
        val previous = polynomials[slot]
        polynomials[slot] = polynomial
        if (slot < atomCount) {
            for (variable in previous.variables) {
                arithmetic.step()
                pivots.changeOccurrences(variable, -1)
            }
        }
        for (variable in polynomial.variables) {
            arithmetic.step()
            if (slot < atomCount) pivots.changeOccurrences(variable, 1)
            if (variable !in previous.variables) byVariable[variable].add(slot)
        }
        if (!isEquation(slot)) return
        if (polynomial.variables.isEmpty()) pivots.remove(slot) else pivots.put(slot, polynomial)
    }
}
