package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticSourceDefinition.Atan2
import com.eignex.klause.ir.QuadraticSourceDefinition.Circular
import com.eignex.klause.ir.QuadraticSourceDefinition.Exponential
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.relaxation.NumericalEnvelopeInterval
import com.eignex.klause.lp.relaxation.NumericalEnvelopeResult
import com.eignex.klause.util.ExecutionControl

// Boolean conditioning provides the regional formula. Only the float frontier decides its arithmetic.
internal class NumericalPolynomialSearch(
    private val service: PolynomialTheoryService,
    private val arithmetic: PolynomialArithmetic,
    private val control: ExecutionControl,
    private val observer: LpCertificationObserver?,
    private val enterNode: () -> Boolean,
    private val remainingWork: () -> Long?,
    private val exponentials: List<Exponential> = emptyList(),
    private val circulars: List<Circular> = emptyList(),
    private val angles: List<Atan2> = emptyList(),
) {
    fun search(
        bools: Map<Int, Boolean>,
        boxes: List<NumericalEnvelopeInterval>,
        costs: DoubleArray,
        constant: Double,
        accept: (DoubleArray) -> Boolean,
        canClose: (Double) -> Boolean,
        objectiveGap: (Double) -> Double,
        integerPins: Map<Int, Long> = emptyMap(),
        acceptRay: ((NumericalEnvelopeResult.Recession) -> Boolean)? = null,
    ): NumericalPolynomialCompletion {
        val conditioned = PolynomialBooleanCondition.apply(service.formula, bools, arithmetic::step, integerPins)
        val formula = PolynomialFormula.normalize(conditioned, arithmetic, sharePredicates = false)
        val regions = formula.booleanRegions(arithmetic, arithmeticPruning = false)
        var undecided = false
        while (regions.hasNext()) {
            if (control()) return NumericalPolynomialCompletion.UNDECIDED
            val region = regions.next() ?: continue
            val atoms = region.atoms.map { (id, positive) ->
                arithmetic.step()
                formula.atoms[id].let { if (positive) it else it.complemented() }
            }
            for (alternative in sides(atoms)) {
                if (control()) return NumericalPolynomialCompletion.UNDECIDED
                val envelope = NumericalPolynomialEnvelope.prepare(
                    alternative, service.realCount, arithmetic, exponentials, circulars, angles,
                )
                if (envelope == null) {
                    undecided = true
                    continue
                }
                val frontier = NumericalPolynomialFrontier(
                    envelope, arithmetic, control, observer, enterNode, remainingWork,
                )
                when (val completion = frontier.search(boxes, costs, constant, accept, canClose, objectiveGap,
                    acceptRay)) {
                    NumericalPolynomialCompletion.WITNESS, NumericalPolynomialCompletion.UNBOUNDED -> return completion
                    NumericalPolynomialCompletion.UNDECIDED -> undecided = true
                    NumericalPolynomialCompletion.EXHAUSTED -> Unit
                }
            }
        }
        return if (undecided || control()) NumericalPolynomialCompletion.UNDECIDED else
            NumericalPolynomialCompletion.EXHAUSTED
    }

    private fun sides(atoms: List<PolynomialAtom>): Sequence<List<PolynomialAtom>> = sequence {
        val disequalities = atoms.indices.filter { atoms[it].relation == PolynomialRelation.NE }
        val sides = BooleanArray(disequalities.size)
        val current = atoms.toMutableList()
        for (index in disequalities) {
            arithmetic.step()
            current[index] = atoms[index].copy(relation = PolynomialRelation.LT)
        }
        while (true) {
            arithmetic.step()
            yield(current)
            var cursor = sides.lastIndex
            while (cursor >= 0 && sides[cursor]) {
                arithmetic.step()
                sides[cursor] = false
                val index = disequalities[cursor--]
                current[index] = atoms[index].copy(relation = PolynomialRelation.LT)
            }
            if (cursor < 0) break
            sides[cursor] = true
            val index = disequalities[cursor]
            current[index] = atoms[index].copy(relation = PolynomialRelation.GT)
        }
    }
}
