package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.remap
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.klause.lowering.algebraicFixing
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.klause.util.work.RetainedArithmeticCursor
import com.eignex.klause.util.work.awaitNext
import com.eignex.klause.util.work.awaitResult
import com.eignex.util.numbers.saturatedAdd

@InternalKlauseApi
fun preparePolynomialObjectiveImage(
    formula: PolynomialRealFormula,
    objective: PolynomialExpression,
    boolCount: Int,
    realCount: Int,
    params: QfNraParams = QfNraParams(),
    condition: PolynomialCondition = PolynomialCondition(),
): RetainedArithmeticCursor<PolynomialObjectiveExecution> = RetainedArithmeticCursor { own ->
    sequence {
        val work = ObjectiveImageWork(params)
        val arithmetic = PolynomialArithmetic(work, params.polynomialLimits).also {
            work.execution = it.execution
        }
        val algebraic = AlgebraicArithmetic(arithmetic)
        val decided = try {
            arithmetic.step()
            require(realCount < Int.MAX_VALUE)
            val conditioned = condition.apply(formula, boolCount, realCount, arithmetic::step)
            val fixed = condition.lower.filter { (id, value) ->
                arithmetic.step()
                condition.upper[id] == value
            }.entries.associate { (id, value) ->
                arithmetic.step()
                id + 1 to value
            }
            PolynomialRealFormula.Atom(objective, PolynomialRelation.EQ, objective)
                .requireVariableCounts(boolCount, realCount, arithmetic::step)
            conditioned.requireVariableCounts(boolCount, realCount, arithmetic::step)
            val originalObjective = expandedPolynomial(objective, arithmetic)
            val remap = VarRemap(
                IntArray(boolCount) {
                    arithmetic.step()
                    it
                }, intArrayOf(),
                IntArray(realCount) {
                    arithmetic.step()
                    it + 1
                },
            )
            val imageVariable = PolynomialExpression.Variable(SourceRealId(0))
            val shiftedObjective = objective.remap(remap)
            val image = PolynomialRealFormula.And(listOf(
                conditioned.remap(remap),
                PolynomialRealFormula.Atom(imageVariable, PolynomialRelation.EQ, shiftedObjective),
            ))
            arithmetic.step()
            val normalized = PolynomialFormula.normalize(image, arithmetic, fixed)
            val projection = awaitResult(PolynomialProjection.prepare(
                normalized.atoms.map { it.polynomial }, realCount + 1, arithmetic,
            ))
            work.projected = projection.polynomialCount
            val boundaries = mutableListOf<AlgebraicReal>()
            for (polynomial in projection.polynomials(0)) {
                arithmetic.step()
                val specialized = algebraic.specialize(polynomial, 0, emptyMap())
                if (!specialized.isZero) boundaries.addAll(awaitResult(algebraic.prepareRoots(specialized)))
            }
            val roots = sortedDistinct(boundaries, algebraic, arithmetic)
            var result: PolynomialObjectiveResult? = null
            for (cell in 0..2 * roots.size) {
                arithmetic.step()
                val root = cell / 2
                val value = algebraic.cellSample(roots, cell)
                val query = PolynomialRealFormula.And(listOf(
                    image, algebraicFixing(imageVariable, value, arithmetic::step),
                ))
                val fixing = value.rational?.let {
                    PolynomialCondition(lower = fixed + (0 to it), upper = fixed + (0 to it))
                } ?: PolynomialCondition(lower = fixed, upper = fixed)
                val fibre = QfNraQuery(query, boolCount, realCount + 1, params.copy(
                    cancellation = work, maximumWork = null,
                ), fixing)
                own(fibre)
                val checked = awaitNext { fibre.next() }
                own(null)
                work.projected = saturatedAdd(work.projected, checked.stats.projectedPolynomials)
                work.lifted = saturatedAdd(work.lifted, checked.stats.liftedCells)
                when (checked) {
                    is QfNraResult.Unknown -> {
                        result = PolynomialObjectiveResult.Unknown(checked.resource)
                        break
                    }
                    is QfNraResult.Unsatisfiable -> continue
                    is QfNraResult.Satisfiable -> {
                        yield(null)
                        check(algebraic.compare(checked.assignment.realValue(0), value) == 0)
                        val assignment = QfNraAssignment(checked.assignment.bools, checked.assignment.reals.drop(1))
                        val coordinates = (0 until realCount).associateWith {
                            arithmetic.step()
                            assignment.realValue(it)
                        }
                        val original = PolynomialFormula.normalize(conditioned, arithmetic)
                        val sourceAtoms = IntArray(original.atoms.size)
                        for (index in sourceAtoms.indices) {
                            arithmetic.step()
                            val atom = original.atoms[index]
                            val sign = algebraic.sign(algebraic.evaluate(atom.polynomial, coordinates))
                            sourceAtoms[index] = if (atom.holds(sign)) {
                                PolynomialFormula.TRUE
                            } else
                                PolynomialFormula.FALSE
                            if ((index + 1) % 64 == 0) yield(null)
                        }
                        val sourceBools = IntArray(boolCount) {
                            arithmetic.step()
                            if (assignment.boolValue(it)) PolynomialFormula.TRUE else PolynomialFormula.FALSE
                        }
                        check(original.truth(sourceBools, sourceAtoms, arithmetic) == PolynomialFormula.TRUE)
                        check(algebraic.compare(algebraic.evaluate(originalObjective, coordinates), value) == 0)
                        arithmetic.step()
                        result = when {
                            cell and 1 != 0 -> PolynomialObjectiveResult.Minimum(
                                assignment, checked.assignment.realValue(0), attained = true,
                            )
                            cell == 0 -> PolynomialObjectiveResult.Unbounded(assignment)
                            else -> PolynomialObjectiveResult.Minimum(assignment, roots[root - 1], attained = false)
                        }
                        break
                    }
                }
            }
            arithmetic.step()
            result ?: PolynomialObjectiveResult.Infeasible
        } catch (_: PolynomialInterrupted) {
            PolynomialObjectiveResult.Unknown()
        } catch (stop: PolynomialResourceLimit) {
            PolynomialObjectiveResult.Unknown(stop.resource)
        }
        yield(PolynomialObjectiveExecution(decided, work.snapshot()))
    }.iterator()
}

private class ObjectiveImageWork(params: QfNraParams) : ArithmeticBudget(params.cancellation, params.maximumWork) {
    var projected: Long = 0
    var lifted: Long = 0
    fun snapshot(): QfNraStats = QfNraStats(projected, lifted, spent)
}
