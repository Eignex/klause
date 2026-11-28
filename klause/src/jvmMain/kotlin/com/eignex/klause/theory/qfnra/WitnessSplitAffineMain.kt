package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import java.io.File

fun main(arguments: Array<String>) {
    require(arguments.size == 3)
    val started = System.nanoTime()
    val timeLimit = arguments[1].toLong() * 1_000_000L
    val cancellation = ExecutionControl { System.nanoTime() - started >= timeLimit }
    val source = SmtLibPolynomial.parse(File(arguments[0]).readText(), cancellation)
    val maximumWork = arguments[2].toLong()
    var lastPoint: QfNraAssignment? = null
    var completed = 0
    var totalWork = 0L
    repeat(64) {
        val (point, work) = measureAffineQuery(source, cancellation, maximumWork)
        completed += if (point != null) 1 else 0
        totalWork += work
        lastPoint = point
    }
    val point = lastPoint
    if (point == null) {
        println("unknown")
    } else {
        println("sat")
        println("(")
        for ((name, id) in source.realVarNames) {
            val value = checkNotNull(point.realValue(id).rational)
            val numerator = value.num.toString()
            val signed = if (numerator.startsWith('-')) "(- ${numerator.drop(1)})" else numerator
            val text = if (value.den.toString() == "1") signed else "(/ $signed ${value.den})"
            println("  (define-fun $name () Real $text)")
        }
        println(")")
    }
    println("; nraWork=$totalWork")
    println("; completedAffineQueries=$completed")
    println("; nodes=0")
}

private fun measureAffineQuery(
    source: SmtLibPolynomialProblem,
    cancellation: ExecutionControl,
    maximumWork: Long,
): Pair<QfNraAssignment?, Long> {
    val work = QfNraWork(QfNraParams(cancellation, maximumWork))
    val arithmetic = PolynomialArithmetic(work).also { work.execution = it.execution }
    val formula = PolynomialFormula.normalize(source.formula, arithmetic)
    val guides = checkNotNull(formula.conjunctiveAtoms(arithmetic, 128))
    val counts = guides.map { it.polynomial.terms.size }
    val seed = List(source.realCount) { BigFraction.ZERO }
    val point = measureWitnessSplit(WitnessSplitPhase.PROBE, work) {
        work.probe {
            work.coupled {
                WitnessProbe(formula, source.boolCount, arithmetic, AlgebraicArithmetic(arithmetic), work)
                    .coupled(guides, seed, emptyMap(), atomTermCounts = counts)
            }
        }
    }
    return point to work.spentWork
}
