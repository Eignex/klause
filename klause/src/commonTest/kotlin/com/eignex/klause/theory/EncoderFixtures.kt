package com.eignex.klause.theory

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.solver.pipeline.linear.OpenExactNeighborhood
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertTrue

// Keeps the built-in encoder unless `wraps` holds for it; there, the installation runs `install` around it.
internal fun wrappedEncoders(
    wraps: (factor: Factor, target: EncodingTarget, selected: Encoder) -> Boolean,
    support: (Encoder) -> EncoderSupport = { EncoderSupport.EQUIVALENT },
    install: (selected: Encoder, view: Factor, encoding: TheoryEncoding) -> EncoderDecline?,
): FactorProjectionProviders = FactorProjectionProviders(
    encoder = EncoderProvider { factor, target ->
        val selected = BuiltInEncoderProvider.select(factor, target)
        if (!wraps(factor, target, selected)) {
            selected
        } else {
            Encoder(support(selected)) { view, encoding -> install(selected, view, encoding) }
        }
    },
)

// Installs through `install` where `replaces` holds, without selecting the built-in encoder there.
internal fun replacedEncoders(
    replaces: (factor: Factor, target: EncodingTarget) -> Boolean,
    support: EncoderSupport = EncoderSupport.EQUIVALENT,
    install: (view: Factor, encoding: TheoryEncoding) -> EncoderDecline?,
): FactorProjectionProviders = FactorProjectionProviders(
    encoder = EncoderProvider { factor, target ->
        if (!replaces(factor, target)) {
            BuiltInEncoderProvider.select(factor, target)
        } else {
            Encoder(support, installer = install)
        }
    },
)

internal fun affine(vararg terms: EncodingLinearTerm) = EncodingAffineExpression(terms.asList())

// Searches the source Booleans and theory choices, and is exhausted when the initial propagation conflicts.
internal fun ComponentPlan.solveSource(source: Problem, cpDomains: Map<Int, IntDomain> = emptyMap()): SearchResult =
    search(source, cpDomains).use {
        if (it.session.initialize() is ComponentResult.Conflict) {
            SearchResult.Exhausted
        } else {
            it.session.solve(source.numBoolVars)
        }
    }

// Checks the neighborhood where the given Booleans and the given columns are fixed.
internal fun OpenExactNeighborhood.checkAt(
    booleans: Map<Int, Boolean> = emptyMap(),
    point: Map<Int, BigFraction> = emptyMap(),
    stop: ExecutionControl = ExecutionControl.Never,
): NeighborhoodResult = check(NeighborhoodCondition(booleans, point, point), stop)

// The truth value of the formula at a point that fixes every variable of its atoms.
internal fun truthAt(formula: PolynomialRealFormula, fixed: Map<Int, Long>, bools: IntArray = intArrayOf()): Int {
    val arithmetic = PolynomialArithmetic()
    val exact = fixed.mapValues { BigFraction.ofLong(it.value) }
    val normalized = PolynomialFormula.normalize(formula, arithmetic, exact)
    val signs = normalized.atoms.map { atom ->
        assertTrue(atom.polynomial.variables.isEmpty())
        val coefficient = atom.polynomial.terms.singleOrNull()?.coefficient ?: BigFraction.ZERO
        val sign = coefficient.compareTo(BigFraction.ZERO)
        if (atom.holds(sign)) PolynomialFormula.TRUE else PolynomialFormula.FALSE
    }.toIntArray()
    return normalized.truth(bools, signs, arithmetic)
}
