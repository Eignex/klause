package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.SpatialBnbAdapter
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialOpNode
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.theory.qfnra.ExactPolynomialGraphBuild
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialBooleanRegion
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.theory.qfnra.buildExactPolynomialGraph
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/**
 * Cooperative exact spatial B&B driver for [TranscendentalTheoryService] built on the shared
 * [BnbEngine] + exact [SpatialBnbAdapter] + [com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable],
 * interleaved one node per turn with exact polynomial CAD completion per Boolean region.
 */
internal class TranscendentalLpSearch(
    private val source: TranscendentalProblem,
    private val condition: TranscendentalCondition,
    private val polynomial: PolynomialArithmetic,
    real: ExactRealArithmetic,
    private val control: ExecutionControl,
    @Suppress("UnusedPrivateProperty") private val remainingWork: () -> Long,
    strict: List<PolynomialRealFormula>,
    sourceFormula: TranscendentalFormula,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) : AutoCloseable {
    private val arithmetic = real.transcendental
    private val model = TranscendentalRelaxationModel(source.numericCount, real)
    private val integerCols = source.integerCoordinates.toSet()
    private val formula = polynomial.execution.operation {
        val relaxed = polynomial.execution.handoff {
            model.formula(
                sourceFormula,
                substituteRationalEqualities = condition.objective?.hasNonrationalCutoff == true,
            )
        }
        val conditioned = condition.rational.apply(
            PolynomialRealFormula.And(listOf(relaxed) + strict),
            source.boolCount,
            source.numericCount,
            polynomial::step,
        )
        PolynomialFormula.normalize(conditioned, polynomial)
    }
    private var active = polynomial.execution.operation {
        formula.conjunctiveAtoms(polynomial, Int.MAX_VALUE)?.let { Region(it, BooleanArray(source.boolCount)) }
    }
    private val regions = if (active == null) {
        polynomial.execution.iterator(formula.booleanRegions(polynomial))
    } else null
    private val pendingExact = ArrayDeque<Region>()
    private var exactTurn = false
    private var enumerationFinished = false
    private var adapter: SpatialBnbAdapter? = null
    private var engine: BnbEngine? = null
    private var acceptedWitness: TranscendentalWitness? = null
    private var regionOpened = false
    private var regionNodes = 0
    private var incomplete = false

    fun advance(
        accept: (List<BigFraction>, BooleanArray) -> TranscendentalWitness?,
        complete: (List<PolynomialAtom>, BooleanArray) -> TranscendentalPolynomialCompletion?,
    ): TranscendentalCheckResult? = try {
        advanceScope(accept, complete)
    } catch (_: PolynomialResourceLimit) {
        TranscendentalCheckResult.Unknown
    } catch (_: TranscendentalResourceLimit) {
        TranscendentalCheckResult.Unknown
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun advanceScope(
        accept: (List<BigFraction>, BooleanArray) -> TranscendentalWitness?,
        complete: (List<PolynomialAtom>, BooleanArray) -> TranscendentalPolynomialCompletion?,
    ): TranscendentalCheckResult? {
        arithmetic.step()
        if (pendingExact.isNotEmpty() && (exactTurn || enumerationFinished)) {
            exactTurn = false
            return advanceDeferred(complete)
        }
        exactTurn = true
        val region = active ?: run {
            if (regions?.hasNext() != true) {
                enumerationFinished = true
                return terminal()
            }
            val next = regions.next() ?: return null
            regionOpened = false
            capture(next).also { active = it }
        }
        if (!regionOpened) {
            regionOpened = true
            when (openRegionSpatialBnb(region, accept)) {
                RegionOpenOutcome.READY -> Unit
                RegionOpenOutcome.INFEASIBLE -> return finishRegion()
                RegionOpenOutcome.UNAVAILABLE -> return abandonLp(region)
            }
        }
        val currentEngine = engine
        if (currentEngine != null) {
            acceptedWitness = null
            val term = currentEngine.runSlice(control, Long.MAX_VALUE, 1L)
            regionNodes++
            acceptedWitness?.let { return TranscendentalCheckResult.Witness(it) }
            when {
                term is BnbTerminal.Optimal -> {
                    val w = term.witness as? TranscendentalWitness
                    if (w != null) return TranscendentalCheckResult.Witness(w)
                }
                term == BnbTerminal.Infeasible -> return finishRegion()
                term == null && regionNodes < MAX_REGION_LP_NODES -> {
                    when (val exact = advanceExact(region, complete)) {
                        is TranscendentalCheckResult.Witness -> return exact
                        TranscendentalCheckResult.Refuted -> return finishRegion()
                        TranscendentalCheckResult.Unknown, null -> return null
                    }
                }
                else -> {
                    retire()
                    return abandonLp(region)
                }
            }
        }
        when (val exact = advanceExact(region, complete)) {
            is TranscendentalCheckResult.Witness -> return exact
            TranscendentalCheckResult.Refuted -> return finishRegion()
            TranscendentalCheckResult.Unknown, null -> Unit
        }
        if (region.exactFinished) {
            if (region.lpIncomplete) incomplete = true
            return finishRegion()
        }
        return null
    }

    private enum class RegionOpenOutcome { READY, INFEASIBLE, UNAVAILABLE }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun openRegionSpatialBnb(
        region: Region,
        accept: (List<BigFraction>, BooleanArray) -> TranscendentalWitness?,
    ): RegionOpenOutcome {
        retire()
        regionNodes = 0
        val baseBuilt = polynomial.execution.operation {
            buildExactPolynomialGraph(
                atoms = region.atoms,
                variables = model.numericCount,
                arithmetic = polynomial,
                integerColumns = integerCols,
                requireProducts = false,
            )
        }
        val baseGraph = when (baseBuilt) {
            is ExactPolynomialGraphBuild.Infeasible -> return RegionOpenOutcome.INFEASIBLE
            ExactPolynomialGraphBuild.Unsupported -> return RegionOpenOutcome.UNAVAILABLE
            is ExactPolynomialGraphBuild.Ready -> baseBuilt.graph
        }
        val extraOps = ArrayList<SpatialOpNode>(model.functions.size)
        for (app in model.functions) {
            val col = baseGraph.columns[app.argument]
            val inDomain = when (app.function) {
                TranscendentalFunction.LOG -> col.exactLower != null &&
                    (col.exactLower.signum() > 0 || (col.exactLower.isZero && col.strictLower))
                TranscendentalFunction.ASIN, TranscendentalFunction.ACOS ->
                    col.exactLower != null && col.exactLower >= BigFraction.MINUS_ONE &&
                        col.exactUpper != null && col.exactUpper <= BigFraction.ONE
                else -> true
            }
            if (app.requiresDefinedness || inDomain) {
                extraOps.add(
                    SpatialOpNode(
                        baseGraph.ops.size + extraOps.size,
                        app.function.toNonlinearOperator(),
                        intArrayOf(app.argument),
                        app.result,
                    ),
                )
            }
        }
        val graph = if (extraOps.isEmpty()) baseGraph else SpatialExpressionGraph(
            baseGraph.columns,
            baseGraph.linearRows,
            baseGraph.ops + extraOps,
            baseGraph.objective,
            baseGraph.guardedRows,
        )
        val checker = SpatialWitnessChecker { _, exactPoint, _ ->
            if (exactPoint != null) {
                val witness = accept(exactPoint.subList(0, source.numericCount), region.bools)
                if (witness != null) {
                    acceptedWitness = witness
                    return@SpatialWitnessChecker SpatialWitnessOutcome.Accepted(0.0, BigFraction.ZERO, witness)
                }
            }
            SpatialWitnessOutcome.Rejected
        }
        val opened = SpatialBnbAdapter.open(
            graph = graph,
            config = SpatialBnbConfig(
                numericalMode = false,
                satisfactionOnly = true,
                maxTangentRoundsPerNode = 1,
                pointOnlyTranscendentalFbbt = true,
                lazyTranscendentalEstimators = true,
                tuning = bnbTuning,
                lpEngineTuning = lpEngineTuning,
            ),
            witnessChecker = checker,
            solveContext = LpSolveContext.Production.copy(tuning = lpEngineTuning),
            exactArithmetic = arithmetic,
            stop = control,
        ) ?: return RegionOpenOutcome.UNAVAILABLE
        adapter = opened
        engine = BnbEngine(opened, BnbConfig(boundPruningTolerance = 0.0, tuning = bnbTuning))
        return RegionOpenOutcome.READY
    }

    private fun capture(region: PolynomialBooleanRegion): Region {
        val bools = BooleanArray(source.boolCount) { condition.rational.bools[it] ?: false }
        for ((id, truth) in region.bools) bools[id] = truth
        val atoms = polynomial.execution.operation {
            region.atoms.map { (id, truth) ->
                polynomial.step()
                formula.atoms[id].let { if (truth) it else it.complemented() }
            }
        }
        return Region(atoms, bools)
    }

    private fun advanceExact(
        region: Region,
        complete: (List<PolynomialAtom>, BooleanArray) -> TranscendentalPolynomialCompletion?,
    ): TranscendentalCheckResult? {
        if (region.exactFinished) return null
        val completion = region.exact ?: complete(region.atoms, region.bools)?.also { region.exact = it }
            ?: run {
                region.exactFinished = true
                return TranscendentalCheckResult.Unknown
            }
        val result = completion.advance() ?: return null
        region.close()
        return result
    }

    private fun advanceDeferred(
        complete: (List<PolynomialAtom>, BooleanArray) -> TranscendentalPolynomialCompletion?,
    ): TranscendentalCheckResult? {
        val region = pendingExact.removeFirst()
        return when (val result = advanceExact(region, complete)) {
            is TranscendentalCheckResult.Witness -> {
                region.close()
                result
            }
            TranscendentalCheckResult.Refuted -> {
                region.close()
                if (enumerationFinished) terminal() else null
            }
            TranscendentalCheckResult.Unknown -> {
                region.close()
                incomplete = true
                if (enumerationFinished) terminal() else null
            }
            null -> {
                pendingExact.addLast(region)
                null
            }
        }
    }

    // Leaves the region to the exact search alone, or closes it undecided when that search has ended.
    private fun abandonLp(region: Region): TranscendentalCheckResult? {
        region.lpIncomplete = true
        if (!region.exactFinished) {
            pendingExact.addLast(region)
            exactTurn = false
            return leaveRegion()
        }
        incomplete = true
        return finishRegion()
    }

    private fun leaveRegion(): TranscendentalCheckResult? {
        retire()
        active = null
        regionOpened = false
        if (regions == null) enumerationFinished = true
        return terminal()
    }

    private fun finishRegion(): TranscendentalCheckResult? {
        retire()
        active?.close()
        active = null
        regionOpened = false
        return if (regions == null) terminal() else null
    }

    private fun terminal(): TranscendentalCheckResult? {
        if (active != null || pendingExact.isNotEmpty()) return null
        return if (incomplete) TranscendentalCheckResult.Unknown else TranscendentalCheckResult.Refuted
    }

    private fun retire() {
        adapter?.close()
        adapter = null
        engine = null
    }

    override fun close() {
        retire()
        active?.close()
        active = null
        pendingExact.forEach { it.close() }
        pendingExact.clear()
    }

    private class Region(val atoms: List<PolynomialAtom>, val bools: BooleanArray) {
        var exact: TranscendentalPolynomialCompletion? = null
        var exactFinished = false
        var lpIncomplete = false

        fun close() {
            exact?.close()
            exact = null
            exactFinished = true
        }
    }
}
