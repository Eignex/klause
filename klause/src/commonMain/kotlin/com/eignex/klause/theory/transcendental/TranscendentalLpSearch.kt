package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.relaxation.EnvelopeInterval
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialBooleanRegion
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.theory.qfnra.PolynomialLpRelaxation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength

internal class TranscendentalLpSearch(
    private val source: TranscendentalProblem,
    private val condition: TranscendentalCondition,
    private val polynomial: PolynomialArithmetic,
    real: ExactRealArithmetic,
    private val control: ExecutionControl,
    private val remainingWork: () -> Long,
    strict: List<PolynomialRealFormula>,
    sourceFormula: TranscendentalFormula,
) : AutoCloseable {
    private val arithmetic = real.transcendental
    private val model = TranscendentalRelaxationModel(source.numericCount, real)
    private val formula = polynomial.execution.operation {
        val relaxed = polynomial.execution.handoff {
            model.formula(
                sourceFormula,
                substituteRationalEqualities = condition.objective?.hasNonrationalCutoff == true,
            )
        }
        val conditioned = condition.rational.apply(PolynomialRealFormula.And(listOf(relaxed) + strict),
            source.boolCount, source.numericCount, polynomial::step)
        PolynomialFormula.normalize(conditioned, polynomial)
    }
    private var active = polynomial.execution.operation {
        formula.conjunctiveAtoms(polynomial, Int.MAX_VALUE)?.let { Region(it, BooleanArray(source.boolCount)) }
    }
    private val regions = if (active == null) {
        polynomial.execution.iterator(formula.booleanRegions(polynomial))
    } else null
    private val pending = ArrayDeque<Map<Int, EnvelopeInterval>>().also {
        if (active != null) it.addLast(emptyMap())
    }
    private val pendingExact = ArrayDeque<Region>()
    private var exactTurn = false
    private var enumerationFinished = false
    private var scope: Scope? = null
    private var incomplete = false

    fun advance(
        accept: (List<BigFraction>, BooleanArray) -> TranscendentalWitness?,
        complete: (List<PolynomialAtom>, BooleanArray) -> TranscendentalPolynomialCompletion?,
    ): TranscendentalCheckResult? = try {
        advanceScope(accept, complete)
    } catch (_: PolynomialResourceLimit) {
        TranscendentalCheckResult.Unknown
    }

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
            pending.addLast(emptyMap())
            capture(next).also { active = it }
        }
        if (scope == null && pending.isEmpty()) {
            if (region.lpIncomplete && !region.exactFinished) {
                pendingExact.addLast(region)
                exactTurn = false
                return leaveRegion()
            }
            if (region.lpIncomplete) incomplete = true
            return finishRegion()
        }
        val window = advanceWindow(region)
        when (window) {
            WindowStep.Pending -> return null
            WindowStep.Refuted -> {
                retire()
                return if (pending.isEmpty() && !region.lpIncomplete) finishRegion() else null
            }
            is WindowStep.Point -> accept(window.point, region.bools)?.let {
                return TranscendentalCheckResult.Witness(it)
            }
            WindowStep.Unavailable -> Unit
        }
        when (val exact = advanceExact(region, complete)) {
            is TranscendentalCheckResult.Witness -> return exact
            TranscendentalCheckResult.Refuted -> return finishRegion()
            TranscendentalCheckResult.Unknown, null -> Unit
        }
        if (window is WindowStep.Point && refineWindow(window)) return null
        region.lpIncomplete = true
        retire()
        return null
    }

    private fun advanceWindow(region: Region): WindowStep = try {
        val current = scope ?: openScope(region, pending.removeLast())
        val solved = current?.lp?.solve()
        arithmetic.step()
        val point = solved?.exactPrimal
        when {
            solved.exactConflict() -> WindowStep.Refuted
            current == null || point == null -> WindowStep.Unavailable
            refineFixedArguments(current, point) -> WindowStep.Pending
            else -> WindowStep.Point(current, point)
        }
    } catch (_: PolynomialResourceLimit) {
        WindowStep.Unavailable
    }

    private fun refineWindow(window: WindowStep.Point): Boolean = try {
        refine(window.scope, window.point)
    } catch (_: PolynomialResourceLimit) {
        false
    }

    private fun advanceExact(
        region: Region,
        complete: (List<PolynomialAtom>, BooleanArray) -> TranscendentalPolynomialCompletion?,
    ): TranscendentalCheckResult? {
        if (region.exactFinished) return TranscendentalCheckResult.Unknown
        val cursor = region.exact ?: complete(region.atoms, region.bools).also { region.exact = it }
        val result = if (cursor == null) TranscendentalCheckResult.Unknown else cursor.advance() ?: return null
        region.close()
        return result
    }

    private fun advanceDeferred(
        complete: (List<PolynomialAtom>, BooleanArray) -> TranscendentalPolynomialCompletion?,
    ): TranscendentalCheckResult? {
        val region = pendingExact.first()
        val exact = advanceExact(region, complete)
        pendingExact.removeFirst()
        when (exact) {
            null -> pendingExact.addLast(region)
            is TranscendentalCheckResult.Witness -> return exact
            TranscendentalCheckResult.Unknown -> incomplete = true
            TranscendentalCheckResult.Refuted -> Unit
        }
        return terminal()
    }

    private fun finishRegion(): TranscendentalCheckResult? {
        active?.close()
        return leaveRegion()
    }

    private fun leaveRegion(): TranscendentalCheckResult? {
        retire()
        pending.clear()
        active = null
        if (regions == null) enumerationFinished = true
        return terminal()
    }

    private fun terminal(): TranscendentalCheckResult? =
        if (enumerationFinished && pendingExact.isEmpty() && active == null) finished() else null

    private fun finished() = if (incomplete) TranscendentalCheckResult.Unknown else TranscendentalCheckResult.Refuted

    private fun openScope(region: Region, window: Map<Int, EnvelopeInterval>): Scope? {
        val lp = polynomial.execution.operation {
            PolynomialLpRelaxation.prepare(region.atoms, model.numericCount, polynomial, control,
                window, requireProducts = false, remainingWork = remainingWork)
        } ?: return null
        return Scope(lp, window).also {
            scope = it
            seedFixedRanges(lp)
        }
    }

    private fun capture(region: PolynomialBooleanRegion): Region {
        val atoms = region.atoms.map { (id, positive) ->
            arithmetic.step()
            val atom = formula.atoms[id]
            if (positive) atom else atom.complemented()
        }
        val bools = BooleanArray(source.boolCount) { region.bools[it] ?: condition.rational.bools[it] ?: false }
        return Region(atoms, bools)
    }

    private fun refine(current: Scope, point: List<BigFraction>): Boolean {
        val rows = ArrayList<ExactRationalInequality>()
        var spatial: Pair<Int, BigFraction>? = null
        val missingBounds = LinkedHashSet<Int>()
        for (application in model.functions) {
            arithmetic.step()
            val interval = current.lp.interval(application.argument)
            if (interval.lower != null && interval.lower == interval.upper) continue
            val cut = cut(current, application, interval, point) ?: continue
            rows.addAll(cut.rows)
            if (spatial == null) spatial = cut.split
            if (cut.needsBounds && application.argument !in current.queriedBounds) missingBounds += application.argument
        }
        if (rows.isNotEmpty() && current.lp.append(rows)) return true
        if (polynomial.execution.operation { current.lp.refine(point) }) return true
        if (missingBounds.any { tighten(current, it) }) return true
        val split = integerSplit(current.lp, point)
            ?: spatial?.let { (column, middle) -> Split(column, middle, middle) }
            ?: current.lp.split(point)?.let { (column, middle) -> Split(column, middle, middle) }
            ?: return false
        if (!split.lowerUpper.fitsLp() || !split.upperLower.fitsLp()) return false
        val old = current.window[split.column] ?: EnvelopeInterval()
        polynomial.matrixCells(1, pending.sumOf { it.size.toLong() } + 2L * (current.window.size + 1))
        if (old.upper == null || split.upperLower <= old.upper) {
            pending.addLast(current.window + (split.column to old.copy(lower = split.upperLower)))
        }
        if (old.lower == null || split.lowerUpper >= old.lower) {
            pending.addLast(current.window + (split.column to old.copy(upper = split.lowerUpper)))
        }
        retire()
        return true
    }

    private fun refineFixedArguments(current: Scope, point: List<BigFraction>): Boolean {
        val rows = ArrayList<ExactRationalInequality>()
        for (application in model.functions) {
            arithmetic.step()
            val interval = current.lp.interval(application.argument)
            if (interval.lower != null && interval.lower == interval.upper) {
                cut(current, application, interval, point)?.let { rows.addAll(it.rows) }
            }
        }
        return rows.isNotEmpty() && current.lp.append(rows)
    }

    private fun seedFixedRanges(lp: PolynomialLpRelaxation) {
        for (application in model.functions) {
            arithmetic.step()
            val interval = lp.interval(application.argument)
            if (interval.lower == null || interval.lower != interval.upper) continue
            val range = try {
                arithmetic.execution.operation {
                    TranscendentalLpEnvelope(application, arithmetic, interval, positive = true).fixedRange()
                }
            } catch (_: TranscendentalResourceLimit) {
                null
            }
            if (range != null && !lp.narrow(application.result, range)) return
        }
    }

    private fun cut(
        current: Scope,
        application: TranscendentalApplication,
        interval: EnvelopeInterval,
        point: List<BigFraction>,
    ): TranscendentalCut? = try {
        arithmetic.execution.operation {
            TranscendentalLpEnvelope(application, arithmetic, interval,
                current.lp.positive(application.argument)).refine(point)
        }
    } catch (_: TranscendentalResourceLimit) {
        null
    }

    private fun tighten(current: Scope, column: Int): Boolean {
        current.queriedBounds.add(column)
        val interval = current.lp.interval(column)
        val lower = if (interval.lower == null) current.lp.solve(column) else null
        val upper = if (interval.upper == null && !lower.exactConflict()) current.lp.solve(column, upper = true)
        else null
        arithmetic.step()
        if (lower.exactConflict() || upper.exactConflict()) {
            retire()
            return true
        }
        val proved = EnvelopeInterval(lower?.lowerBound, upper?.lowerBound?.negated())
        if (proved.lower == null && proved.upper == null) return false
        return current.lp.narrow(column, proved)
    }

    private fun integerSplit(lp: PolynomialLpRelaxation, point: List<BigFraction>): Split? {
        for (id in source.integerCoordinates) {
            arithmetic.step()
            val value = point[id]
            if (value.den == BIG_ONE) continue
            val interval = lp.interval(id)
            if (interval.lower == null || interval.upper == null) continue
            val ceiling = BigFraction.of(value.ceilInteger(), BIG_ONE)
            return Split(id, arithmetic.add(ceiling, BigFraction.MINUS_ONE), ceiling)
        }
        return null
    }

    private fun retire() {
        scope?.lp?.close()
        scope = null
    }

    override fun close() {
        retire()
        active?.close()
        active = null
        pendingExact.forEach { it.close() }
        pendingExact.clear()
        pending.clear()
    }

    private fun BigFraction.fitsLp(): Boolean = num.magnitudeBitLength() <= 4096 && den.magnitudeBitLength() <= 4096

    private fun CertifiedLpResult?.exactConflict(): Boolean = this != null &&
        (boundConflict != null || rationalConflict != null || farkasRay != null)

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

    private sealed interface WindowStep {
        data object Pending : WindowStep
        data object Refuted : WindowStep
        data object Unavailable : WindowStep
        class Point(val scope: Scope, val point: List<BigFraction>) : WindowStep
    }

    private class Scope(val lp: PolynomialLpRelaxation, val window: Map<Int, EnvelopeInterval>) {
        val queriedBounds = HashSet<Int>()
    }
    private class Split(val column: Int, val lowerUpper: BigFraction, val upperLower: BigFraction)
}
