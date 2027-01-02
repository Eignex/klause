package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// The values a session gives what the script declares.
internal class SmtModelParts(
    val declarations: List<Pair<SmtSourceDeclaration, SmtValue>>,
    val captured: Map<String, SmtValue>,
    // The irrational numbers among the captured values.
    val authorities: Map<SmtValue.Real, ExactRealValue>,
    val freeSorts: Map<String, Int>,
    val datatypes: SmtDatatypes,
)

// render() avoids scope normalization and ignores the solve deadline so get-model remains available after check-sat
// emits sat. Once its parts are read, the model holds nothing of the session it came from.
internal class SmtCapturedModel(
    capture: () -> SmtModelParts,
    private val modelCommands: () -> List<SExpr.SList>,
    private val cancellation: ExecutionControl,
) : SmtSessionModel, IncrementalAbstractModel {
    private val parts by lazy(capture)
    private val sourceModel by lazy { SmtSourceModel(parts.declarations) }
    private val fixed by lazy { interpretation(cancellation) }

    val model: SmtSourceModel get() = sourceModel

    fun partsSnapshot(): SmtModelParts = parts

    fun under(control: ExecutionControl): SmtSessionModel = interpretation(control)

    fun values(control: ExecutionControl): SmtModelValues =
        SmtRetainedValues(parts.captured, parts.freeSorts, parts.datatypes, control, parts.authorities)

    private fun interpretation(control: ExecutionControl): SmtFixedModel {
        val retained = SmtRetainedValues(parts.captured, parts.freeSorts, parts.datatypes, control, parts.authorities)
        return SmtFixedModel(modelCommands(), sourceModel, retained, control)
    }

    // The position of the first of these closed terms that the model makes false, so that a mistake in lowering, search
    // or model reconstruction cannot pass as `sat`. A term the model gives no value and an interrupted evaluation
    // refute nothing.
    fun refutingTerm(terms: List<SExpr>, stop: ExecutionControl): Int? = try {
        val checked = interpretation(cancellation or stop)
        terms.indices.firstOrNull { checked.truth(terms[it]) == false }
    } catch (_: SmtLibIncrementalBackend.Bailout) {
        null
    } catch (_: PolynomialSourceInterrupted) {
        null
    } catch (_: UnsupportedSmtException) {
        null
    } catch (_: IllegalStateException) {
        // An interruption, or a term the captured assignment gives no value.
        null
    }

    override fun render(): String = sourceModel.sessionText()
    override fun evaluate(term: SExpr): String = fixed.evaluate(term)
    override fun abstractValues(): Map<String, SmtSort> = fixed.abstractValues()
    override fun syncAbstractValues(synced: Int, accept: (String, SmtSort) -> Unit): Int =
        fixed.syncAbstractValues(synced, accept)
    override fun withRecursiveDefinitions(source: List<SExpr>): SmtSessionModel? =
        fixed.withRecursiveDefinitions(source)
}

// Checks what a session finds for one query against the source of that query, and keeps the last model that holds.
internal class SmtModelAdmission(
    private val backend: SmtLibIncrementalBackend,
    asserted: () -> List<SExpr>,
    private val assumptions: List<SExpr>,
    private val modelCommands: () -> List<SExpr.SList>,
    private val stop: ExecutionControl,
) {
    private val asserted by lazy(asserted)

    var model: SmtCapturedModel? = null
        private set

    // What the last refused model gets wrong.
    var refutation = ""
        private set

    // A model found for the objective of the script also has to give it the value [cost] stands for.
    fun admits(found: SmtTermModel, cost: BigFraction? = null): Boolean {
        val candidate = backend.interpret(found, modelCommands)
        val reached = cost?.let { checkNotNull(backend.objective).reaches(it) }
        val refuting = candidate.refutingTerm(asserted + assumptions + listOfNotNull(reached), stop)
        if (refuting == null) {
            model = candidate
            return true
        }
        refutation = when {
            refuting < asserted.size -> "the model violates assertion ${refuting + 1}"
            refuting < asserted.size + assumptions.size ->
                "the model violates assumption ${refuting - asserted.size + 1}"
            else -> "the model gives the objective another value"
        }
        return false
    }
}
