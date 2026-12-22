package com.eignex.klause.formats.nl

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipPreparedMetadata
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.numericalOptimalityTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.solver.pipeline.DeferredSource
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.ByteSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

/** Raised for malformed or unsupported AMPL NL input. */
class AmplNlFormatException(message: String) : FormatException("NL", message)

/** The default numerical policy for AMPL files with explicitly stated variable bounds. */
val amplNlSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.AMPL_NL,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
)

internal class NlLoweredSource(
    val source: SourceSemanticsOwner,
    val objective: QuadraticObjectiveSpec?,
    val sense: ObjectiveSense?,
)

/** Parsed AMPL NL syntax awaiting budgeted lowering into a solver source. */
class AmplNlModel internal constructor(
    private val document: NlSyntaxDocument,
) : DeferredSource {
    /** Effective interpretation captured for the full input. */
    override val semantics: EffectiveSourceSemantics get() = document.semantics

    /** Count of coordinates in the NL file's variable block. */
    val variableCount: Int get() = document.header.variables

    /** Source optimization direction, or null for a satisfaction model. */
    val sense: ObjectiveSense? get() = document.objectiveSense

    /** Source optimization direction, or null for a satisfaction model. */
    override val embeddedObjectiveSense: ObjectiveSense? get() = document.objectiveSense

    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        return try {
            val lowered = NlLowerer(document, cancellation).lower()
            when (val captured = lowered.source) {
                is NlNumericalPolynomialSource -> {
                    val quadratic = captured.capture(cancellation)
                        ?: return DeferredSourceOutcome.Declined(
                            if (cancellation()) TerminationReason.Cancelled else TerminationReason.Unsupported,
                        )
                    DeferredSourceOutcome.Ready(
                        attachment = SourceAttachment(quadratic, settings),
                        metadata = MipPreparedMetadata(emptyList()),
                    )
                }

                is LinearSourceProblem -> DeferredSourceOutcome.Ready(
                    attachment = SourceAttachment(captured, settings),
                    metadata = MipPreparedMetadata(emptyList()),
                )

                is PolynomialRealProblem -> DeferredSourceOutcome.Ready(
                    attachment = SourceAttachment(captured, settings),
                    quadraticObjective = lowered.objective,
                    sense = lowered.sense,
                    metadata = MipPreparedMetadata(
                        rowNames = emptyList(),
                        functionColumnNames = List(variableCount) { "x$it" },
                        analytic = true,
                    ),
                )

                is NonlinearIntegerProblem -> DeferredSourceOutcome.Ready(
                    attachment = SourceAttachment(captured, settings),
                    quadraticObjective = lowered.objective,
                    sense = lowered.sense,
                    metadata = MipPreparedMetadata(
                        rowNames = emptyList(),
                        functionColumnNames = List(variableCount) { "x$it" },
                        analytic = true,
                    ),
                )

                is TranscendentalProblem -> DeferredSourceOutcome.Ready(
                    attachment = SourceAttachment(captured, settings),
                    metadata = MipPreparedMetadata(
                        rowNames = emptyList(),
                        functionColumnNames = List(variableCount) { "x$it" },
                        analytic = true,
                    ),
                )

                else -> error("unknown NL source type")
            }
        } catch (_: PolynomialSourceInterrupted) {
            DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        } catch (declined: PolynomialSourceRepresentationDeclined) {
            DeferredSourceOutcome.Declined(TerminationReason.RepresentationDeclined, declined.message)
        }
    }
}

/** Reads affine and polynomial models in ASCII and IEEE binary AMPL NL representations. */
object AmplNl {
    /** Capture the supported declarations, constraints and objective in [text] under [overrides]. */
    fun parse(text: String, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel =
        parse(StringCharSource(text), overrides)

    /** Capture an ASCII or IEEE binary AMPL NL file from [bytes]. */
    fun parse(bytes: ByteArray, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel =
        parse(bytes.nlBytes().readNlInput(), overrides)

    /** Read ASCII or IEEE binary records from [source], leaving ownership with the caller. */
    fun parse(source: ByteSource, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel =
        parse(NlBytes(source::next).readNlInput(), overrides)

    /** Capture the AMPL problem from [source] under [overrides]. */
    fun parse(source: CharSource, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel =
        parse(source.readNlInput(), overrides)

    /**
     * Independently check candidate coordinate values directly against the original AMPL NL [text],
     * without passing through any lowered solver representation.
     *
     * The larger of the two tolerances applies. A row reads the absolute one at its equilibrated scale and the
     * relative one against its bound and term activities, a declared bound only against itself. Integrality is exact.
     * With both tolerances zero, the numbers of an ASCII file read as the written decimals instead of as binary64.
     */
    fun checkWitness(
        text: String,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck = AmplNlWitnessChecker.check(text, values, absoluteTolerance, relativeTolerance)

    /**
     * Independently check candidate coordinate values directly against the original ASCII or binary
     * AMPL NL [bytes], without passing through any lowered solver representation.
     *
     * The larger of the two tolerances applies. A row reads the absolute one at its equilibrated scale and the
     * relative one against its bound and term activities, a declared bound only against itself. Integrality is exact.
     * With both tolerances zero, the numbers of an ASCII file read as the written decimals instead of as binary64.
     */
    fun checkWitness(
        bytes: ByteArray,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck = AmplNlWitnessChecker.checkBytes(bytes, values, absoluteTolerance, relativeTolerance)

    private fun parse(input: NlInput, overrides: SemanticOverrides): AmplNlModel {
        val semantics = semantics(overrides, binary = input.header.binary != null)
        return AmplNlModel(NlReader(input.records, input.header, semantics).read())
    }

    private fun semantics(overrides: SemanticOverrides, binary: Boolean): EffectiveSourceSemantics {
        val numerical = amplNlSemantics.resolve(overrides).relaxesFeasibility
        val declared = if (binary || numerical) amplNlSemantics
        else amplNlSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return declared.resolve(overrides)
    }
}
