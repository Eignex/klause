package com.eignex.klause.formats.nl

import com.eignex.klause.formats.FormatException
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.numericalOptimalityTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.ByteSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence

/** Raised for malformed or unsupported AMPL NL input. */
class AmplNlFormatException(message: String) : FormatException("NL", message)

/** The default numerical policy for AMPL files with explicitly stated variable bounds. */
val amplNlSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.AMPL_NL,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
)

/** Captured source and objective for an AMPL NL model. */
class AmplNlModel internal constructor(
    /** Captured model and declaration interpretation. */
    val source: SourceSemanticsOwner,
    /** Count of coordinates in the NL file's variable block. */
    val variableCount: Int,
    /** Objective over a polynomial source. Linear sources capture their objective directly. */
    val objective: QuadraticObjectiveSpec?,
    /** Source optimization direction, or null for a satisfaction model. */
    val sense: ObjectiveSense?,
) {
    /** Whether the source is a polynomial model under a positive feasibility tolerance. */
    val isNumericalPolynomial: Boolean get() = source is NlNumericalPolynomialSource

    /** Capture the lifted numerical source, returning null if absent or [cancellation] stops lowering. */
    fun toNumericalPolynomialSource(cancellation: ExecutionControl = ExecutionControl.Never): QuadraticSourceProblem? =
        (source as? NlNumericalPolynomialSource)?.capture(cancellation)
}

/** Reads affine and polynomial models in ASCII and IEEE binary AMPL NL representations. */
object AmplNl {
    /** Capture the supported declarations, constraints and objective in [text] under [overrides]. */
    fun parse(text: String, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel =
        parse(StringCharSource(text), overrides)

    /** Capture an ASCII or IEEE binary AMPL NL file from [bytes]. */
    fun parse(bytes: ByteArray, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel {
        var remaining: ByteArray? = bytes
        return parseBytes(NlBytes { remaining.also { remaining = null } }, overrides)
    }

    /** Read ASCII or IEEE binary records from [source], leaving ownership with the caller. */
    fun parse(source: ByteSource, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel =
        parseBytes(NlBytes(source::next), overrides)

    /** Capture the AMPL problem from [source] under [overrides]. */
    fun parse(source: CharSource, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel {
        val lines = NlLines(source.lineSequence())
        return NlReader(lines, lines.readHeader(), semantics(overrides, binary = false)).read()
    }

    /**
     * Independently check candidate coordinate values directly against the original AMPL NL [text],
     * without passing through any lowered solver representation.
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
     */
    fun checkWitness(
        bytes: ByteArray,
        values: DoubleArray,
        absoluteTolerance: Double = 1e-7,
        relativeTolerance: Double = 0.0,
    ): AmplNlWitnessCheck = AmplNlWitnessChecker.checkBytes(bytes, values, absoluteTolerance, relativeTolerance)

    private fun parseBytes(bytes: NlBytes, overrides: SemanticOverrides): AmplNlModel {
        val lines = NlLines(bytes.lines())
        val header = lines.readHeader(allowBinary = true)
        val records = header.binary?.let { NlBinaryRecords(bytes, it) } ?: lines
        return NlReader(records, header, semantics(overrides, binary = header.binary != null)).read()
    }

    private fun semantics(overrides: SemanticOverrides, binary: Boolean): EffectiveSourceSemantics {
        val numerical = amplNlSemantics.resolve(overrides).relaxesFeasibility
        val declared = if (binary || numerical) amplNlSemantics
        else amplNlSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return declared.resolve(overrides)
    }
}
