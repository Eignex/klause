package com.eignex.klause.solver.pipeline

import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.solution.Sample
import com.eignex.klause.theory.qflra.ExactLiraAssignment
import com.eignex.klause.theory.qflra.ExactLraAssignment
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.parseBigInt

/** A complete witness emitted by an open-model theory route. */
sealed interface OpenTheoryAssignment {
    /** Boolean value at source variable [id]. */
    fun boolValue(id: Int): Boolean

    /** Exact integer value at source variable [id], in decimal form. */
    fun intValue(id: Int): String

    /**
     * Real value at source variable [id]. Numerical witnesses use decimal text.
     * An irrational coordinate uses `root(index;[c0,c1,...])`, with rational coefficients in
     * ascending exponent order and a one-based index among distinct ordered real roots.
     * High-degree definitions use `root(index;{degree:coefficient,...})` with nonzero terms.
     * [algebraicRealValue] provides typed reconstruction metadata for polynomial-real witnesses.
     */
    fun realValue(id: Int): String

    /** A Long-backed integer witness from the difference theory. */
    data class Difference(
        /** Difference-theory witness. */
        val sample: Sample,
    ) : OpenTheoryAssignment {
        override fun boolValue(id: Int): Boolean = sample.boolValue(id)
        override fun intValue(id: Int): String = sample.exactIntValue(id).toString()
        override fun realValue(id: Int): String =
            (if (id < sample.numRealVars) sample.approximateRealValue(id) else 0.0).toString()
    }

    /** An assignment carried by an open search, including any exact source coordinates it supplies. */
    data class Sampled(
        /** Checked witness. */
        val sample: Sample,
    ) : OpenTheoryAssignment {
        override fun boolValue(id: Int): Boolean = sample.boolValue(id)
        override fun intValue(id: Int): String = sample.exactIntValue(id).toString()
        override fun realValue(id: Int): String = sample.symbolicReals?.get(id)?.expression?.exactRealText()
            ?: sample.algebraicReals?.get(id)?.let { value ->
                value.toExactString()
            } ?: sample.exactReals?.get(id)?.toString() ?: sample.approximateRealValue(id).toString()
    }

    /** A rational real witness from exact QF_LRA. */
    data class ExactLra(
        /** Exact QF_LRA witness. */
        val assignment: ExactLraAssignment,
    ) : OpenTheoryAssignment {
        override fun boolValue(id: Int): Boolean = assignment.boolValue(id)
        override fun intValue(id: Int): String = error("exact LRA has no integer variables: $id")
        override fun realValue(id: Int): String = assignment.reals[id].toString()
    }

    /** A mixed arbitrary-precision integer and rational witness from exact QF_LIRA. */
    data class ExactLira(
        /** Exact QF_LIRA witness. */
        val assignment: ExactLiraAssignment,
    ) : OpenTheoryAssignment {
        override fun boolValue(id: Int): Boolean = assignment.boolValue(id)
        override fun intValue(id: Int): String = assignment.intValue(id).toString()
        override fun realValue(id: Int): String = assignment.reals[id].toString()
    }

    /** A rational or irrational real witness from exact polynomial arithmetic. */
    data class ExactNra(
        /** Owned exact polynomial-real witness. */
        val assignment: ExactNraAssignment,
    ) : OpenTheoryAssignment {
        override fun boolValue(id: Int): Boolean = assignment.boolValue(id)
        override fun intValue(id: Int): String = error("exact NRA has no integer variables: $id")
        override fun realValue(id: Int): String {
            val value = assignment.realValue(id)
            return value.toExactString()
        }
    }

    /**
     * A witness of a reduced model, carrying the Boolean columns a source pass eliminated.
     *
     * Only the Booleans are restated: an eliminated column's value is computed here, while every column
     * the reduction left alone keeps whatever precision [base] answers it in.
     */
    class Rebuilt(
        /** Witness of the model the eliminating pass produced. */
        val base: OpenTheoryAssignment,
        /** Boolean values of the model before the elimination. */
        bools: BooleanArray,
        /** Integer values of the model before the elimination, or null when no column was eliminated. */
        ints: Array<BigInt>?,
    ) : OpenTheoryAssignment {
        private val booleanValues = bools.copyOf()
        private val integerValues = ints?.copyOf()

        /** Independent copy of recovered Boolean coordinates. */
        val bools: BooleanArray get() = booleanValues.copyOf()

        /** Independent copy of recovered integer coordinates, when present. */
        val ints: Array<BigInt>? get() = integerValues?.copyOf()

        override fun boolValue(id: Int): Boolean = booleanValues[id]
        override fun intValue(id: Int): String = integerValues?.get(id)?.toString() ?: base.intValue(id)
        override fun realValue(id: Int): String = base.realValue(id)
    }
}

/**
 * Typed exact scalar for a polynomial-real witness, including through source reconstruction.
 * Returns null for routes whose real coordinates keep their rational string form.
 */
fun OpenTheoryAssignment.algebraicRealValue(id: Int): AlgebraicReal? = when (this) {
    is OpenTheoryAssignment.Sampled -> sample.algebraicReals?.get(id) ?: sample.symbolicReals?.get(id)?.algebraic
    is OpenTheoryAssignment.Difference -> sample.algebraicReals?.get(id) ?: sample.symbolicReals?.get(id)?.algebraic
    is OpenTheoryAssignment.ExactNra -> assignment.realValue(id)
    is TranscendentalAssignment -> exactRealValue(id).algebraic
    is SourceCoordinateWitness -> real(id).algebraic
    is OpenTheoryAssignment.Rebuilt -> base.algebraicRealValue(id)
    else -> null
}

internal fun SourceMapping.lift(assignment: OpenTheoryAssignment): OpenTheoryAssignment =
    rebuild.lift(assignment, source.numBoolVars, source.numIntVars)

// The open lane's half of the reconstruction: the steps live in the presolve layer, and a witness cannot be
// written through, so the recovered values ride along in a wrapper.
//
// `numBoolVars` and `numIntVars` count the columns before the elimination, and `assignment` is asked for
// every one of them, including the eliminated ones a pass leaves in place and unconstrained.
//
// Integers are materialized only when a step reads or recovers one, so literal-only reconstruction costs no
// parsing.
internal fun SourceRebuilds.lift(
    assignment: OpenTheoryAssignment,
    numBoolVars: Int,
    numIntVars: Int,
): OpenTheoryAssignment {
    if (isEmpty) return assignment
    val bools = BooleanArray(numBoolVars) { assignment.boolValue(it) }
    if (!touchesInts) {
        rebuildInto(bools)
        return OpenTheoryAssignment.Rebuilt(assignment, bools, ints = null)
    }
    val ints = Array(numIntVars) { parseBigInt(assignment.intValue(it)) }
    rebuildInto(bools, ints)
    return OpenTheoryAssignment.Rebuilt(assignment, bools, ints)
}
