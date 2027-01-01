package com.eignex.klause.formats.flatzinc

import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.lowering.FloatCoordinate
import com.eignex.klause.lowering.FloatRepresentation
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.util.arrays.partitionPoint
import com.eignex.util.collections.LongArrayList

/** Compiled FlatZinc model plus metadata used by solution writing and search configuration. */
@Suppress("LongParameterList", "TooManyFunctions")
data class FlatZincProgram(
    /** Compiled solver problem. */
    val problem: Problem,
    /** Parsed solve directive. */
    val solve: SolveDirective,
    /** FlatZinc bool variable name to solver bool id. */
    val boolVarsByName: Map<String, Int>,
    /** FlatZinc int variable name to solver int id. */
    val intVarsByName: Map<String, Int>,
    /** FlatZinc float variable name to source coordinate metadata. */
    val floatVarsByName: Map<String, FloatCoordinate>,
    /** Declared arrays by name. */
    val arraysByName: Map<String, FlatZincArray>,
    /** Ordered output items, empty for an empty solution block, or null to render all scalar coordinates. */
    val outputItems: List<OutputItem>?,
    /** Search hints inferred from search annotations. */
    val searchHints: SearchHints?,
    /** Enum labels preserved by the FlatZinc frontend. */
    val enumLabelsByVar: Map<String, List<String>> = emptyMap(),
    /** Set variable layouts by name. */
    val setVarsByName: Map<String, SetVarLayout> = emptyMap(),
    /** Source float component identities. */
    val floatRepresentations: Map<String, FloatRepresentation> = emptyMap(),
    /** Declared defaults and effective caller policy captured before lowering. */
    val semantics: EffectiveSourceSemantics = problem.semantics,
    /** Source integer/Boolean definitions in [problem]'s coordinates; rewrites must remap these hints. */
    val definitionHints: List<DefinitionHint> = emptyList(),
) {
    /** Original source declarations and metadata. */
    val sourceProgram: FlatZincProgram get() = this
}

/** Attach original source declarations and construction hints. */
fun FlatZincProgram.sourceAttachment(): SourceAttachment =
    SourceAttachment(problem, definitionHints, searchHints)

/** Bool-indicator layout of one FlatZinc set variable. */
data class SetVarLayout(
    /** Set variable name. */
    val name: String,
    /** Sorted universe values. */
    val elements: IntArray,
    /** Indicator bool ids parallel to [elements]. */
    val indicatorBoolIds: IntArray,
) {
    internal val layout = SetLayout(elements, indicatorBoolIds)

    override fun equals(other: Any?): Boolean {
        if (other !is SetVarLayout) return false
        return name == other.name &&
            elements.contentEquals(other.elements) &&
            indicatorBoolIds.contentEquals(other.indicatorBoolIds)
    }
    override fun hashCode(): Int {
        var h = name.hashCode()
        h = 31 * h + elements.contentHashCode()
        h = 31 * h + indicatorBoolIds.contentHashCode()
        return h
    }
}

/** Parsed `solve` directive. */
sealed interface SolveDirective {
    /** Satisfy model directive. */
    data object Satisfy : SolveDirective

    /** Minimize objective directive. */
    data class Minimize(
        /** Objective column id in the namespace of [kind]. */
        val varId: Int,
        /** Objective variable kind. */
        val kind: ObjKind,
    ) : SolveDirective

    /** Maximize objective directive. */
    data class Maximize(
        /** Objective column id in the namespace of [kind]. */
        val varId: Int,
        /** Objective variable kind. */
        val kind: ObjKind,
    ) : SolveDirective

    /** Objective variable value kind. */
    enum class ObjKind {
        /** Boolean objective. */
        Bool,

        /** Integer objective. */
        Int,

        /** Float objective over a real column. */
        Float,
    }
}

/** FlatZinc array declaration payload. */
sealed interface FlatZincArray {
    /** Array name. */
    val name: String

    /** Array length. */
    val length: Int

    /** Parameter bool array. */
    data class BoolParam(
        override val name: String,
        /** Constant values. */
        val values: BooleanArray,
    ) : FlatZincArray {
        override val length: Int get() = values.size
    }

    /** Parameter int array. */
    data class IntParam(
        override val name: String,
        /** Constant values. May exceed 32-bit range (e.g. large linear coefficients). */
        val values: LongArray,
    ) : FlatZincArray {
        override val length: Int get() = values.size
    }

    /** Parameter float array. */
    data class FloatParam(
        override val name: String,
        /** Constant values. */
        val values: DoubleArray,
    ) : FlatZincArray {
        override val length: Int get() = values.size
    }

    /** Parameter array of set-of-int constants. */
    data class IntSetParam(
        override val name: String,
        /** Constant set values, stored as sorted disjoint intervals. */
        val values: List<FlatZincIntSet>,
    ) : FlatZincArray {
        override val length: Int get() = values.size
    }

    /** Variable array payload. */
    data class Vars(
        override val name: String,
        /** Per-element solver var ids. */
        val varIds: IntArray,
        /** Per-element value kind. */
        val elementKind: ElementKind,
        /** Optional source coordinate metadata for float arrays. */
        val floatCoordinates: List<FloatCoordinate>? = null,
    ) : FlatZincArray {
        override val length: Int get() = varIds.size

        /** Variable array element kind. */
        enum class ElementKind {
            /** Boolean elements. */
            Bool,

            /** Integer elements. */
            Int,

            /** Float elements over real columns. */
            Float,
        }
    }

    /** Array of set variables. */
    data class SetVars(
        override val name: String,
        /** Per-element set layouts. */
        val layouts: List<SetVarLayout>,
    ) : FlatZincArray {
        override val length: Int get() = layouts.size
    }
}

/**
 * Compact sorted, disjoint inclusive integer intervals for a FlatZinc `set of int` constant.
 */
class FlatZincIntSet internal constructor(
    /** Inclusive interval lower bounds, strictly increasing. */
    val starts: LongArray,
    /** Inclusive interval upper bounds, aligned with [starts]. */
    val ends: LongArray,
) {
    /** Number of disjoint intervals. */
    val intervalCount: Int get() = starts.size

    /** True when the set contains no integers. */
    val isEmpty: Boolean get() = starts.isEmpty()

    /** True iff [value] belongs to one of the intervals. */
    operator fun contains(value: Long): Boolean {
        val interval = partitionPoint(0, starts.size) { ends[it] < value }
        return interval < starts.size && starts[interval] <= value
    }

    internal fun sizeOrNull(limit: Long = Int.MAX_VALUE.toLong()): Long? {
        var total = 0L
        for (i in starts.indices) {
            val widthU = (ends[i] - starts[i]).toULong()
            if (widthU >= limit.toULong()) return null
            val count = widthU.toLong() + 1L
            if (count > limit - total) return null
            total += count
        }
        return total
    }

    internal fun toLongArrayOrNull(limit: Long = Int.MAX_VALUE.toLong()): LongArray? {
        val total = sizeOrNull(limit)?.toInt() ?: return null
        val out = LongArray(total)
        var pos = 0
        for (i in starts.indices) {
            var v = starts[i]
            val end = ends[i]
            while (true) {
                out[pos++] = v
                if (v == end) break
                v++
            }
        }
        return out
    }

    internal fun render(): String {
        if (isEmpty) return "{}"
        if (starts.size == 1 && starts[0] < ends[0]) return "${starts[0]}..${ends[0]}"
        val small = toLongArrayOrNull(RENDER_ENUMERATION_LIMIT)
        if (small != null) return small.joinToString(", ", "{", "}")
        return starts.indices.joinToString(" union ") { i ->
            if (starts[i] == ends[i]) "{${starts[i]}}" else "${starts[i]}..${ends[i]}"
        }
    }

    override fun equals(other: Any?): Boolean =
        other is FlatZincIntSet && starts.contentEquals(other.starts) && ends.contentEquals(other.ends)

    override fun hashCode(): Int = 31 * starts.contentHashCode() + ends.contentHashCode()

    override fun toString(): String = render()

    /** Constructors for compact FlatZinc integer sets. */
    companion object {
        private const val RENDER_ENUMERATION_LIMIT: Long = 1024L

        /** The empty set. */
        val EMPTY: FlatZincIntSet = FlatZincIntSet(LongArray(0), LongArray(0))

        /** Construct the contiguous range `[lo, hi]`, or [EMPTY] when `lo > hi`. */
        fun range(lo: Long, hi: Long): FlatZincIntSet =
            if (lo > hi) EMPTY else FlatZincIntSet(longArrayOf(lo), longArrayOf(hi))

        /** Construct a compact interval set from explicit [values]. */
        fun ofValues(values: LongArray): FlatZincIntSet {
            if (values.isEmpty()) return EMPTY
            val sorted = values.copyOf().also { it.sort() }
            val starts = LongArrayList()
            val ends = LongArrayList()
            var lo = sorted[0]
            var hi = lo
            for (i in 1 until sorted.size) {
                val v = sorted[i]
                if (v == hi) continue
                if (hi != Long.MAX_VALUE && v == hi + 1L) {
                    hi = v
                } else {
                    starts.add(lo)
                    ends.add(hi)
                    lo = v
                    hi = v
                }
            }
            starts.add(lo)
            ends.add(hi)
            return FlatZincIntSet(starts.toLongArray(), ends.toLongArray())
        }
    }
}

/** One item in a FlatZinc `output [ ... ]` declaration. */
sealed interface OutputItem {
    /** Literal text segment. */
    data class Literal(
        /** Literal text. */
        val text: String,
    ) : OutputItem

    /** Scalar variable render request. */
    data class ShowVar(
        /** Variable name. */
        val name: String,
    ) : OutputItem

    /** Array render request. */
    data class ShowArray(
        /** Array name. */
        val name: String,
    ) : OutputItem
}
