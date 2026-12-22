package com.eignex.klause.factor.codec

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.scheduling.ReifiedCumulative
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.factor.table.SparseRegular
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.tree.RootedTree
import kotlinx.serialization.Serializable

// A duration, demand or capacity that is a column is also named in `durationVars`, `resourceVars` or `capacityVar`.
@Serializable
internal class CumulativePayload(
    val starts: IntArray,
    val durations: LongArray,
    val resources: LongArray,
    val capacity: Long,
    val presents: IntArray? = null,
    val durationVars: IntArray? = null,
    val resourceVars: IntArray? = null,
    val capacityVar: Int? = null,
)

@Serializable
internal class ReifiedCumulativePayload(
    val reified: Int,
    val starts: IntArray,
    val durations: LongArray,
    val resources: LongArray,
    val capacity: Long,
    val presents: IntArray? = null,
)

@Serializable
internal class DiffnPayload(
    val xs: IntArray,
    val ys: IntArray,
    val widths: LongArray,
    val heights: LongArray,
    val widthVars: IntArray? = null,
    val heightVars: IntArray? = null,
    val nonStrict: Boolean = false,
)

// `result = array(index - indexOffset)` over integer or binary64 (`real`) constants or column `vars`.
@Serializable
internal class ElementPayload(
    val index: Int,
    val result: Int,
    val values: LongArray? = null,
    val realValues: DoubleArray? = null,
    val vars: IntArray? = null,
    val real: Boolean = false,
    val indexOffset: Int = 1,
)

// Allowed rows; `upper`, when present, turns each cell into the range `tuples..upper`.
@Serializable
internal class TablePayload(val vars: IntArray, val tuples: List<LongArray>, val upper: List<LongArray>? = null)

// Forbidden rows; `upper`, when present, turns each cell into the range `tuples..upper`.
@Serializable
internal class ConflictTablePayload(
    val vars: IntArray,
    val tuples: List<LongArray>,
    val upper: List<LongArray>? = null,
)

@Serializable
internal class RegularPayload(
    val seq: IntArray,
    val states: Int,
    val alphabet: Int,
    val transitions: LongArray,
    val initial: Int,
    val accepting: IntArray,
)

@Serializable
internal class SparseRegularPayload(
    val seq: IntArray,
    val states: Int,
    val srcStates: IntArray,
    val symbols: LongArray,
    val dstStates: IntArray,
    val initial: Int,
    val accepting: IntArray,
)

@Serializable
internal class MddPayload(
    val seq: IntArray,
    val statesPerLayer: IntArray,
    val layerStarts: IntArray,
    val transitions: LongArray,
    val initial: Int,
    val accepting: IntArray,
    val recordStride: Int,
    val cost: Int? = null,
    val symbolHi: LongArray? = null,
)

@Serializable
internal class RootedTreePayload(
    val from: IntArray,
    val to: IntArray,
    val root: Int,
    val nodes: IntArray,
    val edges: IntArray,
)

// One generator: the image of every integer column and of every Boolean column.
@Serializable
internal class SymmetryGeneratorPayload(val ints: IntArray, val bools: IntArray)

@Serializable
internal class SymmetryHandlingPayload(val generators: List<SymmetryGeneratorPayload>, val lexOrder: IntArray? = null)

@Serializable
private class BinaryDiffnPayload(
    val xs: IntArray,
    val ys: IntArray,
    val widths: LongArray,
    val heights: LongArray,
    val widthVars: PresentCollection<IntArray>? = null,
    val heightVars: PresentCollection<IntArray>? = null,
    val nonStrict: Boolean = false,
)

@Serializable
private class BinaryElementPayload(
    val index: Int,
    val result: Int,
    val values: PresentCollection<LongArray>? = null,
    val realValues: PresentCollection<DoubleArray>? = null,
    val vars: PresentCollection<IntArray>? = null,
    val real: Boolean = false,
    val indexOffset: Int = 1,
)

@Serializable
private class BinarySymmetryHandlingPayload(
    val generators: List<SymmetryGeneratorPayload>,
    val lexOrder: PresentCollection<IntArray>? = null,
)

private fun rows(flat: LongArray, arity: Int): List<LongArray> =
    List(flat.size / arity) { row -> flat.copyOfRange(row * arity, (row + 1) * arity) }

private fun flatten(rows: List<LongArray>, arity: Int): LongArray {
    require(rows.all { it.size == arity }) { "every row must have one cell per variable" }
    val flat = LongArray(rows.size * arity)
    rows.forEachIndexed { row, cells -> cells.copyInto(flat, row * arity) }
    return flat
}

private fun ElementPayload.toElement(): Element {
    if (real) {
        require(values == null) { "real element accepts no integer 'values'" }
        require((realValues == null) != (vars == null)) { "state exactly one of 'realValues' and 'vars'" }
        return if (vars != null) {
            Element.real(index, result, vars, indexOffset)
        } else {
            Element.real(index, result, requireNotNull(realValues), indexOffset)
        }
    }
    require(realValues == null) { "integer element accepts no 'realValues'" }
    require((values == null) != (vars == null)) { "state exactly one of 'values' and 'vars'" }
    return if (vars != null) {
        Element(index, result, LongArray(vars.size) { vars[it].toLong() }, true, indexOffset)
    } else {
        Element(index, result, requireNotNull(values), false, indexOffset)
    }
}

internal fun structureFactorCodecs(): List<FactorCodec<*, *>> = listOf(
    factorCodec<RootedTree, RootedTreePayload>(
        "rootedTree",
        { RootedTreePayload(it.from, it.to, it.root, it.nodes, it.edges) },
        { RootedTree(it.from, it.to, it.root, it.nodes, it.edges) },
    ),
    factorCodec<Cumulative, CumulativePayload>(
        "cumulative",
        {
            CumulativePayload(
                it.starts, it.durations, it.resources, it.capacity,
                it.presents.takeIf(IntArray::isNotEmpty),
                it.durationVars.takeIf(IntArray::isNotEmpty),
                it.resourceVars.takeIf(IntArray::isNotEmpty),
                it.capacityVar.takeIf { v -> v >= 0 },
            )
        },
        {
            Cumulative(
                it.starts, it.durations, it.resources, it.capacity,
                it.presents ?: IntArray(0),
                it.durationVars ?: IntArray(0),
                it.resourceVars ?: IntArray(0),
                it.capacityVar ?: -1,
            )
        },
    ),
    factorCodec<ReifiedCumulative, ReifiedCumulativePayload>(
        "reifiedCumulative",
        {
            ReifiedCumulativePayload(
                it.auxBoolVar, it.starts, it.durations, it.resources, it.capacity,
                it.presents.takeIf(IntArray::isNotEmpty),
            )
        },
        {
            ReifiedCumulative(
                it.reified, it.starts, it.durations, it.resources, it.capacity, it.presents ?: IntArray(0),
            )
        },
    ),
    factorCodec<Diffn, DiffnPayload>(
        "diffn",
        { DiffnPayload(it.xs, it.ys, it.widths, it.heights, it.widthVars, it.heightVars, it.nonStrict) },
        { Diffn(it.xs, it.ys, it.widths, it.heights, it.widthVars, it.heightVars, it.nonStrict) },
    ).withNonJsonPayload(
        { p ->
            BinaryDiffnPayload(
                p.xs, p.ys, p.widths, p.heights, p.widthVars?.let(::PresentCollection),
                p.heightVars?.let(::PresentCollection), p.nonStrict,
            )
        },
        { p ->
            DiffnPayload(p.xs, p.ys, p.widths, p.heights, p.widthVars?.elements, p.heightVars?.elements, p.nonStrict)
        },
    ),
    factorCodec<Element, ElementPayload>(
        "element",
        { e ->
            when {
                e.isReal && e.arrIsVars ->
                    ElementPayload(e.idx, e.result, vars = e.realEntries, real = true, indexOffset = e.indexOffset)
                e.isReal ->
                    ElementPayload(
                        e.idx, e.result, realValues = e.realConstants, real = true, indexOffset = e.indexOffset,
                    )
                e.arrIsVars -> {
                    val vars = IntArray(e.arr.size) { e.arr[it].toInt() }
                    ElementPayload(e.idx, e.result, vars = vars, indexOffset = e.indexOffset)
                }
                else -> ElementPayload(e.idx, e.result, values = e.arr, indexOffset = e.indexOffset)
            }
        },
        { it.toElement() },
    ).withNonJsonPayload(
        { p ->
            BinaryElementPayload(
                p.index, p.result, p.values?.let(::PresentCollection), p.realValues?.let(::PresentCollection),
                p.vars?.let(::PresentCollection), p.real, p.indexOffset,
            )
        },
        { p ->
            ElementPayload(
                p.index, p.result, p.values?.elements, p.realValues?.elements, p.vars?.elements, p.real, p.indexOffset,
            )
        },
    ),
    factorCodec<Table, TablePayload>(
        "table",
        { t -> TablePayload(t.xs, rows(t.tuples, t.arity), t.hi?.let { rows(it, t.arity) }) },
        { p -> Table(p.vars, flatten(p.tuples, p.vars.size), p.upper?.let { flatten(it, p.vars.size) }) },
    ),
    factorCodec<ConflictTable, ConflictTablePayload>(
        "conflictTable",
        { t -> ConflictTablePayload(t.xs, rows(t.tuples, t.arity), t.hi?.let { rows(it, t.arity) }) },
        { p -> ConflictTable(p.vars, flatten(p.tuples, p.vars.size), p.upper?.let { flatten(it, p.vars.size) }) },
    ),
    factorCodec<Regular, RegularPayload>(
        "regular",
        { RegularPayload(it.seq, it.numStates, it.alphabetSize, it.transitions, it.q0, it.accepting) },
        { Regular(it.seq, it.states, it.alphabet, it.transitions, it.initial, it.accepting) },
    ),
    factorCodec<SparseRegular, SparseRegularPayload>(
        "sparseRegular",
        {
            SparseRegularPayload(
                it.seq, it.numStates, it.srcStates, it.symbols, it.dstStates, it.q0, it.accepting,
            )
        },
        { SparseRegular(it.seq, it.states, it.srcStates, it.symbols, it.dstStates, it.initial, it.accepting) },
    ),
    factorCodec<Mdd, MddPayload>(
        "mdd",
        {
            MddPayload(
                it.seq, it.numStatesPerLayer, it.layerStarts, it.transitions, it.initial, it.accepting,
                it.recordStride, it.cost.takeIf { cost -> cost >= 0 }, it.symbolHi,
            )
        },
        {
            Mdd(
                it.seq, it.statesPerLayer, it.layerStarts, it.transitions, it.initial, it.accepting,
                it.recordStride, it.cost ?: -1, it.symbolHi,
            )
        },
    ),
    factorCodec<SymmetryHandling, SymmetryHandlingPayload>(
        "symmetryHandling",
        { s ->
            SymmetryHandlingPayload(
                s.generators.map { (ints, bools) -> SymmetryGeneratorPayload(ints, bools) }, s.lexOrder,
            )
        },
        { p -> SymmetryHandling(p.generators.map { it.ints to it.bools }, p.lexOrder) },
    ).withNonJsonPayload(
        { BinarySymmetryHandlingPayload(it.generators, it.lexOrder?.let(::PresentCollection)) },
        { SymmetryHandlingPayload(it.generators, it.lexOrder?.elements) },
    ),
)
