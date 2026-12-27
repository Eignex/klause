package com.eignex.klause.formats.mps

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.parseSignedDecimalDouble
import com.eignex.klause.formats.parseUnsignedDecimal
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs

/** Raised when an MPS file is malformed or uses a construct outside the supported subset. */
class MpsFormatException(msg: String) : FormatException("MPS", msg)

internal fun mpsError(msg: String): Nothing = throw MpsFormatException(msg)

/**
 * Parser for the MPS (Mathematical Programming System) MIP/LP format. Reads the standard sections —
 * `NAME`, `OBJSENSE`, `ROWS` (and `LAZYCONS`, whose rows are ordinary constraints), `COLUMNS` (with
 * `MARKER`/`INTORG`/`INTEND` integer sections), `RHS`,
 * `RANGES`, `BOUNDS`, `INDICATORS` — into an [MpsModel]. Whitespace ("free") tokenisation is used, which handles the
 * common case; fixed-column files whose names embed spaces are not supported.
 *
 * A variable defaults to `[0, +∞)`, and a marker-declared integer column without a `BOUNDS` entry to `[0, 1]`.
 * `RANGES` and `RHS` follow the standard sign rules.
 */
object Mps {

    private enum class Section {
        NONE,
        NAME,
        OBJSENSE,
        ROWS,
        LAZYCONS,
        USERCUTS,
        COLUMNS,
        RHS,
        RANGES,
        BOUNDS,
        INDICATORS,
        SOS,
        GENCONS,
        QUADOBJ,
        QMATRIX,
        QCMATRIX,
        NLOBJ,
        NLCONS,
        ENDATA,
    }

    private enum class RowType { OBJECTIVE, LE, GE, EQ, FREE }

    // Reusable whitespace/dollar-comment field scanner to avoid per-line string and list allocations.
    private class LineFields {
        var starts = IntArray(8)
        var ends = IntArray(8)
        var count = 0
        var firstNonWhitespace = -1

        fun scan(line: String): Int {
            count = 0
            firstNonWhitespace = -1
            val n = line.length
            var i = 0
            while (i < n) {
                while (i < n && line[i].isWhitespace()) i++
                if (i >= n) break
                if (firstNonWhitespace < 0) firstNonWhitespace = i
                if (line[i] == '$') break
                val start = i
                while (i < n && !line[i].isWhitespace()) i++
                if (count == starts.size) {
                    starts = starts.copyOf(count * 2)
                    ends = ends.copyOf(count * 2)
                }
                starts[count] = start
                ends[count] = i
                count++
            }
            return count
        }

        fun text(line: String, index: Int): String = line.substring(starts[index], ends[index])

        fun toList(line: String): List<String> = List(count) { text(line, it) }

        fun equalsExact(line: String, index: Int, expected: String): Boolean {
            val start = starts[index]
            val len = ends[index] - start
            return len == expected.length && line.regionMatches(start, expected, 0, len, ignoreCase = false)
        }

        fun equalsIgnoreCase(line: String, index: Int, expected: String): Boolean {
            val start = starts[index]
            val len = ends[index] - start
            return len == expected.length && line.regionMatches(start, expected, 0, len, ignoreCase = true)
        }
    }

    // Open-addressed table supporting allocation-free lookup by `(line, start, end)` slices.
    private class NameTable<T : Any>(initialCapacity: Int = 64) {
        private var keys = arrayOfNulls<String>(initialCapacity)
        private var values = arrayOfNulls<Any>(initialCapacity)
        private var mask = initialCapacity - 1
        private var size = 0

        private fun hash(line: CharSequence, start: Int, end: Int): Int {
            var h = 0
            for (i in start until end) h = 31 * h + line[i].code
            return h xor (h ushr 16)
        }

        private fun matches(key: String, line: String, start: Int, end: Int): Boolean {
            val len = end - start
            return key.length == len && line.regionMatches(start, key, 0, len, ignoreCase = false)
        }

        @Suppress("UNCHECKED_CAST")
        fun get(line: String, start: Int, end: Int): T? {
            var slot = hash(line, start, end) and mask
            while (true) {
                val key = keys[slot] ?: return null
                if (matches(key, line, start, end)) return values[slot] as T
                slot = (slot + 1) and mask
            }
        }

        @Suppress("UNCHECKED_CAST")
        fun get(key: String): T? = get(key, 0, key.length)

        fun containsKey(key: String): Boolean = get(key) != null

        @Suppress("UNCHECKED_CAST")
        fun put(key: String, value: T): T? {
            if ((size + 1) * 10 >= keys.size * 7) rehash()
            var slot = hash(key, 0, key.length) and mask
            while (true) {
                val existing = keys[slot]
                if (existing == null) {
                    keys[slot] = key
                    values[slot] = value
                    size++
                    return null
                }
                if (existing == key) {
                    val previous = values[slot] as T
                    values[slot] = value
                    return previous
                }
                slot = (slot + 1) and mask
            }
        }

        private fun rehash() {
            val oldKeys = keys
            val oldValues = values
            val newCap = oldKeys.size * 2
            keys = arrayOfNulls(newCap)
            values = arrayOfNulls(newCap)
            mask = newCap - 1
            for (i in oldKeys.indices) {
                val key = oldKeys[i] ?: continue
                var slot = hash(key, 0, key.length) and mask
                while (keys[slot] != null) slot = (slot + 1) and mask
                keys[slot] = key
                values[slot] = oldValues[i]
            }
        }
    }

    // Stores sparse coefficients in primitive arrays with insertion order preserved; falls back to an
    // unboxed column->slot map only when columns appear out of monotonic order.
    private class Row(val name: String, val type: RowType, keepDecimals: Boolean) {
        private var indices: IntArray = emptyIntArray()
        private var doubleCoeffs: DoubleArray = emptyDoubleArray()
        private var exactCoeffs: Array<MpsSourceNumber?>? = if (keepDecimals) emptyArray() else null
        var size: Int = 0
            private set
        private var maxCol: Int = -1
        private var posByCol: MutableIntIntMap? = null
        private var duplicateBinarySums: HashMap<Int, MpsSourceNumber>? = null

        var rhsDouble: Double = 0.0
        var rhsExact: MpsSourceNumber = MpsSourceNumber.ZERO
        var hasRange: Boolean = false
        var rangeDouble: Double = 0.0
        var rangeExact: MpsSourceNumber? = null
        var indicator: MpsIndicator? = null

        fun addBinary(colIndex: Int, value: Double) {
            val existing = findSlot(colIndex)
            if (existing >= 0) {
                mergeBinaryDuplicate(existing, value)
                return
            }
            val slot = size
            if (slot == indices.size) growBinary()
            indices[slot] = colIndex
            doubleCoeffs[slot] = value
            size = slot + 1
            posByCol?.put(colIndex, slot)
            if (colIndex > maxCol) maxCol = colIndex
        }

        fun addExact(colIndex: Int, value: MpsSourceNumber) {
            val existing = findSlot(colIndex)
            if (existing >= 0) {
                val arr = checkNotNull(exactCoeffs)
                arr[existing] = checkNotNull(arr[existing]).plus(value)
                return
            }
            val slot = size
            if (slot == indices.size) growExact()
            indices[slot] = colIndex
            checkNotNull(exactCoeffs)[slot] = value
            size = slot + 1
            posByCol?.put(colIndex, slot)
            if (colIndex > maxCol) maxCol = colIndex
        }

        fun toIndicesArray(): IntArray = when {
            size == 0 -> emptyIntArray()
            size == indices.size -> indices
            else -> indices.copyOf(size)
        }

        fun toBinaryCoeffsArray(): DoubleArray {
            if (size == 0) return emptyDoubleArray()
            if (duplicateBinarySums != null) {
                for (i in 0 until size) {
                    mpsErrorIf(!doubleCoeffs[i].isFinite()) {
                        "summed coefficient in row '$name' exceeds binary64; use zero feasibility tolerance"
                    }
                }
            }
            return if (size == doubleCoeffs.size) doubleCoeffs else doubleCoeffs.copyOf(size)
        }

        fun toExactCoeffsList(): List<MpsSourceNumber> {
            val arr = checkNotNull(exactCoeffs)
            return List(size) { checkNotNull(arr[it]) }
        }

        private fun findSlot(colIndex: Int): Int {
            if (colIndex > maxCol) return -1
            if (size > 0 && indices[size - 1] == colIndex) return size - 1
            val map = posByCol ?: MutableIntIntMap(maxOf(8, size * 2)).also { built ->
                for (i in 0 until size) built.put(indices[i], i)
                posByCol = built
            }
            return map.getOrDefault(colIndex, -1)
        }

        private fun mergeBinaryDuplicate(slot: Int, value: Double) {
            val sums = duplicateBinarySums ?: HashMap<Int, MpsSourceNumber>().also { duplicateBinarySums = it }
            val previous = sums[slot] ?: MpsSourceNumber.binaryProjection(doubleCoeffs[slot])
            val next = previous.addBinaryCoefficient(MpsSourceNumber.binaryProjection(value))
            sums[slot] = next
            doubleCoeffs[slot] = next.double
        }

        private fun growBinary() {
            val nextCap = if (indices.isEmpty()) 4 else indices.size * 2
            indices = indices.copyOf(nextCap)
            doubleCoeffs = doubleCoeffs.copyOf(nextCap)
        }

        private fun growExact() {
            val nextCap = if (indices.isEmpty()) 4 else indices.size * 2
            indices = indices.copyOf(nextCap)
            exactCoeffs = checkNotNull(exactCoeffs).copyOf(nextCap)
        }
    }

    private class Var(val name: String, val index: Int) {
        var integer = false
        var binary = false
        var hasLower = true
        var hasUpper = false
        var lowerDouble = 0.0
        var upperDouble = 0.0
        var lowerExact: MpsSourceNumber? = MpsSourceNumber.ZERO
        var upperExact: MpsSourceNumber? = null // +infinity by default
        var explicitLower = false
        var explicitUpper = false
        var semiRange = false
    }

    // Differently named vectors of one section are alternative problem data, and the first one is the default choice.
    private class VectorSelection(private val section: String) {
        private var selected: String? = null
        private var hasAlternative = false
        private var hasUnnamed = false

        fun admits(line: String, start: Int, end: Int): Boolean {
            if (start < 0) {
                hasUnnamed = true
                if (hasAlternative) {
                    mpsError("$section entries without a set name are ambiguous beside alternative sets")
                }
                return true
            }
            val current = selected
            val matchesSelected = if (current == null) {
                selected = line.substring(start, end)
                true
            } else {
                val len = end - start
                if (current.length == len && line.regionMatches(start, current, 0, len, ignoreCase = false)) {
                    true
                } else {
                    hasAlternative = true
                    false
                }
            }
            if (hasUnnamed && hasAlternative) {
                mpsError("$section entries without a set name are ambiguous beside alternative sets")
            }
            return matchesSelected
        }
    }

    /** Parse MPS [text] into an [MpsModel]. */
    fun parse(text: String): MpsModel = parse(StringCharSource(text))

    /** Parse MPS [text] under [semanticOverrides], retaining written decimals at zero feasibility tolerance. */
    fun parse(text: String, semanticOverrides: SemanticOverrides): MpsModel =
        parse(StringCharSource(text), semanticOverrides)

    /** Parse an MPS [source] into an [MpsModel], consuming it line by line. */
    fun parse(source: CharSource): MpsModel = parse(source, SemanticOverrides())

    /** Parse [source] line by line under [semanticOverrides], which also supply the default capture policy. */
    @Suppress("CyclomaticComplexMethod", "LongMethod")
    fun parse(source: CharSource, semanticOverrides: SemanticOverrides): MpsModel {
        val keepDecimals = !mpsSemantics.resolve(semanticOverrides).relaxesFeasibility
        val rows = ArrayList<Row>()
        val rowByName = NameTable<Row>()
        val vars = ArrayList<Var>()
        val varByName = NameTable<Var>()
        val lineFields = LineFields()
        var orderedSets: MpsOrderedSets? = null
        var general: MpsGeneralConstraints? = null
        var quadratics: MpsQuadraticReader? = null
        var nonlinearObjective: MipExpressionTree.Capture? = null
        var nonlinearRows: MpsNonlinearRows? = null
        var name = ""
        var sense: ObjectiveSense? = null
        var objectiveRow: Row? = null
        var section = Section.NONE
        var inIntegerMarker = false
        var lastColVar: Var? = null
        val rhsVector = VectorSelection("RHS")
        val rangesVector = VectorSelection("RANGES")
        val boundsVector = VectorSelection("BOUNDS")

        for (rawLine in source.lineSequence()) {
            // Comments start with `*`; blank lines are skipped. A line with no leading whitespace and a
            // recognised keyword opens a new section, otherwise it is a data line for the current one.
            if (rawLine.isEmpty() || rawLine[0] == '*') continue
            // `$` opens a comment that runs to end of line, so a data line may carry one after its
            // fields; taking the whole line as data reads the comment text as a row or column name.
            if (lineFields.scan(rawLine) == 0) continue
            if (!rawLine[0].isWhitespace() && !(section == Section.OBJSENSE && isSenseValue(rawLine, lineFields))) {
                val fields = lineFields.toList(rawLine)
                if (section == Section.SOS) orderedSets?.finishSet()
                if (section == Section.GENCONS) general?.finishConstraint()
                section = openSection(fields).also {
                    if (it == Section.NAME) name = fields.getOrElse(1) { "" }
                }
                if (section == Section.SOS && orderedSets == null) orderedSets = MpsOrderedSets()
                if (section == Section.GENCONS && general == null) general = MpsGeneralConstraints()
                if (section == Section.NLOBJ) {
                    if (fields.size != 1 || nonlinearObjective != null) mpsError("invalid or repeated NLOBJ section")
                    nonlinearObjective = MipExpressionTree.Capture()
                }
                if (section == Section.NLCONS) {
                    if (fields.size != 1 || nonlinearRows != null) mpsError("invalid or repeated NLCONS section")
                    nonlinearRows = MpsNonlinearRows(varByName::containsKey) {
                        parseNum(it, "nonlinear constraint number", keepDecimals).toSourceNumber()
                    }
                }
                // Some files append non-model sections, such as branching priorities, after ENDATA.
                if (section == Section.ENDATA) break
                // OBJSENSE may state the direction on the header line itself.
                if (section == Section.OBJSENSE && fields.size > 1) sense = readSense(fields.drop(1), sense)
                if (section == Section.QUADOBJ || section == Section.QMATRIX || section == Section.QCMATRIX) {
                    val matrices = quadratics ?: MpsQuadraticReader(keepDecimals).also { quadratics = it }
                    val rowName = if (section == Section.QCMATRIX) matrixRow(fields, rowByName) else null
                    val matrix = when (section) {
                        Section.QUADOBJ -> MpsMatrixKind.TRIANGULAR_OBJECTIVE
                        Section.QMATRIX -> MpsMatrixKind.SYMMETRIC_OBJECTIVE
                        else -> MpsMatrixKind.CONSTRAINT
                    }
                    if (rowName == null && (fields.size != 1 || objectiveRow == null)) {
                        mpsError("quadratic objective section requires an objective row")
                    }
                    matrices.start(matrix, rowName)
                }
                continue
            }

            when (section) {
                Section.OBJSENSE -> sense = readSense(lineFields.toList(rawLine), sense)

                // A lazy constraint is a constraint of the model; a solver may hold it back as an
                // efficiency choice, but dropping it would admit points the model forbids. Posted as an
                // ordinary row, which is correct and merely forgoes the lazy scheme.
                Section.ROWS, Section.LAZYCONS ->
                    objectiveRow = readRow(rawLine, lineFields, rows, rowByName, objectiveRow, keepDecimals)

                // A user cut is redundant by construction - it cuts no integer solution - so skipping it
                // loses only a tightening, never a solution.
                Section.USERCUTS -> Unit

                Section.COLUMNS -> {
                    val marker = checkMarker(rawLine, lineFields)
                    if (marker != 0) {
                        inIntegerMarker = marker > 0
                    } else {
                        lastColVar = readColumn(
                            rawLine, lineFields, rowByName, vars, varByName, lastColVar, inIntegerMarker, keepDecimals,
                        )
                    }
                }

                Section.RHS -> readRhs(rawLine, lineFields, rowByName, rhsVector, keepDecimals)

                Section.RANGES -> readRanges(rawLine, lineFields, rowByName, rangesVector, keepDecimals)

                Section.BOUNDS -> readBounds(rawLine, lineFields, varByName, boundsVector, keepDecimals)

                Section.INDICATORS -> readIndicators(lineFields.toList(rawLine), rowByName, varByName)
                Section.SOS -> checkNotNull(orderedSets).read(
                    lineFields.toList(rawLine), lineFields.firstNonWhitespace, varByName::containsKey,
                ) {
                    parseNum(it, "SOS weight", keepDecimals = true).toSourceNumber()
                }

                Section.GENCONS -> checkNotNull(general).read(
                    lineFields.toList(rawLine), lineFields.firstNonWhitespace, varByName::containsKey,
                    number = { parseNum(it, "general constraint constant", keepDecimals).toSourceNumber() },
                    exactNumber = { parseNum(it, "polynomial degree", keepDecimals = true).toSourceNumber() },
                )

                Section.QUADOBJ, Section.QMATRIX, Section.QCMATRIX ->
                    checkNotNull(quadratics).read(lineFields.toList(rawLine), varByName::containsKey) {
                        parseNum(it, "quadratic coefficient", keepDecimals).toSourceNumber()
                    }

                Section.NLOBJ -> {
                    checkNotNull(nonlinearObjective).readMpsExpressionNode(
                        lineFields.toList(rawLine), varByName::containsKey,
                    ) {
                        parseNum(it, "nonlinear objective constant", keepDecimals).toSourceNumber()
                    }
                }

                Section.NLCONS -> checkNotNull(nonlinearRows).add(lineFields.toList(rawLine))

                else -> Unit // NAME data / ENDATA / NONE
            }
        }

        val semiColumns = vars.filter { it.semiRange }.mapTo(HashSet()) { it.name }
        val binaryColumns = vars.filter { it.binary }.mapTo(HashSet()) { it.name }
        for (column in binaryColumns) {
            if (column in semiColumns) mpsError("column '$column' cannot be both binary and semi-continuous")
        }
        val ordered = orderedSets?.finish(semiColumns)
        val generalConstraints = general?.finish().orEmpty()
        val functions = general?.functions.orEmpty()
        val expressionRows = nonlinearRows?.finish().orEmpty()
        for (row in expressionRows) {
            if (row.name != null && rowByName.containsKey(row.name)) mpsError("duplicate nonlinear row '${row.name}'")
        }
        val expressions = MipExpressionSections(nonlinearObjective?.finish(::mpsError), expressionRows)
            .takeUnless { it.isEmpty }
        for (constraint in generalConstraints) {
            for (columnName in constraint.binaryColumns) {
                val variable = checkNotNull(varByName.get(columnName))
                if (variable.semiRange) mpsError("a logical operand cannot be semi-continuous")
                variable.integer = true
            }
        }
        val hasExtensions = ordered != null || semiColumns.isNotEmpty() || binaryColumns.isNotEmpty() ||
            generalConstraints.isNotEmpty() || functions.isNotEmpty() || expressions != null
        val extensions = if (hasExtensions) {
            MpsExtensions(
                semiColumns, ordered?.orderedSets.orEmpty(), generalConstraints, functions.toList(), expressions,
                binaryColumns,
            )
        } else null
        return build(name, sense ?: ObjectiveSense.MINIMIZE, rows, vars, objectiveRow, keepDecimals, semanticOverrides)
            .withExtensions(extensions).withQuadratics(quadratics?.capture())
    }

    private fun openSection(fields: List<String>): Section = when (fields[0].uppercase()) {
        "NAME" -> Section.NAME
        "OBJSENSE" -> Section.OBJSENSE
        "ROWS" -> Section.ROWS
        "LAZYCONS" -> Section.LAZYCONS
        "USERCUTS" -> Section.USERCUTS
        "COLUMNS" -> Section.COLUMNS
        "RHS" -> Section.RHS
        "RANGES" -> Section.RANGES
        "BOUNDS" -> Section.BOUNDS
        "INDICATORS" -> Section.INDICATORS
        "SOS" -> Section.SOS
        "GENCONS" -> Section.GENCONS
        "QUADOBJ" -> Section.QUADOBJ
        "QMATRIX" -> Section.QMATRIX
        "QCMATRIX" -> Section.QCMATRIX
        "NLOBJ" -> Section.NLOBJ
        "NLCONS" -> Section.NLCONS
        "ENDATA" -> Section.ENDATA
        else -> throw MpsFormatException("unknown section header '${fields[0]}'")
    }

    private fun matrixRow(fields: List<String>, rows: NameTable<Row>): String {
        if (fields.size != 2) mpsError("QCMATRIX requires one constraint name")
        val name = fields[1]
        val row = rows.get(name) ?: mpsError("QCMATRIX references unknown constraint '$name'")
        if (row.type == RowType.OBJECTIVE || row.type == RowType.FREE) {
            mpsError("QCMATRIX requires a bounded constraint row")
        }
        return name
    }

    private fun isSenseValue(line: String, fields: LineFields): Boolean = fields.count == 1 && (
        fields.equalsIgnoreCase(line, 0, "MIN") ||
            fields.equalsIgnoreCase(line, 0, "MINIMIZE") ||
            fields.equalsIgnoreCase(line, 0, "MAX") ||
            fields.equalsIgnoreCase(line, 0, "MAXIMIZE")
        )

    private fun readSense(fields: List<String>, declared: ObjectiveSense?): ObjectiveSense {
        val sense = when (fields.singleOrNull()?.uppercase()) {
            "MIN", "MINIMIZE" -> ObjectiveSense.MINIMIZE
            "MAX", "MAXIMIZE" -> ObjectiveSense.MAXIMIZE
            else -> mpsError("unknown OBJSENSE value '${fields.joinToString(" ")}'")
        }
        if (declared != null && declared != sense) mpsError("contradictory OBJSENSE values")
        return sense
    }

    // `<type> <name>`. The caller carries the objective row because rescanning parsed rows per free row
    // is quadratic on a free-row-heavy file.
    private fun readRow(
        line: String,
        fields: LineFields,
        rows: MutableList<Row>,
        rowByName: NameTable<Row>,
        objectiveRow: Row?,
        keepDecimals: Boolean,
    ): Row? {
        if (fields.count < 2) {
            throw MpsFormatException(
                "ROWS line needs a type and a name: '${fields.toList(line).joinToString(" ")}'",
            )
        }
        val typeStart = fields.starts[0]
        val typeLen = fields.ends[0] - typeStart
        val typeChar = if (typeLen == 1) line[typeStart].uppercaseChar() else '\u0000'
        // Extra fields on an `N` row give the priority, weight and tolerances of a multi-objective model.
        if (typeChar == 'N' && fields.count > 2) {
            mpsError("multi-objective fields on row '${fields.text(line, 1)}' are not supported")
        }
        // The first free (`N`) row is the objective; any further `N` rows are ignored non-constraint rows.
        val type = when (typeChar) {
            'N' -> if (objectiveRow == null) RowType.OBJECTIVE else RowType.FREE
            'L' -> RowType.LE
            'G' -> RowType.GE
            'E' -> RowType.EQ
            else -> throw MpsFormatException("unknown ROWS type '${fields.text(line, 0)}'")
        }
        val rowName = fields.text(line, 1)
        val row = Row(rowName, type, keepDecimals)
        if (rowByName.put(rowName, row) != null) {
            mpsError("duplicate ROWS name '$rowName'")
        }
        rows.add(row)
        return objectiveRow ?: row.takeIf { it.type == RowType.OBJECTIVE }
    }

    // Returns +1 for INTORG, -1 for INTEND, 0 for an ordinary column line.
    // A numeric entry for a row named MARKER is an ordinary coefficient.
    private fun checkMarker(line: String, fields: LineFields): Int {
        if (fields.count !in 2..3) return 0
        val markerIdx = fields.count - 2
        if (!equalsIgnoreCaseUnquoted(line, fields.starts[markerIdx], fields.ends[markerIdx], "MARKER")) return 0
        val lastIdx = fields.count - 1
        return when {
            equalsIgnoreCaseUnquoted(line, fields.starts[lastIdx], fields.ends[lastIdx], "INTORG") -> 1
            equalsIgnoreCaseUnquoted(line, fields.starts[lastIdx], fields.ends[lastIdx], "INTEND") -> -1
            else -> 0
        }
    }

    private fun equalsIgnoreCaseUnquoted(line: String, start: Int, end: Int, expected: String): Boolean {
        var s = start
        var e = end
        if (e - s >= 2 && line[s] == '\'' && line[e - 1] == '\'') {
            s++
            e--
        }
        val len = e - s
        return len == expected.length && line.regionMatches(s, expected, 0, len, ignoreCase = true)
    }

    // `<col> <row> <val> [<row> <val>]`.
    private fun readColumn(
        line: String,
        fields: LineFields,
        rowByName: NameTable<Row>,
        vars: MutableList<Var>,
        varByName: NameTable<Var>,
        lastVar: Var?,
        inMarker: Boolean,
        keepDecimals: Boolean,
    ): Var {
        val v = if (lastVar != null && fields.equalsExact(line, 0, lastVar.name)) {
            lastVar
        } else {
            val colStart = fields.starts[0]
            val colEnd = fields.ends[0]
            varByName.get(line, colStart, colEnd) ?: run {
                val colName = line.substring(colStart, colEnd)
                Var(colName, vars.size).also {
                    vars.add(it)
                    varByName.put(colName, it)
                }
            }
        }
        if (inMarker) v.integer = true
        var i = 1
        while (i < fields.count) {
            if (i + 1 >= fields.count) {
                throw MpsFormatException("COLUMNS entry '${v.name}' missing value for row '${fields.text(line, i)}'")
            }
            val row = rowByName.get(line, fields.starts[i], fields.ends[i])
                ?: throw MpsFormatException("COLUMNS entry references unknown row '${fields.text(line, i)}'")
            if (!keepDecimals) {
                val value = parseDoubleNum(
                    line, fields.starts[i + 1], fields.ends[i + 1], "coefficient", marker = false,
                )
                row.addBinary(v.index, value)
            } else {
                val number = parseNum(fields.text(line, i + 1), "coefficient", keepDecimals = true)
                row.addExact(v.index, number)
            }
            i += 2
        }
        return v
    }

    // A value against the objective row becomes the negated objective constant in build.
    private fun readRhs(
        line: String,
        fields: LineFields,
        rowByName: NameTable<Row>,
        vector: VectorSelection,
        keepDecimals: Boolean,
    ) {
        if (!keepDecimals) {
            forEachRowDouble(line, fields, rowByName, "RHS", vector) { row, value -> row.rhsDouble = value }
        } else {
            forEachRowExact(line, fields, rowByName, "RHS", vector) { row, value -> row.rhsExact = value }
        }
    }

    private fun readRanges(
        line: String,
        fields: LineFields,
        rowByName: NameTable<Row>,
        vector: VectorSelection,
        keepDecimals: Boolean,
    ) {
        if (!keepDecimals) {
            forEachRowDouble(line, fields, rowByName, "RANGES", vector) { row, value ->
                row.hasRange = true
                row.rangeDouble = value
            }
        } else {
            forEachRowExact(line, fields, rowByName, "RANGES", vector) { row, value -> row.rangeExact = value }
        }
    }

    private inline fun forEachRowDouble(
        line: String,
        fields: LineFields,
        rowByName: NameTable<Row>,
        section: String,
        vector: VectorSelection,
        apply: (Row, Double) -> Unit,
    ) {
        if (fields.count < 2) {
            mpsError("$section line needs a row and a value: '${fields.toList(line).joinToString(" ")}'")
        }
        // Set names are optional, and may coincide with row names. Field parity is unambiguous: an
        // optional name followed by row/value pairs has an odd field count.
        val start = if (fields.count % 2 == 0) 0 else 1
        val admitted = if (start == 1) vector.admits(line, fields.starts[0], fields.ends[0])
        else vector.admits(line, -1, -1)
        var i = start
        while (i < fields.count) {
            if (i + 1 >= fields.count) {
                throw MpsFormatException("$section entry missing value for row '${fields.text(line, i)}'")
            }
            val row = rowByName.get(line, fields.starts[i], fields.ends[i])
                ?: throw MpsFormatException("$section references unknown row '${fields.text(line, i)}'")
            val number = parseDoubleNum(
                line,
                fields.starts[i + 1],
                fields.ends[i + 1],
                "$section value",
                marker = row.type != RowType.OBJECTIVE,
            )
            if (admitted) apply(row, number)
            i += 2
        }
    }

    private inline fun forEachRowExact(
        line: String,
        fields: LineFields,
        rowByName: NameTable<Row>,
        section: String,
        vector: VectorSelection,
        apply: (Row, MpsSourceNumber) -> Unit,
    ) {
        if (fields.count < 2) {
            mpsError("$section line needs a row and a value: '${fields.toList(line).joinToString(" ")}'")
        }
        val start = if (fields.count % 2 == 0) 0 else 1
        val admitted = if (start == 1) vector.admits(line, fields.starts[0], fields.ends[0])
        else vector.admits(line, -1, -1)
        var i = start
        while (i < fields.count) {
            if (i + 1 >= fields.count) {
                throw MpsFormatException("$section entry missing value for row '${fields.text(line, i)}'")
            }
            val row = rowByName.get(line, fields.starts[i], fields.ends[i])
                ?: throw MpsFormatException("$section references unknown row '${fields.text(line, i)}'")
            val number = parseNum(
                fields.text(line, i + 1), "$section value", keepDecimals = true, marker = row.type != RowType.OBJECTIVE,
            )
            if (admitted) apply(row, number)
            i += 2
        }
    }

    // `IF <row> <col> <0|1>`: `col == value ⇒ row holds`. Some writers omit the `IF`.
    private fun readIndicators(fields: List<String>, rowByName: NameTable<Row>, varByName: NameTable<Var>) {
        val rest = if (fields.isNotEmpty() && fields[0].equals("IF", true)) fields.drop(1) else fields
        if (rest.size < 3) {
            mpsError("INDICATORS line needs a row, a column and a value: '${fields.joinToString(" ")}'")
        }
        val row = rowByName.get(rest[0]) ?: mpsError("INDICATORS references unknown row '${rest[0]}'")
        val v = varByName.get(rest[1]) ?: mpsError("INDICATORS references unknown column '${rest[1]}'")
        val whenOne = when (parseNum(rest[2], "INDICATORS value", keepDecimals = true).smallIntOrNull()) {
            1L -> true
            0L -> false
            else -> mpsError("INDICATORS value must be 0 or 1, got '${rest[2]}'")
        }
        mpsErrorIf(row.indicator != null) { "INDICATORS has more than one entry for row '${row.name}'" }
        row.indicator = MpsIndicator(v.index, whenOne)
    }

    private fun readBounds(
        line: String,
        fields: LineFields,
        varByName: NameTable<Var>,
        vector: VectorSelection,
        keepDecimals: Boolean,
    ) {
        if (fields.count < 2) {
            throw MpsFormatException("BOUNDS line too short: '${fields.toList(line).joinToString(" ")}'")
        }
        val typeStart = fields.starts[0]
        val typeLen = fields.ends[0] - typeStart
        val typeCode = if (typeLen == 2) {
            (line[typeStart].uppercaseChar().code shl 8) or line[typeStart + 1].uppercaseChar().code
        } else {
            -1
        }
        val valueless = typeCode == BOUND_FR || typeCode == BOUND_MI || typeCode == BOUND_PL || typeCode == BOUND_BV
        if (!valueless && fields.count < 3) {
            mpsError("BOUNDS ${fields.text(line, 0).uppercase()} entry needs a column and a value: " +
                "'${fields.toList(line).joinToString(" ")}'")
        }
        // Fields are positional: `<type> [bound-set] <column> [value]`. A value-less entry may carry a
        // redundant trailing value (`BV B x 1`) only when the bound-set field is present.
        val columnAt = when {
            !valueless -> when (fields.count) {
                3 -> 1
                4 -> 2
                else -> mpsError("BOUNDS ${fields.text(line, 0).uppercase()} entry has unexpected fields: " +
                    "'${fields.toList(line).joinToString(" ")}'")
            }

            fields.count == 2 -> 1
            fields.count == 3 || fields.count == 4 -> 2
            else -> mpsError("BOUNDS ${fields.text(line, 0).uppercase()} entry has unexpected fields: " +
                "'${fields.toList(line).joinToString(" ")}'")
        }
        val v = varByName.get(line, fields.starts[columnAt], fields.ends[columnAt])
            ?: throw MpsFormatException("BOUNDS references unknown column '${fields.text(line, columnAt)}'")
        if (!keepDecimals) {
            val value = if (valueless) {
                if (fields.count == 4) {
                    parseDoubleNum(line, fields.starts[3], fields.ends[3], "bound value", marker = true)
                }
                0.0
            } else {
                val last = fields.count - 1
                parseDoubleNum(line, fields.starts[last], fields.ends[last], "bound value", marker = true)
            }
            val admitted = if (columnAt == 2) vector.admits(line, fields.starts[1], fields.ends[1])
            else vector.admits(line, -1, -1)
            if (admitted) applyDoubleBound(v, typeCode, value, line, fields)
        } else {
            val value = if (valueless) {
                if (fields.count == 4) {
                    parseDoubleNum(line, fields.starts[3], fields.ends[3], "bound value", marker = true)
                }
                MpsSourceNumber.ZERO
            } else {
                parseNum(fields.text(line, fields.count - 1), "bound value", keepDecimals = true, marker = true)
            }
            val admitted = if (columnAt == 2) vector.admits(line, fields.starts[1], fields.ends[1])
            else vector.admits(line, -1, -1)
            if (admitted) applyExactBound(v, typeCode, value, line, fields)
        }
    }

    private fun Var.declareLowerDouble(has: Boolean, value: Double) {
        hasLower = has
        lowerDouble = value
        explicitLower = true
    }

    private fun Var.declareUpperDouble(has: Boolean, value: Double) {
        hasUpper = has
        upperDouble = value
        explicitUpper = true
    }

    private fun Var.declareLowerExact(value: MpsSourceNumber?) {
        lowerExact = value
        explicitLower = true
    }

    private fun Var.declareUpperExact(value: MpsSourceNumber?) {
        upperExact = value
        explicitUpper = true
    }

    private fun applyDoubleBound(v: Var, typeCode: Int, value: Double, line: String, fields: LineFields) {
        when (typeCode) {
            BOUND_UP -> {
                v.declareUpperDouble(true, value)
                if (value < 0.0 && !v.explicitLower) v.hasLower = false
            }

            BOUND_LO -> v.declareLowerDouble(true, value)

            BOUND_FX -> {
                v.declareLowerDouble(true, value)
                v.declareUpperDouble(true, value)
            }

            BOUND_FR -> {
                v.declareLowerDouble(false, 0.0)
                v.declareUpperDouble(false, 0.0)
            }

            BOUND_MI -> v.declareLowerDouble(false, 0.0)

            BOUND_PL -> v.declareUpperDouble(false, 0.0)

            BOUND_BV -> {
                v.integer = true
                v.binary = true
                v.declareLowerDouble(true, 0.0)
                v.declareUpperDouble(true, 1.0)
            }

            BOUND_UI -> {
                v.integer = true
                v.declareUpperDouble(true, value)
            }

            BOUND_SC, BOUND_SI -> {
                v.semiRange = true
                v.integer = v.integer || typeCode == BOUND_SI
                v.declareUpperDouble(true, value)
            }

            BOUND_LI -> {
                v.integer = true
                v.declareLowerDouble(true, value)
            }

            else -> throw MpsFormatException("unknown BOUNDS type '${fields.text(line, 0).uppercase()}'")
        }
    }

    private fun applyExactBound(v: Var, typeCode: Int, value: MpsSourceNumber, line: String, fields: LineFields) {
        when (typeCode) {
            BOUND_UP -> {
                v.declareUpperExact(value)
                if (value.sign < 0 && !v.explicitLower) v.lowerExact = null
            }

            BOUND_LO -> v.declareLowerExact(value)

            BOUND_FX -> {
                v.declareLowerExact(value)
                v.declareUpperExact(value)
            }

            BOUND_FR -> {
                v.declareLowerExact(null)
                v.declareUpperExact(null)
            }

            BOUND_MI -> v.declareLowerExact(null)

            BOUND_PL -> v.declareUpperExact(null)

            BOUND_BV -> {
                v.integer = true
                v.binary = true
                v.declareLowerExact(MpsSourceNumber.ZERO)
                v.declareUpperExact(MpsSourceNumber.ONE)
            }

            BOUND_UI -> {
                v.integer = true
                v.declareUpperExact(value)
            }

            BOUND_SC, BOUND_SI -> {
                v.semiRange = true
                v.integer = v.integer || typeCode == BOUND_SI
                v.declareUpperExact(value)
            }

            BOUND_LI -> {
                v.integer = true
                v.declareLowerExact(value)
            }

            else -> throw MpsFormatException("unknown BOUNDS type '${fields.text(line, 0).uppercase()}'")
        }
    }

    private fun build(
        name: String,
        sense: ObjectiveSense,
        rows: List<Row>,
        vars: List<Var>,
        objectiveRow: Row?,
        keepDecimals: Boolean,
        semanticOverrides: SemanticOverrides,
    ): MpsModel {
        // The retained linear source admits integer triggers only, so a continuous one is malformed input.
        rows.forEach { row ->
            row.indicator?.let { indicator ->
                val trigger = vars[indicator.column]
                mpsErrorIf(!trigger.integer) {
                    "INDICATORS column '${trigger.name}' of row '${row.name}' must be an integer column"
                }
            }
        }
        return if (!keepDecimals) {
            buildBinary(name, sense, rows, vars, objectiveRow, semanticOverrides)
        } else {
            buildExact(name, sense, rows, vars, objectiveRow, semanticOverrides)
        }
    }

    private fun buildBinary(
        name: String,
        sense: ObjectiveSense,
        rows: List<Row>,
        vars: List<Var>,
        objectiveRow: Row?,
        semanticOverrides: SemanticOverrides,
    ): MpsModel {
        vars.forEach { v ->
            if (v.semiRange && !v.explicitLower) {
                v.hasLower = true
                v.lowerDouble = 1.0
            }
            if (v.integer && !v.explicitLower && !v.explicitUpper) {
                v.hasUpper = true
                v.upperDouble = 1.0
            }
        }
        val variables = vars.map {
            MpsVar(
                it.name,
                it.integer,
                if (it.hasLower) it.lowerDouble else null,
                if (it.hasUpper) it.upperDouble else null,
            )
        }
        val constraints = ArrayList<MpsConstraint>(rows.size)
        for (row in rows) {
            if (row.type == RowType.OBJECTIVE || row.type == RowType.FREE) continue
            val indices = row.toIndicesArray()
            val coeffs = row.toBinaryCoeffsArray()
            val (lower, upper) = binaryBounds(row)
            constraints += MpsConstraint(row.name, indices, coeffs, lower, upper, row.indicator)
        }
        val objective = if (objectiveRow == null) {
            MpsObjective("", emptyIntArray(), emptyDoubleArray(), 0.0)
        } else {
            MpsObjective(
                objectiveRow.name,
                objectiveRow.toIndicesArray(),
                objectiveRow.toBinaryCoeffsArray(),
                -objectiveRow.rhsDouble,
            )
        }
        val origins = vars.map {
            if (it.explicitLower || it.explicitUpper) MpsRangeOrigin.PARSED else MpsRangeOrigin.IMPLICIT
        }
        return MpsModel(name, sense, objective, variables, constraints, mpsSemantics, semanticOverrides)
            .withBinaryRanges(MpsBinaryRanges(variables, origins))
    }

    private fun buildExact(
        name: String,
        sense: ObjectiveSense,
        rows: List<Row>,
        vars: List<Var>,
        objectiveRow: Row?,
        semanticOverrides: SemanticOverrides,
    ): MpsModel {
        vars.forEach { v ->
            if (v.semiRange && !v.explicitLower) v.lowerExact = MpsSourceNumber.ONE
            if (v.integer && !v.explicitLower && !v.explicitUpper) {
                v.upperExact = MpsSourceNumber.ONE
            }
        }
        val variables = vars.map { MpsVar(it.name, it.integer, it.lowerExact?.double, it.upperExact?.double) }
        val constraints = ArrayList<MpsConstraint>(rows.size)
        val constraintCoefficients = ArrayList<List<MpsSourceNumber>>(rows.size)
        val constraintBounds = ArrayList<Pair<MpsSourceNumber?, MpsSourceNumber?>>(rows.size)
        for (row in rows) {
            if (row.type == RowType.OBJECTIVE || row.type == RowType.FREE) continue
            val indices = row.toIndicesArray()
            val decimals = row.toExactCoeffsList()
            val coeffs = DoubleArray(indices.size) { decimals[it].double }
            val sides = exactBounds(row)
            constraints += MpsConstraint(
                row.name, indices, coeffs, sides.first?.double, sides.second?.double, row.indicator,
            )
            constraintCoefficients.add(decimals)
            constraintBounds.add(sides)
        }
        // An objective RHS `b` names a constant `-b` on the objective's value (it sits on the rhs side).
        val objectiveConstant = objectiveRow?.rhsExact?.negated() ?: MpsSourceNumber.ZERO
        val objectiveDecimals = objectiveRow?.toExactCoeffsList().orEmpty()
        val objective = if (objectiveRow == null) {
            MpsObjective("", emptyIntArray(), emptyDoubleArray(), 0.0)
        } else {
            val indices = objectiveRow.toIndicesArray()
            val coeffs = DoubleArray(indices.size) { objectiveDecimals[it].double }
            MpsObjective(objectiveRow.name, indices, coeffs, objectiveConstant.double)
        }
        val source = MpsSourceNumbers(
            vars.map { it.lowerExact to it.upperExact },
            constraintCoefficients,
            constraintBounds,
            objectiveDecimals,
            objectiveConstant,
            explicitVariableRanges = vars.map { it.explicitLower || it.explicitUpper },
        )
        val declared = mpsSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return MpsModel(name, sense, objective, variables, constraints, declared, semanticOverrides)
            .withSourceNumbers(source)
    }

    private fun binaryBounds(row: Row): Pair<Double?, Double?> {
        if (!row.hasRange) {
            return when (row.type) {
                RowType.LE -> null to row.rhsDouble
                RowType.GE -> row.rhsDouble to null
                RowType.EQ -> row.rhsDouble to row.rhsDouble
                else -> null to null
            }
        }
        val rhs = row.rhsDouble
        val range = row.rangeDouble
        val side = when (row.type) {
            RowType.LE -> rhs - abs(range)
            RowType.GE -> rhs + abs(range)
            RowType.EQ -> rhs + range
            else -> return null to null
        }
        mpsErrorIf(side.isNaN()) { "indeterminate binary64 range in row '${row.name}'; use zero feasibility tolerance" }
        return when (row.type) {
            RowType.LE -> side to rhs
            RowType.GE -> rhs to side
            else -> if (range < 0.0) side to rhs else rhs to side
        }
    }

    private fun exactBounds(row: Row): Pair<MpsSourceNumber?, MpsSourceNumber?> {
        val r = row.rangeExact
        if (r == null) {
            return when (row.type) {
                RowType.LE -> null to row.rhsExact
                RowType.GE -> row.rhsExact to null
                RowType.EQ -> row.rhsExact to row.rhsExact
                else -> null to null
            }
        }
        return applyRange(row.type, row.rhsExact, r)
    }

    // `L`: `[rhs − |R|, rhs]`; `G`: `[rhs, rhs + |R|]`; `E`: `[rhs, rhs + R]` when `R ≥ 0`, else `[rhs + R, rhs]`.
    private fun applyRange(
        type: RowType,
        rhs: MpsSourceNumber,
        range: MpsSourceNumber,
    ): Pair<MpsSourceNumber?, MpsSourceNumber?> = when (type) {
        RowType.LE -> rhs.minus(range.absolute()) to rhs
        RowType.GE -> rhs to rhs.plus(range.absolute())
        RowType.EQ -> if (range.sign >= 0) rhs to rhs.plus(range) else rhs.plus(range) to rhs
        else -> null to null
    }

    // A bound or row side may exceed binary64: its exact value decides whether it is an infinity marker, and its
    // projection is then infinite. A coefficient has no such reading, so it must project to a finite value.
    private fun parseDoubleNum(line: String, start: Int, end: Int, role: String, marker: Boolean): Double {
        val value = parseSignedDecimalDouble(line, start, end, allowDExponent = true, allowInfinite = marker)
        if (value.isNaN()) invalidNumber(role, line.substring(start, end))
        return value
    }

    private fun parseNum(token: String, role: String, keepDecimals: Boolean, marker: Boolean = false): MpsSourceNumber {
        if (!keepDecimals) {
            val projection = parseSignedDecimalDouble(token, 0, token.length, allowDExponent = true,
                allowInfinite = marker)
            if (projection.isNaN()) invalidNumber(role, token)
            return MpsSourceNumber.binaryProjection(projection)
        }
        val normalized = token.replace('D', 'E').replace('d', 'E')
        val projection = normalized.toDoubleOrNull()?.takeIf { it.isFinite() || (marker && !it.isNaN()) }
            ?: invalidNumber(role, token)
        val negative = normalized.startsWith('-')
        val unsigned = normalized.removePrefix("-").removePrefix("+")
        val parsed = parseUnsignedDecimal(unsigned) ?: invalidNumber(role, token)
        if (parsed.isZero) return MpsSourceNumber.decimal(0L, 0, projection)
        val signed = if (negative) -parsed.significand else parsed.significand
        return if (signed.magnitudeBitLength() < Long.SIZE_BITS) {
            MpsSourceNumber.decimal(signed.toLongExact(), parsed.scale, projection)
        } else {
            MpsSourceNumber.decimal(signed, parsed.scale, projection)
        }
    }

    private fun invalidNumber(role: String, token: String): Nothing =
        throw MpsFormatException("$role must be a finite number: '$token'")

    private const val BOUND_UP = ('U'.code shl 8) or 'P'.code
    private const val BOUND_LO = ('L'.code shl 8) or 'O'.code
    private const val BOUND_FX = ('F'.code shl 8) or 'X'.code
    private const val BOUND_FR = ('F'.code shl 8) or 'R'.code
    private const val BOUND_MI = ('M'.code shl 8) or 'I'.code
    private const val BOUND_PL = ('P'.code shl 8) or 'L'.code
    private const val BOUND_BV = ('B'.code shl 8) or 'V'.code
    private const val BOUND_UI = ('U'.code shl 8) or 'I'.code
    private const val BOUND_SC = ('S'.code shl 8) or 'C'.code
    private const val BOUND_SI = ('S'.code shl 8) or 'I'.code
    private const val BOUND_LI = ('L'.code shl 8) or 'I'.code
}

private inline fun mpsErrorIf(condition: Boolean, message: () -> String) {
    if (condition) mpsError(message())
}
