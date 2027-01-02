package com.eignex.klause.formats.mps

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipBinary64Terms
import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.MipTerms
import com.eignex.klause.formats.MipWrittenTerms
import com.eignex.klause.formats.NameIds
import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.parseSignedDecimalDouble
import com.eignex.klause.formats.parseUnsignedDecimal
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence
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
        val starts = IntArrayList()
        val ends = IntArrayList()
        val count: Int get() = starts.size
        var firstNonWhitespace = -1

        fun scan(line: String): Int {
            starts.clear()
            ends.clear()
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
                starts.add(start)
                ends.add(i)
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
    }

    private class NameTable<T : Any> {
        private val names = NameIds()
        private val entries = ArrayList<T>()
        val values: List<T> get() = entries

        fun get(line: String, start: Int, end: Int): T? = entries.getOrNull(names.idOf(line, start, end))

        fun get(key: String): T? = get(key, 0, key.length)

        fun containsKey(key: String): Boolean = get(key) != null

        // False when [key] already has a value, which stays.
        fun add(key: String, value: T): Boolean = names.intern(key) == entries.size && entries.add(value)
    }

    // A row keeps binary64 coefficients, or the written ones beside their projections.
    private class Row(val name: String, val type: RowType, keepDecimals: Boolean) {
        val binary: MipBinary64Terms? = if (keepDecimals) null else MipBinary64Terms(merges = true)
        val exact: MipWrittenTerms<MpsSourceNumber>? =
            if (keepDecimals) MipWrittenTerms(MpsSourceNumber::plus) else null

        var rhsDouble: Double = 0.0
        var rhsExact: MpsSourceNumber = MpsSourceNumber.ZERO
        var hasRange: Boolean = false
        var rangeDouble: Double = 0.0
        var rangeExact: MpsSourceNumber? = null
        var indicator: MpsIndicator? = null

        inline fun <T> withTerms(build: (IntArray, DoubleArray) -> T): T {
            if (exact != null) {
                val columns = exact.columns()
                return build(columns, DoubleArray(columns.size) { exact.coefficients[it].double })
            }
            val terms = checkNotNull(binary)
            mpsErrorIf(terms.overflowed) {
                "summed coefficient in row '$name' exceeds binary64; use zero feasibility tolerance"
            }
            val projected = terms.toTerms()
            return build(projected.columns, projected.coefficients)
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

        val explicitRange: Boolean get() = explicitLower || explicitUpper

        fun build(): MpsVar {
            // An SC or SI column without an explicit LO takes 0 or [1, ub].
            if (semiRange && !explicitLower) {
                hasLower = true
                lowerDouble = 1.0
                lowerExact = MpsSourceNumber.ONE
            }
            if (integer && !explicitRange) {
                hasUpper = true
                upperDouble = 1.0
                upperExact = MpsSourceNumber.ONE
            }
            return MpsVar(name, integer, if (hasLower) lowerDouble else null, if (hasUpper) upperDouble else null)
        }
    }

    // Differently named vectors of one section are alternative problem data, and the first one is the default choice.
    private class VectorSelection(val section: Section) {
        val role = "$section value"
        private var selected: String? = null
        private var hasAlternative = false
        private var hasUnnamed = false

        fun admits(line: String, fields: LineFields, nameAt: Int): Boolean {
            val current = selected
            if (nameAt < 0) hasUnnamed = true
            else if (current == null) selected = fields.text(line, nameAt)
            val admitted = nameAt < 0 || current == null || fields.equalsExact(line, nameAt, current)
            if (!admitted) hasAlternative = true
            if (hasUnnamed && hasAlternative) {
                mpsError("$section entries without a set name are ambiguous beside alternative sets")
            }
            return admitted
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
        val rowByName = NameTable<Row>()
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
        val rhsVector = VectorSelection(Section.RHS)
        val rangesVector = VectorSelection(Section.RANGES)
        val boundsVector = VectorSelection(Section.BOUNDS)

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
                        parseSourceNumber(it, "nonlinear constraint number", keepDecimals)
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
                    objectiveRow = readRow(rawLine, lineFields, rowByName, objectiveRow, keepDecimals)

                // A user cut is redundant by construction - it cuts no integer solution - so skipping it
                // loses only a tightening, never a solution.
                Section.USERCUTS -> Unit

                Section.COLUMNS -> {
                    val marker = checkMarker(rawLine, lineFields)
                    if (marker != 0) {
                        inIntegerMarker = marker > 0
                    } else {
                        lastColVar = readColumn(
                            rawLine, lineFields, rowByName, varByName, lastColVar, inIntegerMarker, keepDecimals,
                        )
                    }
                }

                Section.RHS -> readVector(rawLine, lineFields, rowByName, rhsVector, keepDecimals)

                Section.RANGES -> readVector(rawLine, lineFields, rowByName, rangesVector, keepDecimals)

                Section.BOUNDS -> readBounds(rawLine, lineFields, varByName, boundsVector, keepDecimals)

                Section.INDICATORS -> readIndicators(lineFields.toList(rawLine), rowByName, varByName)
                Section.SOS -> checkNotNull(orderedSets).read(
                    lineFields.toList(rawLine), lineFields.firstNonWhitespace, varByName::containsKey,
                ) {
                    parseSourceNumber(it, "SOS weight", keepDecimals = true)
                }

                Section.GENCONS -> checkNotNull(general).read(
                    lineFields.toList(rawLine), lineFields.firstNonWhitespace, varByName::containsKey,
                    number = { parseSourceNumber(it, "general constraint constant", keepDecimals) },
                    exactNumber = { parseSourceNumber(it, "polynomial degree", keepDecimals = true) },
                )

                Section.QUADOBJ, Section.QMATRIX, Section.QCMATRIX ->
                    checkNotNull(quadratics).read(lineFields.toList(rawLine), varByName::containsKey) {
                        parseSourceNumber(it, "quadratic coefficient", keepDecimals)
                    }

                Section.NLOBJ -> {
                    checkNotNull(nonlinearObjective).readMpsExpressionNode(
                        lineFields.toList(rawLine), varByName::containsKey,
                    ) {
                        parseSourceNumber(it, "nonlinear objective constant", keepDecimals)
                    }
                }

                Section.NLCONS -> checkNotNull(nonlinearRows).add(lineFields.toList(rawLine))

                else -> Unit // NAME data / ENDATA / NONE
            }
        }

        val vars = varByName.values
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
        return build(
            name, sense ?: ObjectiveSense.MINIMIZE, rowByName.values, vars, objectiveRow,
            keepDecimals, semanticOverrides,
        ).withExtensions(extensions).withQuadratics(quadratics?.capture())
    }

    private fun openSection(fields: List<String>): Section {
        val header = fields[0].uppercase()
        return Section.entries.firstOrNull { it != Section.NONE && it.name == header }
            ?: throw MpsFormatException("unknown section header '${fields[0]}'")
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

    private fun isSenseValue(line: String, fields: LineFields): Boolean =
        fields.count == 1 && senseNamed(fields.text(line, 0)) != null

    private fun senseNamed(value: String): ObjectiveSense? = when (value.uppercase()) {
        "MIN", "MINIMIZE" -> ObjectiveSense.MINIMIZE
        "MAX", "MAXIMIZE" -> ObjectiveSense.MAXIMIZE
        else -> null
    }

    private fun readSense(fields: List<String>, declared: ObjectiveSense?): ObjectiveSense {
        val sense = fields.singleOrNull()?.let(::senseNamed)
            ?: mpsError("unknown OBJSENSE value '${fields.joinToString(" ")}'")
        if (declared != null && declared != sense) mpsError("contradictory OBJSENSE values")
        return sense
    }

    // `<type> <name>`. The caller carries the objective row because rescanning parsed rows per free row
    // is quadratic on a free-row-heavy file.
    private fun readRow(
        line: String,
        fields: LineFields,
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
        if (!rowByName.add(rowName, row)) {
            mpsError("duplicate ROWS name '$rowName'")
        }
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
                Var(colName, varByName.values.size).also { varByName.add(colName, it) }
            }
        }
        if (inMarker) v.integer = true
        forEachRow(line, fields, rowByName, keepDecimals) { row, value, written ->
            if (written == null) checkNotNull(row.binary).add(v.index, value)
            else checkNotNull(row.exact).add(v.index, written)
        }
        return v
    }

    private fun readVector(
        line: String,
        fields: LineFields,
        rowByName: NameTable<Row>,
        vector: VectorSelection,
        keepDecimals: Boolean,
    ) {
        if (fields.count < 2) {
            mpsError("${vector.section} line needs a row and a value: '${fields.toList(line).joinToString(" ")}'")
        }
        forEachRow(line, fields, rowByName, keepDecimals, vector = vector) { row, value, written ->
            if (vector.section == Section.RHS) {
                row.rhsDouble = value
                if (written != null) row.rhsExact = written
            } else {
                row.hasRange = true
                row.rangeDouble = value
                row.rangeExact = written
            }
        }
    }

    private inline fun readNumber(
        line: String,
        fields: LineFields,
        index: Int,
        role: String,
        marker: Boolean,
        keepDecimals: Boolean,
        use: (value: Double, written: MpsSourceNumber?) -> Unit,
    ) {
        val written = if (keepDecimals) parseDecimal(fields.text(line, index), role, marker) else null
        val value = written?.double
            ?: parseDoubleNum(line, fields.starts[index], fields.ends[index], role, marker)
        use(value, written)
    }

    private inline fun forEachRow(
        line: String,
        fields: LineFields,
        rowByName: NameTable<Row>,
        keepDecimals: Boolean,
        vector: VectorSelection? = null,
        visit: (Row, Double, MpsSourceNumber?) -> Unit,
    ) {
        // A set name may coincide with a row name. Only a named vector has an odd field count.
        var i = if (vector == null) 1 else fields.count % 2
        val admitted = vector?.admits(line, fields, i - 1) ?: true
        val role = vector?.role ?: "coefficient"
        while (i < fields.count) {
            if (i + 1 >= fields.count) {
                mpsError("COLUMNS entry '${fields.text(line, 0)}' missing value for row '${fields.text(line, i)}'")
            }
            val row = rowByName.get(line, fields.starts[i], fields.ends[i])
                ?: mpsError("${vector?.section ?: "COLUMNS entry"} references unknown row '${fields.text(line, i)}'")
            val marker = vector != null && row.type != RowType.OBJECTIVE
            readNumber(line, fields, i + 1, role, marker, keepDecimals) { value, written ->
                if (admitted) visit(row, value, written)
            }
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
        val whenOne = when (parseSourceNumber(rest[2], "INDICATORS value", keepDecimals = true).smallIntOrNull()) {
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
        if (fields.count > 4) {
            mpsError("BOUNDS ${fields.text(line, 0).uppercase()} entry has unexpected fields: " +
                "'${fields.toList(line).joinToString(" ")}'")
        }
        val columnAt = if (fields.count == 2 || (!valueless && fields.count == 3)) 1 else 2
        val v = varByName.get(line, fields.starts[columnAt], fields.ends[columnAt])
            ?: throw MpsFormatException("BOUNDS references unknown column '${fields.text(line, columnAt)}'")
        val last = fields.count - 1
        val nameAt = if (columnAt == 2) 1 else -1
        if (valueless) {
            if (fields.count == 4) parseDoubleNum(line, fields.starts[last], fields.ends[last], "bound value", true)
            if (vector.admits(line, fields, nameAt)) applyBound(v, typeCode, 0.0, null, line, fields)
        } else {
            readNumber(line, fields, last, "bound value", marker = true, keepDecimals) { value, written ->
                if (vector.admits(line, fields, nameAt)) applyBound(v, typeCode, value, written, line, fields)
            }
        }
    }

    private fun Var.declareLower(has: Boolean, value: Double = 0.0, written: MpsSourceNumber? = null) {
        hasLower = has
        lowerDouble = value
        lowerExact = written
        explicitLower = true
    }

    private fun Var.declareUpper(has: Boolean, value: Double = 0.0, written: MpsSourceNumber? = null) {
        hasUpper = has
        upperDouble = value
        upperExact = written
        explicitUpper = true
    }

    private fun applyBound(
        v: Var,
        typeCode: Int,
        value: Double,
        written: MpsSourceNumber?,
        line: String,
        fields: LineFields,
    ) {
        if (typeCode == BOUND_UI || typeCode == BOUND_LI || typeCode == BOUND_SI || typeCode == BOUND_BV) {
            v.integer = true
        }
        when (typeCode) {
            BOUND_UP, BOUND_UI -> {
                v.declareUpper(true, value, written)
                // A written value may be negative and still project to zero.
                val negative = if (written == null) value < 0.0 else written.sign < 0
                if (negative && !v.explicitLower) {
                    v.hasLower = false
                    v.lowerExact = null
                }
            }

            BOUND_LO, BOUND_LI -> v.declareLower(true, value, written)

            BOUND_FX -> {
                v.declareLower(true, value, written)
                v.declareUpper(true, value, written)
            }

            BOUND_FR -> {
                v.declareLower(false)
                v.declareUpper(false)
            }

            BOUND_MI -> v.declareLower(false)

            BOUND_PL -> v.declareUpper(false)

            BOUND_BV -> {
                v.binary = true
                v.declareLower(true, 0.0, MpsSourceNumber.ZERO)
                v.declareUpper(true, 1.0, MpsSourceNumber.ONE)
            }

            BOUND_SC, BOUND_SI -> {
                v.semiRange = true
                v.declareUpper(true, value, written)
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
        val variables = vars.map(Var::build)
        val constraints = ArrayList<MpsConstraint>(rows.size)
        val coefficients = if (keepDecimals) ArrayList<List<MpsSourceNumber>>(rows.size) else null
        val bounds = if (keepDecimals) ArrayList<Pair<MpsSourceNumber?, MpsSourceNumber?>>(rows.size) else null
        for (row in rows) {
            if (row.type == RowType.OBJECTIVE || row.type == RowType.FREE) continue
            constraints += row.withTerms { columns, values ->
                val lower: Double?
                val upper: Double?
                if (row.exact == null) {
                    val sides = binaryBounds(row)
                    lower = sides.first
                    upper = sides.second
                } else {
                    val sides = exactBounds(row)
                    checkNotNull(coefficients).add(row.exact.coefficients)
                    checkNotNull(bounds).add(sides)
                    lower = sides.first?.double
                    upper = sides.second?.double
                }
                MpsConstraint(row.name, columns, values, lower, upper, row.indicator)
            }
        }
        // An objective RHS b contributes the constant -b.
        val objective = objectiveRow?.withTerms { columns, values ->
            MpsObjective(objectiveRow.name, columns, values, -objectiveRow.rhsDouble)
        } ?: MpsObjective("", emptyIntArray(), emptyDoubleArray(), 0.0)
        if (!keepDecimals) {
            val origins = vars.map { if (it.explicitRange) MpsRangeOrigin.PARSED else MpsRangeOrigin.IMPLICIT }
            return MpsModel(name, sense, objective, variables, constraints, mpsSemantics, semanticOverrides)
                .withBinaryRanges(MpsBinaryRanges(variables, origins))
        }
        val source = MpsSourceNumbers(
            vars.map { it.lowerExact to it.upperExact },
            checkNotNull(coefficients),
            checkNotNull(bounds),
            objectiveRow?.exact?.coefficients.orEmpty(),
            objectiveRow?.rhsExact?.negated() ?: MpsSourceNumber.ZERO,
            explicitVariableRanges = vars.map { it.explicitRange },
        )
        val declared = mpsSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return MpsModel(name, sense, objective, variables, constraints, declared, semanticOverrides)
            .withSourceNumbers(source)
    }

    private fun binaryBounds(row: Row): Pair<Double?, Double?> {
        val rhs = row.rhsDouble
        val range = row.rangeDouble
        if (!row.hasRange) return rowSides(row.type, rhs, null, negativeRange = false)
        val end = when (row.type) {
            RowType.LE -> rhs - abs(range)
            RowType.GE -> rhs + abs(range)
            else -> rhs + range
        }
        mpsErrorIf(end.isNaN()) { "indeterminate binary64 range in row '${row.name}'; use zero feasibility tolerance" }
        return rowSides(row.type, rhs, end, negativeRange = range < 0.0)
    }

    private fun exactBounds(row: Row): Pair<MpsSourceNumber?, MpsSourceNumber?> {
        val rhs = row.rhsExact
        val range = row.rangeExact ?: return rowSides(row.type, rhs, null, negativeRange = false)
        val end = when (row.type) {
            RowType.LE -> rhs.minus(range.absolute())
            RowType.GE -> rhs.plus(range.absolute())
            else -> rhs.plus(range)
        }
        return rowSides(row.type, rhs, end, negativeRange = range.sign < 0)
    }

    // [end] is the end opposite [rhs] that a range `R` gives: `rhs - |R|` under `L`, `rhs + |R|` under `G` and
    // `rhs + R` under `E`.
    private fun <T : Any> rowSides(type: RowType, rhs: T, end: T?, negativeRange: Boolean): Pair<T?, T?> = when (type) {
        RowType.LE -> end to rhs
        RowType.GE -> rhs to end
        RowType.EQ -> if (negativeRange) end to rhs else rhs to (end ?: rhs)
        else -> null to null
    }

    // A bound or row side may exceed binary64: its exact value decides whether it is an infinity marker, and its
    // projection is then infinite. A coefficient has no such reading, so it must project to a finite value.
    private fun parseDoubleNum(line: String, start: Int, end: Int, role: String, marker: Boolean): Double {
        val value = parseSignedDecimalDouble(line, start, end, allowDExponent = true, allowInfinite = marker)
        if (value.isNaN()) invalidNumber(role, line.substring(start, end))
        return value
    }

    private fun parseSourceNumber(token: String, role: String, keepDecimals: Boolean): SourceNumber =
        if (keepDecimals) parseDecimal(token, role).source
        else SourceNumber.ofDouble(parseDoubleNum(token, 0, token.length, role, marker = false))

    private fun parseDecimal(token: String, role: String, marker: Boolean = false): MpsSourceNumber {
        val normalized = token.replace('D', 'E').replace('d', 'E')
        val projection = normalized.toDoubleOrNull()?.takeIf { it.isFinite() || (marker && !it.isNaN()) }
            ?: invalidNumber(role, token)
        val unsigned = normalized.removePrefix("-").removePrefix("+")
        val parsed = parseUnsignedDecimal(unsigned) ?: invalidNumber(role, token)
        return MpsSourceNumber.decimal(if (normalized.startsWith('-')) parsed.negated() else parsed, projection)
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
