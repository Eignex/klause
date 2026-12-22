package com.eignex.klause.formats.mps

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MAX_EXACT_DECIMAL_SCALE
import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.unaryMinus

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

    private class Row(val name: String, val type: RowType) {
        val coeffs = LinkedHashMap<Int, MpsSourceNumber>()
        var rhs = MpsSourceNumber.ZERO
        var range: MpsSourceNumber? = null
        var indicator: MpsIndicator? = null
    }

    private class Var(val name: String, val index: Int) {
        var integer = false
        var binary = false
        var lower: MpsSourceNumber? = MpsSourceNumber.ZERO
        var upper: MpsSourceNumber? = null // +infinity by default
        var explicitLower = false
        var explicitUpper = false
        var semiRange = false
    }

    // Differently named vectors of one section are alternative problem data, and the first one is the default choice.
    private class VectorSelection(private val section: String) {
        private var selected: String? = null
        private var hasAlternative = false
        private var hasUnnamed = false

        fun admits(vector: String?): Boolean {
            when {
                vector == null -> hasUnnamed = true
                selected == null -> selected = vector
                vector != selected -> hasAlternative = true
            }
            if (hasUnnamed && hasAlternative) {
                mpsError("$section entries without a set name are ambiguous beside alternative sets")
            }
            return vector == null || vector == selected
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
    fun parse(source: CharSource, semanticOverrides: SemanticOverrides): MpsModel {
        val keepDecimals = !mpsSemantics.resolve(semanticOverrides).relaxesFeasibility
        val rows = ArrayList<Row>()
        val rowByName = HashMap<String, Row>()
        val vars = ArrayList<Var>()
        val varByName = HashMap<String, Var>()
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
        var hasObjective = false
        val rhsVector = VectorSelection("RHS")
        val rangesVector = VectorSelection("RANGES")
        val boundsVector = VectorSelection("BOUNDS")

        for (rawLine in source.lineSequence()) {
            // Comments start with `*`; blank lines are skipped. A line with no leading whitespace and a
            // recognised keyword opens a new section, otherwise it is a data line for the current one.
            if (rawLine.isBlank() || rawLine.startsWith("*")) continue
            // `$` opens a comment that runs to end of line, so a data line may carry one after its
            // fields; taking the whole line as data reads the comment text as a row or column name.
            val fields = rawLine.trim().splitWhitespace().takeWhile { !it.startsWith("$") }
            if (fields.isEmpty()) continue
            if (!rawLine[0].isWhitespace()) {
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
                        parseNum(it, "nonlinear constraint number", keepDecimals).fraction
                    }
                }
                // Some files append non-model sections, such as branching priorities, after ENDATA.
                if (section == Section.ENDATA) break
                // OBJSENSE may state the direction on the header line itself.
                if (section == Section.OBJSENSE && fields.size > 1) sense = readSense(fields.drop(1), sense)
                if (objectiveRow == null) objectiveRow = rows.firstOrNull { it.type == RowType.OBJECTIVE }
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
                Section.OBJSENSE -> sense = readSense(fields, sense)

                // A lazy constraint is a constraint of the model; a solver may hold it back as an
                // efficiency choice, but dropping it would admit points the model forbids. Posted as an
                // ordinary row, which is correct and merely forgoes the lazy scheme.
                Section.ROWS, Section.LAZYCONS ->
                    hasObjective = readRow(fields, rows, rowByName, hasObjective)

                // A user cut is redundant by construction - it cuts no integer solution - so skipping it
                // loses only a tightening, never a solution.
                Section.USERCUTS -> Unit

                Section.COLUMNS ->
                    inIntegerMarker =
                        readColumn(fields, rowByName, vars, varByName, inIntegerMarker, keepDecimals)

                Section.RHS -> readRhs(fields, rowByName, rhsVector, keepDecimals)

                Section.RANGES -> readRanges(fields, rowByName, rangesVector, keepDecimals)

                Section.BOUNDS -> readBounds(fields, varByName, boundsVector, keepDecimals)

                Section.INDICATORS -> readIndicators(fields, rowByName, varByName)
                Section.SOS -> checkNotNull(orderedSets).read(
                    fields, rawLine.indexOfFirst { !it.isWhitespace() }, varByName::containsKey,
                ) {
                    parseNum(it, "SOS weight", keepDecimals = true).fraction
                }

                Section.GENCONS -> checkNotNull(general).read(
                    fields, rawLine.indexOfFirst { !it.isWhitespace() }, varByName::containsKey,
                    number = { parseNum(it, "general constraint constant", keepDecimals).fraction },
                    exactNumber = { parseNum(it, "polynomial degree", keepDecimals = true).fraction },
                )

                Section.QUADOBJ, Section.QMATRIX, Section.QCMATRIX ->
                    checkNotNull(quadratics).read(fields, varByName::containsKey) {
                        parseNum(it, "quadratic coefficient", keepDecimals).fraction
                    }

                Section.NLOBJ -> {
                    checkNotNull(nonlinearObjective).readMpsExpressionNode(fields, varByName::containsKey) {
                        parseNum(it, "nonlinear objective constant", keepDecimals).fraction
                    }
                }

                Section.NLCONS -> checkNotNull(nonlinearRows).add(fields)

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
            if (row.name in rowByName) mpsError("duplicate nonlinear row '${row.name}'")
        }
        val expressions = MipExpressionSections(nonlinearObjective?.finish(::mpsError), expressionRows)
            .takeUnless { it.isEmpty }
        for (constraint in generalConstraints) {
            for (columnName in constraint.binaryColumns) {
                val variable = varByName.getValue(columnName)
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

    private fun matrixRow(fields: List<String>, rows: Map<String, Row>): String {
        if (fields.size != 2) mpsError("QCMATRIX requires one constraint name")
        val name = fields[1]
        val row = rows[name] ?: mpsError("QCMATRIX references unknown constraint '$name'")
        if (row.type == RowType.OBJECTIVE || row.type == RowType.FREE) {
            mpsError("QCMATRIX requires a bounded constraint row")
        }
        return name
    }

    private fun readSense(fields: List<String>, declared: ObjectiveSense?): ObjectiveSense {
        val sense = when (fields.singleOrNull()?.uppercase()) {
            "MIN", "MINIMIZE" -> ObjectiveSense.MINIMIZE
            "MAX", "MAXIMIZE" -> ObjectiveSense.MAXIMIZE
            else -> mpsError("unknown OBJSENSE value '${fields.joinToString(" ")}'")
        }
        if (declared != null && declared != sense) mpsError("contradictory OBJSENSE values")
        return sense
    }

    // `<type> <name>`. The caller carries the objective-seen flag because rescanning parsed rows per free row
    // is quadratic on a free-row-heavy file.
    private fun readRow(
        fields: List<String>,
        rows: MutableList<Row>,
        rowByName: MutableMap<String, Row>,
        hasObjective: Boolean,
    ): Boolean {
        if (fields.size < 2) {
            throw MpsFormatException(
                "ROWS line needs a type and a name: '${fields.joinToString(" ")}'",
            )
        }
        // Extra fields on an `N` row give the priority, weight and tolerances of a multi-objective model.
        if (fields[0].equals("N", true) && fields.size > 2) {
            mpsError("multi-objective fields on row '${fields[1]}' are not supported")
        }
        // The first free (`N`) row is the objective; any further `N` rows are ignored non-constraint rows.
        val type = when (fields[0].uppercase()) {
            "N" -> if (!hasObjective) RowType.OBJECTIVE else RowType.FREE
            "L" -> RowType.LE
            "G" -> RowType.GE
            "E" -> RowType.EQ
            else -> throw MpsFormatException("unknown ROWS type '${fields[0]}'")
        }
        val row = Row(fields[1], type)
        if (rowByName.put(fields[1], row) != null) {
            mpsError("duplicate ROWS name '${fields[1]}'")
        }
        rows.add(row)
        return hasObjective || type == RowType.OBJECTIVE
    }

    // A `MARKER` integer-section toggle, returning the new flag, or `<col> <row> <val> [<row> <val>]`.
    private fun readColumn(
        fields: List<String>,
        rowByName: Map<String, Row>,
        vars: MutableList<Var>,
        varByName: MutableMap<String, Var>,
        inMarker: Boolean,
        keepDecimals: Boolean,
    ): Boolean {
        // A numeric entry for a row named MARKER is an ordinary coefficient.
        if (fields.size in 2..3 && fields[fields.size - 2].removeSurrounding("'").equals("MARKER", true)) {
            when (fields.last().removeSurrounding("'").uppercase()) {
                "INTORG" -> return true
                "INTEND" -> return false
            }
        }
        val colName = fields[0]
        val v = varByName.getOrPut(colName) { Var(colName, vars.size).also { vars.add(it) } }
        if (inMarker) v.integer = true
        var i = 1
        while (i < fields.size) {
            val rowName = fields[i]
            val value = fields.getOrNull(i + 1)
                ?: throw MpsFormatException("COLUMNS entry '$colName' missing value for row '$rowName'")
            val row = rowByName[rowName] ?: throw MpsFormatException("COLUMNS entry references unknown row '$rowName'")
            val number = parseNum(value, "coefficient", keepDecimals)
            val previous = row.coeffs[v.index]
            row.coeffs[v.index] = when {
                previous == null -> number
                keepDecimals -> previous.plus(number)
                else -> previous.addBinaryCoefficient(number)
            }
            i += 2
        }
        return inMarker
    }

    // A value against the objective row becomes the negated objective constant in build.
    private fun readRhs(
        fields: List<String>,
        rowByName: Map<String, Row>,
        vector: VectorSelection,
        keepDecimals: Boolean,
    ) = forEachRowValue(fields, rowByName, "RHS", vector, keepDecimals) { row, value -> row.rhs = value }

    private fun readRanges(
        fields: List<String>,
        rowByName: Map<String, Row>,
        vector: VectorSelection,
        keepDecimals: Boolean,
    ) = forEachRowValue(fields, rowByName, "RANGES", vector, keepDecimals) { row, value -> row.range = value }

    private inline fun forEachRowValue(
        fields: List<String>,
        rowByName: Map<String, Row>,
        section: String,
        vector: VectorSelection,
        keepDecimals: Boolean,
        apply: (Row, MpsSourceNumber) -> Unit,
    ) {
        if (fields.size < 2) mpsError("$section line needs a row and a value: '${fields.joinToString(" ")}'")
        // Set names are optional, and may coincide with row names. Field parity is unambiguous: an
        // optional name followed by row/value pairs has an odd field count.
        val start = if (fields.size % 2 == 0) 0 else 1
        val admitted = vector.admits(if (start == 1) fields[0] else null)
        var i = start
        while (i < fields.size) {
            val rowName = fields[i]
            val value = fields.getOrNull(i + 1)
                ?: throw MpsFormatException("$section entry missing value for row '$rowName'")
            val row = rowByName[rowName] ?: throw MpsFormatException("$section references unknown row '$rowName'")
            val number = parseNum(value, "$section value", keepDecimals, marker = row.type != RowType.OBJECTIVE)
            if (admitted) apply(row, number)
            i += 2
        }
    }

    // `IF <row> <col> <0|1>`: `col == value ⇒ row holds`. Some writers omit the `IF`.
    private fun readIndicators(fields: List<String>, rowByName: Map<String, Row>, varByName: Map<String, Var>) {
        val rest = if (fields.isNotEmpty() && fields[0].equals("IF", true)) fields.drop(1) else fields
        if (rest.size < 3) {
            mpsError("INDICATORS line needs a row, a column and a value: '${fields.joinToString(" ")}'")
        }
        val row = rowByName[rest[0]] ?: mpsError("INDICATORS references unknown row '${rest[0]}'")
        val v = varByName[rest[1]] ?: mpsError("INDICATORS references unknown column '${rest[1]}'")
        val whenOne = when (parseNum(rest[2], "INDICATORS value", keepDecimals = true).fraction) {
            BigFraction.ONE -> true
            BigFraction.ZERO -> false
            else -> mpsError("INDICATORS value must be 0 or 1, got '${rest[2]}'")
        }
        mpsErrorIf(row.indicator != null) { "INDICATORS has more than one entry for row '${row.name}'" }
        row.indicator = MpsIndicator(v.index, whenOne)
    }

    private fun readBounds(
        fields: List<String>,
        varByName: Map<String, Var>,
        vector: VectorSelection,
        keepDecimals: Boolean,
    ) {
        if (fields.size < 2) throw MpsFormatException("BOUNDS line too short: '${fields.joinToString(" ")}'")
        val type = fields[0].uppercase()
        val valueless = type == "FR" || type == "MI" || type == "PL" || type == "BV"
        if (!valueless && fields.size < 3) {
            mpsError("BOUNDS $type entry needs a column and a value: '${fields.joinToString(" ")}'")
        }
        // Fields are positional: `<type> [bound-set] <column> [value]`. A value-less entry may carry a
        // redundant trailing value (`BV B x 1`) only when the bound-set field is present.
        val columnAt = when {
            !valueless -> when (fields.size) {
                3 -> 1
                4 -> 2
                else -> mpsError("BOUNDS $type entry has unexpected fields: '${fields.joinToString(" ")}'")
            }

            fields.size == 2 -> 1
            fields.size == 3 || fields.size == 4 -> 2
            else -> mpsError("BOUNDS $type entry has unexpected fields: '${fields.joinToString(" ")}'")
        }
        val col = fields[columnAt]
        val v = varByName[col] ?: throw MpsFormatException("BOUNDS references unknown column '$col'")
        val value = if (valueless) {
            if (fields.size == 4) parseNum(fields[3], "bound value", keepDecimals = false, marker = true)
            MpsSourceNumber.ZERO
        } else {
            parseNum(fields.last(), "bound value", keepDecimals, marker = true)
        }
        if (vector.admits(if (columnAt == 2) fields[1] else null)) applyBound(v, type, value)
    }

    private fun applyBound(v: Var, type: String, value: MpsSourceNumber) {
        when (type) {
            "UP" -> {
                v.upper = value
                v.explicitUpper = true
                if (value.sign < 0 && !v.explicitLower) v.lower = null
            }

            "LO" -> {
                v.lower = value
                v.explicitLower = true
            }

            "FX" -> {
                v.lower = value
                v.upper = value
                v.explicitLower = true
                v.explicitUpper = true
            }

            "FR" -> {
                v.lower = null
                v.upper = null
                v.explicitLower = true
                v.explicitUpper = true
            }

            "MI" -> {
                v.lower = null
                v.explicitLower = true
            }

            "PL" -> {
                v.upper = null
                v.explicitUpper = true
            }

            "BV" -> {
                v.integer = true
                v.binary = true
                v.lower = MpsSourceNumber.ZERO
                v.upper = MpsSourceNumber.ONE
                v.explicitLower = true
                v.explicitUpper = true
            }

            "UI" -> {
                v.integer = true
                v.upper = value
                v.explicitUpper = true
            }

            "SC", "SI" -> {
                v.semiRange = true
                v.integer = v.integer || type == "SI"
                v.upper = value
                v.explicitUpper = true
            }

            "LI" -> {
                v.integer = true
                v.lower = value
                v.explicitLower = true
            }

            else -> throw MpsFormatException("unknown BOUNDS type '$type'")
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
        vars.forEach { v ->
            if (v.semiRange && !v.explicitLower) v.lower = MpsSourceNumber.ONE
            if (v.integer && !v.explicitLower && !v.explicitUpper) {
                v.upper = MpsSourceNumber.ONE
            }
        }
        // The retained linear source admits integer triggers only, so a continuous one is malformed input.
        rows.forEach { row ->
            row.indicator?.let { indicator ->
                val trigger = vars[indicator.column]
                mpsErrorIf(!trigger.integer) {
                    "INDICATORS column '${trigger.name}' of row '${row.name}' must be an integer column"
                }
            }
        }
        val variables = vars.map { MpsVar(it.name, it.integer, it.lower?.double, it.upper?.double) }
        val constraints = ArrayList<MpsConstraint>()
        val constraintCoefficients = if (keepDecimals) ArrayList<List<MpsSourceNumber>>() else null
        val constraintBounds = if (keepDecimals) ArrayList<Pair<MpsSourceNumber?, MpsSourceNumber?>>() else null
        for (row in rows) {
            if (row.type == RowType.OBJECTIVE || row.type == RowType.FREE) continue
            val indices = row.coeffs.keys.toIntArray()
            val decimals = if (keepDecimals) row.coeffs.values.toList() else null
            val coeffs = if (decimals == null) binaryCoefficientProjections(row)
            else DoubleArray(indices.size) { decimals[it].double }
            val sides = bounds(row, keepDecimals)
            constraints += MpsConstraint(row.name, indices, coeffs, sides.first?.double, sides.second?.double,
                row.indicator)
            constraintCoefficients?.add(checkNotNull(decimals))
            constraintBounds?.add(sides)
        }
        // An objective RHS `b` names a constant `-b` on the objective's value (it sits on the rhs side).
        val objectiveConstant = objectiveRow?.rhs?.let { negate(it, keepDecimals) } ?: MpsSourceNumber.ZERO
        val objectiveDecimals = if (keepDecimals) objectiveRow?.coeffs?.values?.toList().orEmpty() else null
        val objective = if (objectiveRow == null) {
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0)
        } else {
            val indices = objectiveRow.coeffs.keys.toIntArray()
            val coeffs = if (objectiveDecimals == null) binaryCoefficientProjections(objectiveRow)
            else DoubleArray(indices.size) { objectiveDecimals[it].double }
            MpsObjective(objectiveRow.name, indices, coeffs, objectiveConstant.double)
        }
        if (!keepDecimals) {
            val origins = vars.map {
                if (it.explicitLower || it.explicitUpper) MpsRangeOrigin.PARSED else MpsRangeOrigin.IMPLICIT
            }
            return MpsModel(name, sense, objective, variables, constraints, mpsSemantics, semanticOverrides)
                .withBinaryRanges(MpsBinaryRanges(variables, origins))
        }
        val source = MpsSourceNumbers(
            vars.map { it.lower to it.upper },
            checkNotNull(constraintCoefficients),
            checkNotNull(constraintBounds),
            checkNotNull(objectiveDecimals),
            objectiveConstant,
            explicitVariableRanges = vars.map { it.explicitLower || it.explicitUpper },
        )
        val declared = mpsSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return MpsModel(name, sense, objective, variables, constraints, declared, semanticOverrides)
            .withSourceNumbers(source)
    }

    private fun binaryCoefficientProjections(row: Row): DoubleArray {
        val values = row.coeffs.values.iterator()
        return DoubleArray(row.coeffs.size) {
            val value = values.next().double
            mpsErrorIf(!value.isFinite()) {
                "summed coefficient in row '${row.name}' exceeds binary64; use zero feasibility tolerance"
            }
            value
        }
    }

    private fun bounds(row: Row, keepDecimals: Boolean): Pair<MpsSourceNumber?, MpsSourceNumber?> {
        val r = row.range
        if (r == null) {
            return when (row.type) {
                RowType.LE -> null to row.rhs
                RowType.GE -> row.rhs to null
                RowType.EQ -> row.rhs to row.rhs
                else -> null to null
            }
        }
        if (keepDecimals) return applyRange(row.type, row.rhs, r)
        val rhs = row.rhs.double
        val range = r.double
        val side = when (row.type) {
            RowType.LE -> rhs - kotlin.math.abs(range)
            RowType.GE -> rhs + kotlin.math.abs(range)
            RowType.EQ -> rhs + range
            else -> return null to null
        }
        mpsErrorIf(side.isNaN()) { "indeterminate binary64 range in row '${row.name}'; use zero feasibility tolerance" }
        val ranged = MpsSourceNumber.binaryProjection(side)
        return when (row.type) {
            RowType.LE -> ranged to row.rhs
            RowType.GE -> row.rhs to ranged
            else -> if (range < 0.0) ranged to row.rhs else row.rhs to ranged
        }
    }

    private fun negate(number: MpsSourceNumber, keepDecimals: Boolean): MpsSourceNumber =
        if (keepDecimals) number.negated() else MpsSourceNumber.binaryProjection(-number.double)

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
    private fun parseNum(token: String, role: String, keepDecimals: Boolean, marker: Boolean = false): MpsSourceNumber {
        val normalized = token.replace('D', 'E').replace('d', 'E')
        val projection = normalized.toDoubleOrNull()?.takeIf { it.isFinite() || (marker && !it.isNaN()) }
            ?: invalidNumber(role, token)
        val exponentAt = normalized.indexOfFirst { it == 'e' || it == 'E' }
        val mantissa = if (exponentAt < 0) normalized else normalized.substring(0, exponentAt)
        val exponent = if (exponentAt < 0) {
            0L
        } else {
            normalized.substring(exponentAt + 1).toLongOrNull()
                ?: invalidNumber(role, token)
        }
        val negative = mantissa.startsWith('-')
        val unsigned = mantissa.removePrefix("-").removePrefix("+")
        val dot = unsigned.indexOf('.')
        val digits = if (dot < 0) unsigned else unsigned.removeRange(dot, dot + 1)
        if (digits.isEmpty() || digits.any { it !in '0'..'9' }) {
            invalidNumber(role, token)
        }
        if (!keepDecimals) return MpsSourceNumber.binaryProjection(projection)
        val significand = if (dot < 0) mantissa.toLongOrNull() else digits.toLongOrNull()?.let {
            if (negative) -it else it
        }
        if (significand == 0L) return MpsSourceNumber.decimal(0L, 0, projection)
        val decimalPlaces = if (dot < 0) 0L else (unsigned.length - dot - 1).toLong()
        if (exponent < Long.MIN_VALUE + decimalPlaces) invalidNumber(role, token)
        val scale = exponent - decimalPlaces
        if (scale !in -MAX_EXACT_DECIMAL_SCALE.toLong()..MAX_EXACT_DECIMAL_SCALE.toLong()) {
            invalidNumber(role, token)
        }
        if (significand != null) return MpsSourceNumber.decimal(significand, scale.toInt(), projection)
        val wide = parseBigInt(digits)
        return MpsSourceNumber.decimal(if (negative) -wide else wide, scale.toInt(), projection)
    }

    private fun invalidNumber(role: String, token: String): Nothing =
        throw MpsFormatException("$role must be a finite number: '$token'")
}

private inline fun mpsErrorIf(condition: Boolean, message: () -> String) {
    if (condition) mpsError(message())
}
