package com.eignex.klause.formats.xcsp3

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.intdomain.intDomainFromRuns
import com.eignex.klause.lowering.Automaton
import com.eignex.klause.lowering.CnfLowering
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.LinRelation
import com.eignex.klause.lowering.ProblemBuilder
import com.eignex.klause.lowering.absBounds
import com.eignex.klause.lowering.exactLinearBounds
import com.eignex.klause.lowering.intAbs
import com.eignex.klause.lowering.intVariableTerm
import com.eignex.klause.lowering.isConstant
import com.eignex.klause.lowering.linearDomain
import com.eignex.klause.lowering.namedComparison
import com.eignex.klause.lowering.newBooleanInt
import com.eignex.klause.lowering.newIntExpression
import com.eignex.klause.lowering.newIntExtreme
import com.eignex.klause.lowering.newIntProductTerm
import com.eignex.klause.lowering.newWideIntAbs
import com.eignex.klause.lowering.scaleIntComb
import com.eignex.klause.lowering.selectionBounds
import com.eignex.klause.lowering.sumIntCombs
import com.eignex.klause.lowering.toWide
import com.eignex.klause.lowering.trueLit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.collections.mergeIntervals
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.unaryMinus

internal fun bracketInts(s: String): IntArray {
    val out = IntArrayList()
    var i = 0
    val n = s.length
    while (i < n) {
        if (s[i] != '[') {
            i++
            continue
        }
        val start = i + 1
        var j = start
        while (j < n && s[j] != ']') j++
        require(j < n) { "unterminated bracket index in '$s'" }
        require(j > start) { "empty bracket index in '$s'" }
        out.add(s.substring(start, j).toInt())
        i = j + 1
    }
    return out.toIntArray()
}

// XCSP3 run-length shorthand `vxn` as `(v, n)`.
internal fun parseRle(tok: String): Pair<Int, Int>? {
    val xi = tok.indexOf('x')
    if (xi <= 0 || xi == tok.length - 1) return null
    val v = tok.substring(0, xi).toIntOrNull() ?: return null
    val n = tok.substring(xi + 1).toIntOrNull() ?: return null
    return if (n < 0) null else v to n
}

// The operand may itself hold commas, as in `(in, {set})`.
internal fun splitCondition(text: String): Pair<String, String> {
    val t = text.trim()
    require(t.length >= 2 && t.first() == '(' && t.last() == ')') { "condition '$text'" }
    val inner = t.substring(1, t.length - 1)
    val comma = inner.indexOf(',')
    require(comma >= 0) { "condition '$text'" }
    return inner.substring(0, comma).trim() to inner.substring(comma + 1).trim()
}

internal data class ElementSelectionKey(
    val idx: Int,
    val arrIsVars: Boolean,
    val indexOffset: Int,
    val arr: List<Long>,
)

internal class ArrayShape(val dims: IntArray, val startIndex: Int)

private class BracketSpec(val lo: Int, val hi: Int, val wildcard: Boolean)

internal object Compiler {
    internal class Builder(
        private val settings: ProblemSettings = KlauseConfig.current.problemSettings(),
        private val semantics: EffectiveSourceSemantics = xcsp3Semantics.resolve(),
    ) : CnfLowering {
        internal val varIds = LinkedHashMap<String, Int>() // resolved name (incl. array cells) -> int var id
        internal val arrayShapes = HashMap<String, ArrayShape>() // array id -> declared dimension sizes and start index
        internal val problemBuilder = ProblemBuilder(settings, semantics)
        internal val domains get() = problemBuilder.intDomains
        private val divModOperands = HashMap<FExpr, Int>()
        private val divModRelations = com.eignex.klause.lowering.DivModRelationIndex()
        internal val elementSelections = HashMap<ElementSelectionKey, ElementSelection>()
        override val factors get() = problemBuilder.factors
        internal val classes = Xcsp3ConstraintClasses(factors)
        internal var objective: LinearObjectiveSpec? = null
        internal var objectiveMaximize = false

        // Sound `defines_var` hints for local search: the factor IR alone cannot tell an equality's output apart.
        internal val definedVars = IntArrayList()

        // Typed orientations carry the defining relation itself, so local search maintains outputs such as
        // binPacking loads and extremum results whose rows the bare-reference guards decline to orient.
        internal val definitionHints = ArrayList<DefinitionHint>()

        // One 0/1 indicator per `(variable, value)`: binPacking rows and `eq` terms over the same pair read
        // one channel, so a value change moves one literal instead of one per occurrence.
        internal val valueIndicators = HashMap<Int, MutableLongIntMap>()

        internal fun defineLinear(output: Int, coefficients: LongArray, vars: IntArray, bound: Long) {
            definitionHints.add(DefinitionHint.Linear(output, coefficients.copyOf(), operands(vars), bound))
        }

        internal fun defineExtreme(output: Int, vars: IntArray, max: Boolean) {
            definitionHints.add(DefinitionHint.Extreme(output, operands(vars), max))
        }

        private fun operands(vars: IntArray): Array<DefinitionHint.Operand> =
            Array(vars.size) { DefinitionHint.Operand.Variable(vars[it]) }

        // A `<list>` can repeat a constant many times, and a fixed var is never branched, so sharing it is
        // solve-neutral.
        private val constVars = MutableLongIntMap()
        internal fun constVar(value: Long): Int {
            val existing = constVars.getOrDefault(value, -1)
            if (existing != -1) return existing
            return newAuxVar(value, value).also { constVars.put(value, it) }
        }

        internal val automata = GroupCache<Automaton>()
        internal val mddResults = GroupCache<MddResult>()

        // Rows share the parsed tuple arrays read-only; an identical high-arity table per row can exhaust the heap.
        internal val rowTemplates = GroupCache<RowTemplate>()

        fun declareVar(e: XmlElement) {
            when (e.tag) {
                "var" -> addVar(e.attr("id"), domainFor(e))
                "array" -> declareArray(e)
                else -> throw UnsupportedXcsp3Exception("variable kind '${e.tag}'")
            }
        }

        private val arrayUniformDomains = HashMap<String, IntDomain>()

        private fun declareArray(e: XmlElement) {
            val id = e.attr("id")
            val dims = bracketInts(e.attr("size"))
            if (dims.isEmpty()) throw UnsupportedXcsp3Exception("array size '${e.attr("size")}'")
            val startIndex = arrayStartIndex(e, id)
            validateArrayShape(id, dims, startIndex)
            val shape = ArrayShape(dims, startIndex)
            if (e.children.isNotEmpty()) {
                declareDomainChildren(e, id, shape)
                return
            }
            val text = e.textContent.trim()
            if (text.isNotEmpty()) {
                val uniform = parseDomain(text)
                arrayShapes[id] = shape
                arrayUniformDomains[id] = uniform
                declareDenseCells(id, shape) { _, _ -> uniform }
                return
            }
            val alias = e.attr("as")
            if (alias.isBlank()) throw UnsupportedXcsp3Exception("empty domain")
            declareAliasedArray(id, shape, alias)
        }

        private fun declareDomainChildren(e: XmlElement, id: String, shape: ArrayShape) {
            e.children.firstOrNull { it.tag != "domain" }?.let {
                throw UnsupportedXcsp3Exception("array child '${it.tag}'")
            }
            if (e.attr("as").isNotBlank()) {
                throw UnsupportedXcsp3Exception("array '$id' combines 'as' with <domain> children")
            }
            arrayShapes[id] = shape // retained so `<matrix>` refs and slices reshape from the shape
            if (e.children.none { "others" in it.attr("for").splitWhitespace() }) {
                declareSparseCells(e, id, shape)
            } else {
                val mixed = checkNotNull(mixedCellDomains(e, id, shape))
                mixed.firstOrNull()?.let { first -> if (mixed.all { it == first }) arrayUniformDomains[id] = first }
                declareDenseCells(id, shape) { flat, _ -> checkNotNull(mixed[flat]) }
            }
        }

        private fun declareAliasedArray(id: String, shape: ArrayShape, alias: String) {
            val uniform = varIds[alias]?.let { domains[it] } ?: arrayUniformDomains[alias]
            if (uniform != null) {
                arrayShapes[id] = shape
                arrayUniformDomains[id] = uniform
                declareDenseCells(id, shape) { _, _ -> uniform }
                return
            }
            val sourceShape = arrayShapes[alias]
                ?: throw UnsupportedXcsp3Exception("unknown domain alias '$alias'")
            if (!sourceShape.dims.contentEquals(shape.dims) || sourceShape.startIndex != shape.startIndex) {
                throw UnsupportedXcsp3Exception("array '$id' shape does not match aliased array '$alias'")
            }
            arrayShapes[id] = shape
            val sourceSparse = sparseArrays[alias]
            if (sourceSparse != null) {
                val cells = BaseCells()
                sparseArrays[id] = cells
                for (i in sourceSparse.names.indices) {
                    val sourceName = sourceSparse.names[i]
                    val targetName = id + sourceName.substring(alias.length)
                    cells.names.add(targetName)
                    cells.indices.add(sourceSparse.indices[i])
                    addVar(targetName, domains[varIds.getValue(sourceName)])
                }
                return
            }
            declareDenseCells(id, shape) { _, suffix -> domains[varIds.getValue(alias + suffix)] }
        }

        // Cells are named x[i], x[i][j], … so index refs and `x[…][]` wildcards resolve.
        private fun declareDenseCells(
            id: String,
            shape: ArrayShape,
            domainAt: (flat: Int, suffix: String) -> IntDomain,
        ) {
            var flat = 0
            val suffix = StringBuilder()
            fun declareCells(d: Int) {
                if (d == shape.dims.size) {
                    val tail = suffix.toString()
                    addVar(id + tail, domainAt(flat, tail))
                    flat++
                    return
                }
                val mark = suffix.length
                for (i in 0 until shape.dims[d]) {
                    suffix.append('[').append(shape.startIndex + i).append(']')
                    declareCells(d + 1)
                    suffix.setLength(mark)
                }
            }
            declareCells(0)
        }

        private fun arrayStartIndex(e: XmlElement, id: String): Int {
            val raw = e.attr("startIndex").trim()
            if (raw.isEmpty()) return 0
            return raw.toIntOrNull() ?: throw UnsupportedXcsp3Exception("array '$id': invalid startIndex '$raw'")
        }

        private fun validateArrayShape(id: String, dims: IntArray, startIndex: Int) {
            for (d in dims) {
                if (d < 0) throw UnsupportedXcsp3Exception("array '$id': negative dimension $d")
                if (d > 0 && startIndex.toLong() + d - 1L > Int.MAX_VALUE) {
                    throw UnsupportedXcsp3Exception("array '$id': index exceeds 32-bit range")
                }
            }
        }

        private val sparseArrays = HashMap<String, BaseCells>()

        // A partial array can have more possible positions than fit in a flat index. Only the named cells exist.
        private fun declareSparseCells(e: XmlElement, id: String, shape: ArrayShape) {
            val selected = HashMap<String, IntDomain>()
            for (part in e.children) {
                if (part.tag != "domain") throw UnsupportedXcsp3Exception("array child '${part.tag}'")
                val domain = domainFor(part)
                for (token in part.attr("for").splitWhitespace()) {
                    val specs = domainTargetSpecs(token, id, shape.dims)
                    val axes = specs.mapIndexed { dim, spec -> axisRange(spec, shape, dim, "domain target") }
                    if (!fitsCellCount(axes, Int.MAX_VALUE)) {
                        throw UnsupportedXcsp3Exception("array '$id' selection exceeds variable id range")
                    }
                    generateCells(id, axes) { selected[it] = domain }
                }
            }
            val cells = BaseCells()
            sparseArrays[id] = cells
            val indexed = selected.keys.map { it to bracketInts(it) }
            for ((name, indices) in indexed.sortedWith { a, b -> compareCoordinates(a.second, b.second) }) {
                cells.names.add(name)
                cells.indices.add(indices)
                addVar(name, selected.getValue(name))
            }
            val first = selected.values.firstOrNull()
            if (first != null && selected.size.toLong() == exactCellCountOrNull(shape.dims) &&
                selected.values.all { it == first }
            ) {
                arrayUniformDomains[id] = first
            }
        }

        private fun exactCellCountOrNull(dims: IntArray): Long? {
            var total = 1L
            for (d in dims) {
                if (d == 0) return 0L
                if (total > Long.MAX_VALUE / d) return null
                total *= d
            }
            return total
        }

        private fun compareCoordinates(a: IntArray, b: IntArray): Int {
            for (i in a.indices) if (a[i] != b[i]) return a[i].compareTo(b[i])
            return 0
        }

        // Null for a uniform array. `others` covers every cell no other child lists.
        // The children are never read through the array's textContent, which would concatenate them into one union.
        private fun mixedCellDomains(e: XmlElement, id: String, shape: ArrayShape): Array<IntDomain?>? {
            if (e.children.none { it.tag == "domain" }) return null
            val size = shape.dims.fold(1L) { acc, d -> acc * d }
            if (size > Int.MAX_VALUE) throw UnsupportedXcsp3Exception("array '$id' of $size cells")
            val cells = arrayOfNulls<IntDomain>(size.toInt())
            var others: IntDomain? = null
            for (part in e.children) {
                if (part.tag != "domain") throw UnsupportedXcsp3Exception("array child '${part.tag}'")
                val dom = domainFor(part)
                for (tok in part.attr("for").splitWhitespace()) {
                    if (tok == "others") {
                        others = dom
                        continue
                    }
                    forEachCell(domainTargetSpecs(tok, id, shape.dims), shape, 0, 0) { cells[it] = dom }
                }
            }
            others?.let { dom -> for (i in cells.indices) if (cells[i] == null) cells[i] = dom }
            return cells
        }

        private fun domainTargetSpecs(tok: String, id: String, dims: IntArray): List<BracketSpec> {
            val specs = if (tok.startsWith("$id[")) parseBracketSpecs(tok, id.length) else null
            if (specs == null || specs.size != dims.size) {
                throw UnsupportedXcsp3Exception("domain target '$tok' of array '$id'")
            }
            return specs
        }

        private fun forEachCell(
            specs: List<BracketSpec>,
            shape: ArrayShape,
            dim: Int,
            flat: Int,
            action: (Int) -> Unit,
        ) {
            if (dim == shape.dims.size) return action(flat)
            for (i in axisRange(specs[dim], shape, dim, "domain target")) {
                forEachCell(specs, shape, dim + 1, flat * shape.dims[dim] + (i - shape.startIndex), action)
            }
        }

        private fun axisRange(spec: BracketSpec, shape: ArrayShape, dim: Int, what: String): IntRange {
            val size = shape.dims[dim]
            val axis = if (size == 0) IntRange.EMPTY else shape.startIndex..shape.startIndex + size - 1
            if (spec.wildcard) return axis
            if (spec.lo < axis.first || spec.hi > axis.last || spec.lo > spec.hi) {
                throw UnsupportedXcsp3Exception("$what index out of range")
            }
            return spec.lo..spec.hi
        }

        internal fun addVar(name: String, dom: IntDomain) {
            varIds[name] = problemBuilder.newInt(dom)
        }
        internal fun newAuxVar(lo: Long, hi: Long): Int = problemBuilder.newInt(IntDomain(lo, hi, settings.storage))
        override fun newBool(): Int = problemBuilder.newBool()

        // An empty domain with `as="ref"` reuses a previously declared variable's or uniform array's domain.
        internal fun domainFor(e: XmlElement): IntDomain {
            val text = e.textContent.trim()
            if (text.isNotEmpty()) return parseDomain(text)
            val alias = e.attr("as")
            if (alias.isBlank()) throw UnsupportedXcsp3Exception("empty domain")
            varIds[alias]?.let { return domains[it] }
            arrayUniformDomains[alias]?.let { return it }
            val reason = if (alias in arrayShapes) {
                "cannot alias mixed array '$alias' as a single domain"
            } else {
                "unknown domain alias '$alias'"
            }
            throw UnsupportedXcsp3Exception(reason)
        }

        internal fun parseDomain(text: String): IntDomain {
            val lo = LongArrayList()
            val hi = LongArrayList()
            for (tok in text.splitWhitespace()) {
                val separator = tok.indexOf("..")
                val a: Long
                val b: Long
                if (separator < 0) {
                    a = tok.toLong()
                    b = a
                } else {
                    require(tok.indexOf("..", separator + 2) < 0) { "invalid domain range '$tok'" }
                    a = tok.substring(0, separator).toLong()
                    b = tok.substring(separator + 2).toLong()
                }
                require(a <= b) { "invalid domain range '$tok'" }
                lo.add(a)
                hi.add(b)
            }
            if (lo.isEmpty()) throw UnsupportedXcsp3Exception("empty domain")
            val union = mergeIntervals(lo, hi)
            val runs = LongArrayList(union.lo.size * 2)
            for (i in 0 until union.lo.size) {
                runs.add(union.lo[i])
                runs.add(union.hi[i])
            }
            return intDomainFromRuns(runs, settings.storage)
        }

        fun constraint(e: XmlElement) {
            requireSupportedTree(e)
            classes.within(e.attr("class")) { dispatch(e) }
        }

        private fun dispatch(e: XmlElement) {
            when (e.tag) {
                "allDifferent" -> allDifferent(e)
                "sum" -> sum(e)
                "extension" -> extension(e)
                "intension" -> intension(e.textContent.trim())
                "count" -> count(e)
                "element" -> element(e)
                "channel" -> channel(e)
                "regular" -> regular(e)
                "mdd" -> mdd(e)
                "cumulative" -> cumulative(e)
                "circuit" -> circuit(e)
                "lex", "lexLess", "lexLesseq" -> lex(e)
                "instantiation" -> instantiation(e)
                "ordered" -> ordered(e)
                "allEqual" -> allEqual(e)
                "minimum" -> minMax(e, max = false)
                "maximum" -> minMax(e, max = true)
                "cardinality" -> cardinality(e)
                "noOverlap" -> noOverlap(e)
                "binPacking" -> binPacking(e)
                "nValues" -> nValues(e)
                "precedence" -> precedence(e)
                "knapsack" -> knapsack(e)
                "slide" -> slide(e)
                "group" -> group(e)
                "block" -> e.children.forEach { constraint(it) }
                else -> throw UnsupportedXcsp3Exception("constraint '${e.tag}'")
            }
        }

        internal fun postFalse() {
            factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
        }

        // Posts a row only for a side the domain of [v] does not already imply.
        internal fun restrict(v: Int, lo: Long, hi: Long) {
            if (domains[v].min < lo) factors.add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.GE, lo))
            if (domains[v].max > hi) factors.add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.LE, hi))
        }

        // A constant relation posts a contradiction clause when false and nothing when true.
        internal fun postRel(r: RelParts) {
            val constant = r.constantOutcome()
            if (constant == false) postFalse()
            if (constant != null) return
            when (val rel = r.rel) {
                is LinRelation.LongRel -> factors.add(Linear(rel.coeffs, rel.vars, r.op, rel.bound))
                is LinRelation.WideRel -> factors.add(Linear(rel.vars, rel.coeffs, r.op, rel.bound))
            }
        }

        override var trueLitCache: Int
            get() = problemBuilder.trueLitCache
            set(value) {
                problemBuilder.trueLitCache = value
            }

        internal class RelParts(val rel: LinRelation, val op: LinearOp)

        fun objective(e: XmlElement) {
            require(e.tag == "minimize" || e.tag == "maximize") { "objective kind '${e.tag}'" }
            requireSupportedTree(e)
            val maximize = e.tag == "maximize"
            objectiveMaximize = maximize
            val rawType = e.attr("type").trim()
            val hasListOrCoeffs = e.child("list") != null || e.child("coeffs") != null
            if (rawType == "expression" || (rawType.isEmpty() && !hasListOrCoeffs)) {
                objective = expressionObjective(e, maximize)
                return
            }
            val type = rawType.ifEmpty { "sum" }
            val listText = e.child("list")?.textContent ?: e.textContent
            val termVars = listText.splitWhitespace()
                .flatMap { tok -> expandNames(tok).map { termVar(it, shareIndicators = type == "sum") } }.toIntArray()
            if (termVars.isEmpty()) throw UnsupportedXcsp3Exception("objective: empty <list>")
            val coeffs = coeffsOrUnit(e.child("coeffs")?.textContent, termVars.size)
            require(coeffs.size == termVars.size) { "objective: <coeffs> length != term count" }
            if (type == "sum") {
                val arr = LongArray(domains.size)
                termVars.forEachIndexed { i, v ->
                    val coefficient = coeffs[i].toLong()
                    arr[v] += if (maximize) -coefficient else coefficient
                }
                objective = LinearObjectiveSpec(intCoefficients = arr)
                return
            }

            for (i in termVars.indices) {
                termVars[i] = when (val coefficient = coeffs[i]) {
                    0 -> constVar(0L)
                    1 -> termVars[i]
                    else -> materializeVar(scaleIntComb(intVariableTerm(termVars[i]), coefficient.toLong()))
                }
            }
            val result = when (type) {
                "maximum", "minimum" -> {
                    val m = problemBuilder.newIntExtreme(termVars, max = type == "maximum",
                        domain = selectionBounds(termVars, domains))
                    definedVars.add(m)
                    defineExtreme(m, termVars, type == "maximum")
                    m
                }

                "nValues" -> distinctCountVar(termVars)

                else -> throw UnsupportedXcsp3Exception("objective type '$type'")
            }
            objective = singleVarObjective(result, maximize)
        }

        private fun expressionObjective(e: XmlElement, maximize: Boolean): LinearObjectiveSpec {
            if (e.children.isNotEmpty()) {
                throw UnsupportedXcsp3Exception("objective: type='expression' does not accept child elements")
            }
            val expr = e.textContent.trim()
            if (expr.isEmpty()) throw UnsupportedXcsp3Exception("objective: empty expression")
            varIds[expr]?.let { return singleVarObjective(it, maximize) }
            return when (val node = FExpr.parse(expr)) {
                is FExpr.Ref -> singleVarObjective(ref(node.name), maximize)

                is FExpr.Num -> {
                    val constant = node.value.toLong()
                    LinearObjectiveSpec(constant = if (maximize) -constant else constant)
                }

                else -> {
                    val lin = linear(node)
                    narrowObjectiveOrNull(lin, maximize) ?: singleVarObjective(materializeVar(lin), maximize)
                }
            }
        }

        // Direct linear coefficients avoid an auxiliary variable; returns null to materialize when wide or when
        // maximizing a Long.MIN_VALUE coefficient or constant would overflow signed negation.
        private fun narrowObjectiveOrNull(lin: IntComb, maximize: Boolean): LinearObjectiveSpec? {
            if (lin !is IntComb.Narrow) return null
            val overflowsNegation = maximize &&
                (lin.lin.constant == Long.MIN_VALUE || lin.lin.coeffs.values.any { it == Long.MIN_VALUE })
            if (overflowsNegation) return null
            val arr = LongArray(domains.size)
            for ((v, coeff) in lin.lin.coeffs) arr[v] = if (maximize) -coeff else coeff
            val constant = if (maximize) -lin.lin.constant else lin.lin.constant
            return LinearObjectiveSpec(intCoefficients = arr, constant = constant)
        }

        internal fun singleVarObjective(v: Int, maximize: Boolean): LinearObjectiveSpec {
            val arr = LongArray(domains.size)
            arr[v] = if (maximize) -1L else 1L
            return LinearObjectiveSpec(intCoefficients = arr)
        }

        // Exact affine forms carry wide arithmetic without allocating a column that stores a wide value.
        internal fun linear(e: FExpr): IntComb = when (e) {
            is FExpr.Num -> IntComb.Narrow(LinComb(emptyMap(), e.value.toLong()))

            is FExpr.Ref -> intVariableTerm(ref(e.name))

            is FExpr.SetLit -> throw UnsupportedXcsp3Exception("set literal used arithmetically")

            is FExpr.Call -> when (e.fn) {
                "add" -> sumIntCombs(e.args.map { linear(it) })

                "sub" -> sumIntCombs(e.args.map { linear(it) }, negateTail = true)

                "neg" -> scaleIntComb(linear(e.args[0]), -1L)

                "abs" -> absOf(linear(e.args[0]))

                "dist" -> absOf(sumIntCombs(listOf(linear(e.args[0]), linear(e.args[1])), negateTail = true))

                "min" -> minMaxTerm(e.args, max = false)

                "max" -> minMaxTerm(e.args, max = true)

                "if" -> ifTerm(e.args)

                "div" -> divModTerm(e.args, mod = false)

                "mod" -> divModTerm(e.args, mod = true)

                "pow" -> powerTerm(e.args)

                "mul" -> checkNotNull(foldProduct(e.args.map { linear(it) }) { it.reduce(::productTerm) })

                // A boolean-valued subexpression used arithmetically is its 0/1 truth value.
                "in", "notin", in REL, in BOOL_FNS ->
                    IntComb.Narrow(LinComb(mapOf(litTo01(compileBool(e)) to 1L), 0L))

                else -> throw UnsupportedXcsp3Exception("arithmetic fn '${e.fn}'")
            }
        }

        internal fun litTo01(lit: Int): Int {
            val ch = problemBuilder.newBooleanInt(lit)
            definedVars.add(ch)
            return ch
        }

        // `min`/`max` of expressions as a linear term, via `ArrayMinMax` over the materialised args.
        internal fun minMaxTerm(args: List<FExpr>, max: Boolean): IntComb {
            val vs = args.map { materializeVar(linear(it)) }.toIntArray()
            val m = problemBuilder.newIntExtreme(vs, max, selectionBounds(vs, domains))
            definedVars.add(m)
            return IntComb.Narrow(LinComb(mapOf(m to 1L), 0L))
        }

        internal fun ifTerm(args: List<FExpr>): IntComb = selectionTerm(compileBool(args[0]),
            materializeVar(linear(args[1])),
            materializeVar(linear(args[2])))

        internal fun divModTerm(args: List<FExpr>, mod: Boolean): IntComb {
            val a = divModOperand(args[0]) { linear(args[0]) }
            val bLin = linear(args[1])
            if (!bLin.isConstant()) return divModVar(a, divModOperand(args[1]) { bLin }, mod)
            val k = when (bLin) {
                is IntComb.Narrow -> bLin.lin.constant
                is IntComb.Wide -> throw UnsupportedXcsp3Exception("div/mod by an over-64-bit constant divisor")
            }
            if (k == 0L) throw UnsupportedXcsp3Exception("div/mod by zero divisor")
            return retainedDivMod(a, constVar(k), mod)
        }

        private fun divModOperand(operand: FExpr, lin: () -> IntComb): Int {
            val start = factors.size
            val v = divModOperands.getOrPut(operand) { materializeVar(lin()) }
            classes.define(v, start)
            return v
        }

        internal fun divModVar(a: Int, b: Int, mod: Boolean): IntComb {
            val da = domains[a]
            val db = domains[b]
            if (da.min < 0L || db.min < 1L) {
                throw UnsupportedXcsp3Exception("div/mod by variable divisor requires b >= 1 and a >= 0")
            }
            return retainedDivMod(a, b, mod)
        }

        private fun retainedDivMod(a: Int, b: Int, mod: Boolean): IntComb {
            val relation = divModRelations.retain(
                a,
                b,
                domains[a],
                domains[b],
                quotient = null,
                remainder = null,
                freshInt = { domain -> newAuxVar(domain.min, domain.max) },
                requireQuotient = !mod,
                freshBool = ::newBool,
            )
            val start = factors.size
            factors.addAll(relation.factors)
            if (relation.quotient >= 0) classes.define(relation.quotient, start)
            else classes.define(relation.remainder, start)
            return IntComb.Narrow(LinComb(mapOf((if (mod) relation.remainder else relation.quotient) to 1L), 0L))
        }

        internal fun absOf(lin: IntComb): IntComb {
            val domain = linearDomain(lin, domains)
            val absolute = domain?.let(::absBounds)
            if (absolute != null) {
                val operand = materializeVar(lin, domain)
                val result = problemBuilder.newInt(absolute)
                problemBuilder.intAbs(operand, result)
                return intVariableTerm(result)
            }
            val affine = lin.toWide()
            val (lower, upper) = exactLinearBounds(affine, domains)
            return when {
                lower.signum() >= 0 -> lin
                upper.signum() <= 0 -> scaleIntComb(lin, -1L)
                else -> problemBuilder.newWideIntAbs(affine, maxOf(-lower, upper))
            }
        }

        internal fun materializeVar(lin: IntComb, knownDomain: IntDomain? = null): Int {
            (lin as? IntComb.Narrow)?.lin?.asSimpleVar()?.let { return it }
            val domain = knownDomain ?: linearDomain(lin, domains)
                ?: throw UnsupportedXcsp3Exception(
                    "cannot materialise an integer expression outside the signed 64-bit range into one variable",
                )
            return problemBuilder.newIntExpression(lin, domain,
                define = { output, coefficients, variables, bound ->
                    definedVars.add(output)
                    defineLinear(output, coefficients, variables, bound)
                })
        }

        internal fun productTerm(left: IntComb, right: IntComb): IntComb =
            problemBuilder.newIntProductTerm(left, right, ::materializeVar)

        internal fun singleTermVar(text: String): Int {
            val t = text.trim()
            varIds[t]?.let { return it }
            return when (val node = FExpr.parse(t)) {
                is FExpr.Ref -> ref(node.name)
                is FExpr.Num -> constVar(node.value.toLong())
                else -> throw UnsupportedXcsp3Exception("expected a single variable/constant, got '$text'")
            }
        }

        internal fun listText(e: XmlElement): String = e.child("list")?.textContent ?: e.textContent

        internal fun listVars(e: XmlElement): IntArray = refList(requireNotNull(e.child("list")).textContent)

        internal fun IntArray.widenToLong(): LongArray = LongArray(size) { this[it].toLong() }

        // Null when any token is not an integer, which callers treat as "not constant".
        internal fun parseInts(text: String?): IntArray? {
            val toks = text?.splitWhitespace() ?: return null
            val out = ArrayList<Int>(toks.size)
            for (tok in toks) {
                val rle = parseRle(tok)
                if (rle != null) {
                    repeat(rle.second) { out.add(rle.first) }
                } else {
                    out.add(tok.toIntOrNull() ?: return null)
                }
            }
            return out.toIntArray()
        }

        // A present but non-constant `<coeffs>` must not default to unit weights.
        internal fun coeffsOrUnit(text: String?, n: Int): IntArray = when {
            text == null -> IntArray(n) { 1 }
            else -> parseInts(text) ?: throw UnsupportedXcsp3Exception("non-constant <coeffs>")
        }

        internal fun listNames(text: String): List<String> = text.splitWhitespace().flatMap { expandNames(it) }

        // Builds an IntArray directly: a large `<list>` would otherwise box every resolved id.
        internal fun refList(text: String): IntArray {
            val out = IntArrayList()
            for (tok in text.splitWhitespace()) for (name in expandNames(tok)) out.add(termVar(name))
            return out.toIntArray()
        }

        // Each cell name paired with its bracket indices, parsed once at index-build time so reference
        // expansion never re-parses a cell's `[i][j]` per token.
        private class BaseCells {
            val names = ArrayList<String>()
            val indices = ArrayList<IntArray>()
        }

        // Built on the first wildcard reference, when every variable is declared. A wildcard only matches cells of
        // its base, so expansion costs O(cells of the base) rather than O(references × variables).
        private val cellsByBase: HashMap<String, BaseCells> by lazy(LazyThreadSafetyMode.NONE) {
            val index = HashMap<String, BaseCells>()
            for (name in varIds.keys) {
                val br = name.indexOf('[')
                if (br <= 0) continue
                val base = name.substring(0, br)
                if (base in sparseArrays) continue
                val bucket = index.getOrPut(base) { BaseCells() }
                bucket.names.add(name)
                bucket.indices.add(bracketInts(name))
            }
            index
        }

        // Each `[...]` group is a fixed index, a `[lo..hi]` range or a `[]` wildcard, in any position, e.g.
        // `x[2][]`, `x[0..1][0]`. A plain reference is returned as-is.
        internal fun expandNames(tok: String): List<String> {
            if ("[]" !in tok && ".." !in tok) return listOf(tok)
            val br = tok.indexOf('[')
            if (br <= 0) return listOf(tok)
            val base = tok.substring(0, br)
            val specs = parseBracketSpecs(tok, br) ?: return listOf(tok)
            // Both walks preserve row-major order. Probe by name for narrow slices, scan declared cells for
            // selections spanning more positions than the array defines.
            val shape = arrayShapes[base]
            val sparse = sparseArrays[base]
            if (shape != null && shape.dims.size == specs.size) {
                val axes = specs.mapIndexed { dim, spec -> axisRange(spec, shape, dim, "array") }
                if (sparse == null || fitsCellCount(axes, sparse.names.size)) {
                    val out = ArrayList<String>()
                    generateCells(base, axes) { if (it in varIds) out.add(it) }
                    return out
                }
            }
            val cells = sparse ?: cellsByBase[base] ?: return emptyList()
            val out = ArrayList<String>()
            for (i in cells.names.indices) if (cellMatches(cells.indices[i], specs)) out.add(cells.names[i])
            return out
        }

        // Compare the Cartesian size without forming a product that may not even fit in Long.
        private fun fitsCellCount(axes: List<IntRange>, count: Int): Boolean {
            if (axes.any { it.isEmpty() }) return true
            var capacity = count
            for (axis in axes) capacity /= axis.last - axis.first + 1
            return capacity > 0
        }

        private fun generateCells(base: String, axes: List<IntRange>, visit: (String) -> Unit) {
            if (axes.any { it.isEmpty() }) return

            val name = StringBuilder(base)
            fun generate(dim: Int) {
                if (dim == axes.size) return visit(name.toString())
                val mark = name.length
                for (i in axes[dim]) {
                    name.append('[').append(i).append(']')
                    generate(dim + 1)
                    name.setLength(mark)
                }
            }
            generate(0)
        }

        // Null when the tail is not a clean run of `[...]` groups.
        private fun parseBracketSpecs(tok: String, from: Int): List<BracketSpec>? {
            val specs = ArrayList<BracketSpec>()
            var i = from
            val n = tok.length
            while (i < n) {
                if (tok[i] != '[') return null
                val close = tok.indexOf(']', i + 1)
                if (close < 0) return null
                val inner = tok.substring(i + 1, close)
                val dd = inner.indexOf("..")
                specs.add(
                    when {
                        inner.isEmpty() -> BracketSpec(0, 0, wildcard = true)

                        dd >= 0 -> BracketSpec(
                            inner.substring(0, dd).toIntOrNull() ?: return null,
                            inner.substring(dd + 2).toIntOrNull() ?: return null,
                            wildcard = false,
                        )

                        else -> (inner.toIntOrNull() ?: return null).let { BracketSpec(it, it, wildcard = false) }
                    },
                )
                i = close + 1
            }
            return specs.ifEmpty { null }
        }

        private fun cellMatches(idx: IntArray, specs: List<BracketSpec>): Boolean {
            if (idx.size != specs.size) return false
            for (k in specs.indices) {
                val spec = specs[k]
                if (!spec.wildcard && (idx[k] < spec.lo || idx[k] > spec.hi)) return false
            }
            return true
        }
        internal fun ref(name: String): Int = varIds[name] ?: throw UnsupportedXcsp3Exception(
            "unknown variable '$name'",
        )

        // `collect` (default: the template's parameter count) is the window size and the list's `offset` is its step.
        internal fun slide(e: XmlElement) {
            val lists = e.children.filter { it.tag == "list" }
            if (lists.size != 1) throw UnsupportedXcsp3Exception("slide: only the single-list form is supported")
            val listElem = lists[0]
            val template = e.children.firstOrNull { it.tag != "list" }
                ?: throw UnsupportedXcsp3Exception("slide: missing template constraint")
            val names = listNames(listElem.textContent)
            val used = template.explicitParamIndices()
            val collect = listElem.attr("collect").toIntOrNull() ?: ((used.maxOrNull() ?: 0) + 1)
            require(collect >= 1) { "slide: collect must be >= 1" }
            val offset = listElem.attr("offset").ifBlank { "1" }.trim().toIntOrNull()
            require(offset != null && offset >= 1) { "slide: offset must be an integer >= 1" }
            for (start in slideStarts(names.size, collect, offset, slidesCircularly(e))) {
                val window = List(collect) { names[(start + it) % names.size] }
                constraint(template.substituteParams(window, used))
            }
        }

        private fun slidesCircularly(e: XmlElement): Boolean = when (val circular = e.attr("circular").trim()) {
            "", "false" -> false
            "true" -> true
            else -> throw UnsupportedXcsp3Exception("slide: circular=\"$circular\" is not a boolean")
        }

        // The published circular semantics stop after the first window that wraps, while the format's generator and
        // reference checker start a window at every step of the list. A slide is accepted only where both agree,
        // which covers every template of one or two parameters.
        private fun slideStarts(size: Int, collect: Int, offset: Int, circular: Boolean): IntProgression {
            if (!circular) return 0..size - collect step offset
            val starts = 0 until size step offset
            if (collect > 2 && starts.last > size - collect + 1) {
                throw UnsupportedXcsp3Exception("slide: circular windows over $collect variables are ambiguous")
            }
            return starts
        }

        // For a `<group>` that arrives already materialized, e.g. one nested as a template.
        internal fun group(e: XmlElement) {
            val template = e.children.firstOrNull { it.tag != "args" }
                ?: throw UnsupportedXcsp3Exception("group without a template constraint")
            val used = template.explicitParamIndices()
            val intensionTemplate = intensionTemplateOf(template)
            for (args in e.children.filter { it.tag == "args" }) {
                applyGroupRow(template, used, intensionTemplate, listNames(args.textContent))
            }
        }

        // Neither the container nor a group's rows are ever all resident.
        internal fun streamConstraints(reader: XmlReader) {
            while (true) {
                val tag = reader.nextChildTag() ?: return
                when (tag) {
                    "group" -> {
                        val group = requireNotNull(enterStreamed(reader)) { "group without a template constraint" }
                        classes.within(group) { streamGroup(reader) }
                    }
                    "block" -> enterStreamed(reader)?.let { classes.within(it) { streamConstraints(reader) } }
                    else -> constraint(reader.materializeChild())
                }
            }
        }

        // The `class` attribute, or null when the container has no body.
        private fun enterStreamed(reader: XmlReader): String? {
            var containerClasses = ""
            val entered = reader.enterPeeked { name, value ->
                requireSupportedAttribute(name, value)
                if (name == "class") containerClasses = value
            }
            return if (entered) containerClasses else null
        }

        private fun streamGroup(reader: XmlReader) {
            val firstTag = reader.nextChildTag()
                ?: throw UnsupportedXcsp3Exception("group without a template constraint")
            require(firstTag != "args") { "group template must precede its <args> rows" }
            val template = reader.materializeChild()
            val used = template.explicitParamIndices()
            val intensionTemplate = intensionTemplateOf(template)
            while (true) {
                val tag = reader.nextChildTag() ?: break
                require(tag == "args") { "group: expected <args>, found <$tag>" }
                val args = reader.materializeChild()
                requireSupportedTree(args)
                applyGroupRow(template, used, intensionTemplate, listNames(args.textContent))
            }
        }

        // Re-parsing the expanded string per row would dominate the parse of group-heavy models.
        private fun intensionTemplateOf(template: XmlElement): FExpr? {
            requireSupportedTree(template)
            return if (template.tag == "intension" && FExpr.isScalarTemplate(template.textContent)) {
                FExpr.parse(template.textContent.trim())
            } else {
                null
            }
        }

        private fun requireSupportedTree(element: XmlElement) {
            for ((name, value) in element.attributes) requireSupportedAttribute(name, value)
            for (child in element.children) requireSupportedTree(child)
        }

        internal fun requireSupportedAttribute(name: String, value: String) {
            val reason = when {
                name in GUARDED_ATTRIBUTES || (name == "type" && value == "soft") ->
                    "reified or soft constraint attribute '$name'"

                name == "restriction" -> "unsupported list attribute 'restriction=\"$value\"'"

                name == "as" -> "unsupported element alias 'as=\"$value\"'"

                else -> return
            }
            throw UnsupportedXcsp3Exception(reason)
        }

        private fun applyGroupRow(
            template: XmlElement,
            used: Set<Int>,
            intensionTemplate: FExpr?,
            tokens: List<String>,
        ) {
            if (intensionTemplate != null) {
                classes.within(template.attr("class")) { intension(FExpr.substitute(intensionTemplate, tokens)) }
            } else {
                constraint(template.substituteParams(tokens, used))
            }
        }

        internal fun domainMin(vars: IntArray) = vars.minOf { domains[it].min }
        internal fun domainSpan(vars: IntArray) = vars.maxOf { domains[it].max } - domainMin(vars) + 1

        internal fun condition(text: String): Pair<LinearOp, Long> {
            val (opTok, rhs) = splitCondition(text)
            val (op, delta) = namedComparison(opTok) ?: throw UnsupportedXcsp3Exception("condition op '$opTok'")
            val k = rhs.toLongOrNull()
            val bound = if (k != null) {
                try {
                    addExact(k, delta.toLong())
                } catch (_: CheckedLongOverflowException) {
                    null
                }
            } else {
                null
            } ?: throw UnsupportedXcsp3Exception("condition '$text' (only 64-bit (op,const) supported)")
            return op to bound
        }

        fun build(): Xcsp3Problem {
            objective = objective?.let { spec ->
                if (spec.intCoefficientValues.size >= domains.size) spec
                else spec.copy(intCoefficients = spec.intCoefficientValues.copyOf(domains.size))
            }
            val implied = classes.mask(factors.size)?.also { mask ->
                // The forced-true literal is a constant every constraint shares, so no class owns its unit clause.
                for (i in mask.indices) {
                    val unit = factors[i]
                    if (unit is Clause && unit.literals.size == 1 && unit.literals[0] == trueLitCache) mask[i] = false
                }
            }?.takeIf { mask -> mask.any { it } }
            return Xcsp3Problem(
                problemBuilder.build(impliedFactorMask = implied, hasSymmetryBreaking = classes.hasSymmetryBreaking),
                objective,
                intVarNames = LinkedHashMap(varIds),
                sense = if (objectiveMaximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE,
                definedVars = definedVars.toIntArray(),
                definitionHints = definitionHints.toList(),
            )
        }

        companion object {
            private val GUARDED_ATTRIBUTES = setOf("reifiedBy", "hreifiedFrom", "hreifiedTo", "violationCost")
            internal val REL = setOf("eq", "ne", "le", "lt", "ge", "gt")
            internal val BOOL_FNS = setOf("and", "or", "not", "imp", "iff", "xor")
        }
    }
}
