package com.eignex.klause.formats.flatzinc

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lowering.CnfLowering
import com.eignex.klause.lowering.DivModRelation
import com.eignex.klause.lowering.FloatCoordinate
import com.eignex.klause.lowering.FloatRepresentation
import com.eignex.klause.lowering.ImpliedFactors
import com.eignex.klause.lowering.ProblemBuilder
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.klause.lowering.postContradiction
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.collections.toSortedIntArray
import com.eignex.util.io.CharReader
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

internal class FlatZincCompiler(
    internal val model: FznModel,
    // Default domain for unbounded `var int` declarations.
    unboundedIntLo: Long? = null,
    unboundedIntHi: Long? = null,
    internal val exactFloats: Boolean = false,
    private val settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    private val semanticOverrides: SemanticOverrides = SemanticOverrides(),
) : CnfLowering {
    internal val sourceSemantics = FlatZincSemantics(
        unboundedIntLo = unboundedIntLo,
        unboundedIntHi = unboundedIntHi,
        exactFloats = exactFloats,
    ).resolve(semanticOverrides)
    private val integerSemantics = checkNotNull(sourceSemantics.effective.undeclaredIntegers)
    private val realSemantics = checkNotNull(sourceSemantics.effective.undeclaredReals)
    private val sourceRealLower = realSemantics.lower?.sourceRealBound() ?: Double.NEGATIVE_INFINITY
    private val sourceRealUpper = realSemantics.upper?.sourceRealBound() ?: Double.POSITIVE_INFINITY
    internal val unboundedIntLo = integerSemantics.lower ?: Long.MIN_VALUE
    internal val unboundedIntHi = integerSemantics.upper ?: Long.MAX_VALUE
    private val builder = ProblemBuilder(settings, sourceSemantics)
    private val elementBooleanViews = MutableIntIntMap()
    internal val booleanArrayValues = HashMap<BooleanArray, LongArray>()
    private val constIntVars = MutableLongIntMap()
    private val constFloatVars = HashMap<Long, FloatCoordinate>()
    private var constBoolTrue: Int = -1
    private var constBoolFalse: Int = -1
    private val implied = ImpliedFactors()
    private val divisionDefinitions = HashMap<DivisionKey, IntRange>()
    private var compilingImpliedConstraint = false

    internal val params = HashMap<String, ParamValue>()
    internal val boolVars get() = builder.boolVarIdByName
    internal val intVars get() = builder.intVarIdByName
    internal var floatRepresentations: Map<String, FloatRepresentation> = emptyMap()
    internal val floatVars = HashMap<String, FloatCoordinate>()
    private val narrowedFloats = HashMap<Int, FloatCoordinate>()
    internal val arrays = HashMap<String, FlatZincArray>()
    internal val intDomains get() = builder.intDomains
    internal val divModRelations = com.eignex.klause.lowering.DivModRelationIndex()
    override val factors: MutableList<Factor> get() = builder.factors
    internal val numBoolVars get() = builder.numBoolVars

    override fun newBool(): Int = builder.newBool()
    override var trueLitCache: Int
        get() = builder.trueLitCache
        set(value) {
            builder.trueLitCache = value
        }

    internal val numRealVars get() = builder.numRealVars

    internal val enumLabelsByVar = HashMap<String, List<String>>()

    internal val setVarsByName = LinkedHashMap<String, SetVarLayout>()

    internal fun compile(): FlatZincProgram {
        processDeclarations()
        floatRepresentations = floatVars.mapValues { FloatRepresentation(it.value.varId) }
        return compileConstraints()
    }

    internal fun processDeclarations() {
        for (decl in model.varDecls) {
            currentLine = decl.line
            currentCol = decl.col
            processDecl(decl)
        }
        if (narrowedFloats.isEmpty()) return
        // A later alias can narrow a coordinate already captured by several names and arrays.
        for (entry in floatVars.entries) {
            narrowedFloats[entry.value.varId]?.let { entry.setValue(it) }
        }
        for (entry in arrays.entries) {
            val array = entry.value as? FlatZincArray.Vars ?: continue
            val coordinates = array.floatCoordinates ?: continue
            if (coordinates.any { it.varId in narrowedFloats }) {
                entry.setValue(array.copy(floatCoordinates = coordinates.map { narrowedFloats[it.varId] ?: it }))
            }
        }
    }

    internal fun locateConstraint(c: FznConstraint) {
        currentLine = c.line
        currentCol = c.col
    }

    private fun compileConstraints(): FlatZincProgram {
        var hasSymmetryBreaking = false
        for (c in model.constraints) {
            locateConstraint(c)
            val redundant = c.name == "redundant_constraint" || c.name == "fzn_redundant_constraint" ||
                c.annotations.any { it.name == "klause_redundant" }
            val symmetry = c.name == "symmetry_breaking_constraint" || c.name == "fzn_symmetry_breaking_constraint" ||
                c.annotations.any { it.name == "klause_symmetry" }
            if (symmetry) hasSymmetryBreaking = true
            compilingImpliedConstraint = redundant || symmetry
            val before = factors.size
            processConstraint(c)
            if (compilingImpliedConstraint) implied.mark(before, factors.size)
        }
        val solveDirective = compileSolve()
        // Source references may allocate fixed literal columns before the Problem snapshot.
        val definitionHints = collectDefinitionHints()
        val problem = builder.build(implied.mask(factors.size), hasSymmetryBreaking)
        return FlatZincProgram(
            problem = problem,
            solve = solveDirective,
            boolVarsByName = boolVars,
            intVarsByName = intVars,
            floatVarsByName = floatVars,
            arraysByName = arrays,
            outputItems = model.output?.let { compileOutput(it) } ?: synthesizeOutputItems(),
            searchHints = compileSearchAnnotation(),
            enumLabelsByVar = enumLabelsByVar.toMap(),
            setVarsByName = setVarsByName.toMap(),
            floatRepresentations = floatRepresentations,
            semantics = sourceSemantics,
            definitionHints = definitionHints,
        )
    }

    // Share each signed literal's integer channel. Any ordinary use must make the
    // defining factor ordinary even when a classified constraint created it.
    internal fun booleanElementView(literal: Int): Int {
        val start = factors.size
        val existing = elementBooleanViews.getOrDefault(literal, -1)
        val column = if (existing >= 0) existing else {
            val id = builder.newInt(IntDomain(0L, 1L, settings.storage))
            elementBooleanViews.put(literal, id)
            channelBoolTo01(factors, Lit.variable(literal), id, whenTrue = Lit.isPositive(literal))
            id
        }
        implied.define(column, start, factors.size, compilingImpliedConstraint)
        return column
    }

    // Different divisions may write the same user column. Fixed divisors share by value,
    // and a remainder-only overflow guard is a distinct definition from a later quotient.
    private data class DivisionKey(val dividend: Int, val divisor: Int, val constant: Long?, val remainderOnly: Boolean)

    internal fun postDivision(a: Int, b: Int, relation: DivModRelation) {
        val fixed = intDomains[b].takeIf { it.isFixed }?.min
        val key = DivisionKey(a, if (fixed == null) b else -1, fixed, relation.quotient < 0)
        val start = factors.size
        factors.addAll(relation.factors)
        val definition = divisionDefinitions.getOrPut(key) { start until factors.size }
        if (!compilingImpliedConstraint && definition.first < start) {
            implied.promote(definition.first, definition.last + 1)
        }
    }

    internal fun processDecl(d: FznVarDecl) {
        ensureFreshName(d.name)
        if (d.type is FznType.Array) {
            processArrayDecl(d.name, d.type, d.value, d.isVar)
            if (d.isVar) recordEnumLabels(d)
            return
        }
        if (!d.isVar) {
            val value = d.value ?: failHere("parameter `${d.name}` requires an initializer")
            params[d.name] = evaluateParam(d.name, value, d.type)
            return
        }
        // Keep scalar aliases attached to the source var id.
        if (d.value != null && d.type !is FznType.SetOfInt) {
            aliasScalarVar(d.name, d.type, d.value)
        } else if (d.type is FznType.SetOfInt) {
            allocSetVar(d.name, d.type, d.value)
        } else {
            allocScalar(d.name, d.type)
        }
        recordEnumLabels(d)
    }

    private fun allocScalar(name: String, type: FznType): Int = when (type) {
        FznType.Bool -> allocBool(name)
        FznType.IntAny -> allocUndeclaredInt(name)
        is FznType.IntRange -> allocInt(name, type.lo, type.hi)
        is FznType.IntSet -> allocIntSet(name, type)
        FznType.FloatAny -> allocOpenFloat(name)
        is FznType.FloatRange -> allocFloat(name, type.lo, type.hi)
        is FznType.SetOfInt, is FznType.Array -> failHere("`$name`: unexpected scalar type ${type::class.simpleName}")
    }

    internal fun aliasScalarVar(name: String, type: FznType, rhs: FznExpr) {
        when (type) {
            FznType.Bool -> boolVars[name] = Lit.variable(resolveBoolLit(rhs))

            FznType.IntAny -> intVars[name] = resolveIntVar(rhs)

            is FznType.IntSet, is FznType.IntRange -> {
                val id = resolveIntVar(rhs)
                restrictIntDomain(id, type)
                intVars[name] = id
            }

            is FznType.FloatRange, FznType.FloatAny -> floatVars[name] = resolveFloatAlias(rhs, type)

            is FznType.SetOfInt, is FznType.Array -> failHere(
                "`$name`: unexpected aliased type ${type::class.simpleName}",
            )
        }
    }

    private fun resolveFloatAlias(rhs: FznExpr, type: FznType): FloatCoordinate {
        if (type is FznType.FloatRange) {
            val ref = resolveFloatVarOrConst(rhs)
            if (ref is FloatRef.Const) {
                if (ref.value >= type.lo && ref.value <= type.hi) return constFloat(ref.value)
                // Out-of-range alias posts disjoint tolerance rows; keep a dedicated column off the constant cache.
                val fresh = newFloat(ref.value)
                postFloatBound(fresh.varId, LinearOp.GE, type.lo)
                postFloatBound(fresh.varId, LinearOp.LE, type.hi)
                return fresh
            }
        }
        val coordinate = resolveFloatElement(rhs)
        if (type !is FznType.FloatRange) return coordinate
        val id = coordinate.varId
        val narrowed = builder.narrowReal(id, type.lo, type.hi)
        if (narrowed == null) {
            // Disjoint intervals can still overlap within tolerance. Keep the column valid for the LP.
            postFloatBound(id, LinearOp.GE, type.lo)
            postFloatBound(id, LinearOp.LE, type.hi)
        } else if (narrowed.lo != coordinate.lo || narrowed.hi != coordinate.hi) {
            narrowedFloats[id] = narrowed
        }
        return narrowed ?: coordinate
    }

    internal fun recordEnumLabels(d: FznVarDecl) {
        val ann = d.annotations.firstOrNull { it.name == "klause_enum_labels" } ?: return
        if (ann.args.size != 1) failHere("klause_enum_labels: expected 1 array arg")
        val arr = ann.args[0] as? FznExpr.ArrayLit
            ?: failHere("klause_enum_labels: expected array literal")
        val labels = arr.elements.map {
            (it as? FznExpr.StringLit)?.value
                ?: failHere("klause_enum_labels: elements must be string literals")
        }
        enumLabelsByVar[d.name] = labels
    }

    private fun processArrayDecl(name: String, type: FznType.Array, initializer: FznExpr?, isVar: Boolean) {
        val value = arrayInitializer(name, type, initializer, isVar)
        if (!isVar) {
            val lit = value ?: failHere("parameter array `$name` requires an initializer")
            val source = (initializer as? FznExpr.Ident)?.let { arrays[it.name] }
            val arr = when (source) {
                is FlatZincArray.BoolParam -> source.copy(name = name)
                is FlatZincArray.FloatParam -> source.copy(name = name)
                is FlatZincArray.IntSetParam -> source.copy(name = name)
                is FlatZincArray.IntParam -> if (type.element.isFloat()) {
                    compileParamArray(name, type.element, lit)
                } else {
                    source.copy(name = name)
                }
                else -> compileParamArray(name, type.element, lit)
            }
            validateParameterArray(name, type.element, arr)
            arrays[name] = arr
            params[name] = ParamValue.Array(arr)
            return
        }
        if (type.element is FznType.SetOfInt) {
            val layouts = ArrayList<SetVarLayout>(type.length)
            if (value != null) {
                val allowed = allowedSetElements(type.element.element, name)
                val sharedUniverse: IntArray? = run {
                    val acc = IntHashSet()
                    for (e in value.elements) {
                        val l = existingSetLayoutOrNull(e) ?: continue
                        for (u in l.elements) acc.add(u)
                    }
                    if (acc.isEmpty()) null else acc.toSortedIntArray()
                }
                for ((i, e) in value.elements.withIndex()) {
                    val existing = existingSetLayoutOrNull(e)
                    if (existing != null) {
                        if (allowed != null) restrictSetLayout(existing, allowed)
                        layouts.add(existing)
                    } else if (e is FznExpr.Ident && e.name !in params) {
                        failHere("array `$name`: set-var `${e.name}` referenced before its declaration")
                    } else {
                        val elemName = "$name[${i + 1}]"
                        val members = resolveSetLiteral(e)
                        if (allowed != null && members.any { it.toLong() !in allowed }) {
                            postFalseFactor()
                        }
                        val universeSet = IntHashSet()
                        for (m in members) universeSet.add(m)
                        if (sharedUniverse != null) for (u in sharedUniverse) universeSet.add(u)
                        val universe = if (universeSet.isEmpty()) {
                            intArrayOf(0)
                        } else {
                            universeSet.toSortedIntArray()
                        }
                        val layout = pinnedSetLayout(elemName, universe, members)
                        setVarsByName[elemName] = layout
                        layouts.add(layout)
                    }
                }
            } else {
                for (i in 0 until type.length) {
                    val elemName = "$name[${i + 1}]"
                    allocSetVar(elemName, type.element)
                    layouts.add(setVarsByName.getValue(elemName))
                }
            }
            arrays[name] = FlatZincArray.SetVars(name, layouts)
            return
        }
        val length = type.length
        val varIds = IntArray(length)
        val coordinates = if (type.element is FznType.FloatRange ||
            type.element == FznType.FloatAny
        ) {
            ArrayList<FloatCoordinate>()
        } else {
            null
        }
        if (value != null) {
            for ((i, e) in value.elements.withIndex()) {
                if (coordinates != null) {
                    val fb = resolveFloatAlias(e, type.element)
                    varIds[i] = fb.varId
                    coordinates.add(fb)
                } else {
                    varIds[i] = resolveVarRef(e, type.element)
                }
            }
        } else {
            for (i in 0 until length) {
                val elemName = "$name[${i + 1}]"
                varIds[i] = allocScalar(elemName, type.element)
                coordinates?.add(floatVars.getValue(elemName))
            }
        }
        arrays[name] = FlatZincArray.Vars(name, varIds, arrayElementKind(type.element), coordinates?.toList())
    }

    private fun validateParameterArray(name: String, element: FznType, array: FlatZincArray) {
        val valid = when {
            element is FznType.FloatRange && array is FlatZincArray.FloatParam ->
                array.values.all { it in element.lo..element.hi }

            element is FznType.SetOfInt && array is FlatZincArray.IntSetParam -> {
                val allowed = allowedSetElements(element.element, name) ?: return
                array.values.all { allowed.containsAllRuns(it) }
            }

            array is FlatZincArray.IntParam -> {
                val allowed = allowedSetElements(element, name) ?: return
                array.values.all { it in allowed }
            }

            else -> true
        }
        if (!valid) failHere("array `$name` contains a value outside its declared domain")
    }

    internal fun arrayElementKind(t: FznType): FlatZincArray.Vars.ElementKind = when (t) {
        FznType.Bool -> FlatZincArray.Vars.ElementKind.Bool
        is FznType.IntRange, is FznType.IntSet, FznType.IntAny -> FlatZincArray.Vars.ElementKind.Int
        is FznType.FloatRange, FznType.FloatAny -> FlatZincArray.Vars.ElementKind.Float
        is FznType.SetOfInt -> unsupportedHere("set-of-int element kind not supported")
        is FznType.Array -> unsupportedHere("nested arrays not supported")
    }

    // Only declared variables and their array elements enter the name maps. A generated column has no name, so no
    // source spelling can alias it.
    internal fun allocBool(name: String): Int = builder.newBool(name)

    // FlatZinc has one identifier namespace: a duplicate would let a later lookup select a different solver
    // variable than already-emitted factors reference.
    private fun ensureFreshName(name: String) {
        if (name in params || name in boolVars || name in intVars || name in floatVars ||
            name in arrays || name in setVarsByName
        ) {
            failHere("duplicate declaration of `$name`")
        }
    }

    // A Clause rejects zero literals, so an exact contradiction is a fresh Boolean pinned both ways. Only for
    // exact infeasibility: a value an approximate encoding cannot represent must reject via failHere, or the
    // instance would be silently reported unsatisfiable.
    internal fun postFalseFactor() {
        factors.postContradiction(newBool())
    }

    private fun allocUndeclaredInt(name: String): Int {
        val id = allocInt(name, unboundedIntLo, unboundedIntHi)
        builder.markOpen(id, integerSemantics.lower == null, integerSemantics.upper == null)
        return id
    }

    internal fun newBool(value: Boolean): Int = newBool().also {
        factors.add(Clause(intArrayOf(Lit.make(it, value))))
    }

    internal fun constBool(value: Boolean): Int {
        val start = factors.size
        val existing = if (value) constBoolTrue else constBoolFalse
        val id = if (existing >= 0) existing else {
            newBool(value).also { created ->
                if (value) constBoolTrue = created else constBoolFalse = created
            }
        }
        // Negative keys stay disjoint from int var ids so constant pins promote out of implied constraints.
        implied.define(if (value) -1 else -2, start, factors.size, compilingImpliedConstraint)
        return id
    }

    internal fun newInt(lo: Long, hi: Long): Int = builder.newInt(IntDomain(lo, hi, settings.storage))

    internal fun constInt(value: Long): Int {
        val existing = constIntVars.getOrDefault(value, -1)
        if (existing >= 0) return existing
        return newInt(value, value).also { constIntVars.put(value, it) }
    }

    internal fun allocInt(name: String, lo: Long, hi: Long): Int {
        if (lo > hi) {
            postFalseFactor()
            return builder.newInt(IntDomain(0L, 0L, settings.storage), name)
        }
        return builder.newInt(IntDomain(lo, hi, settings.storage), name)
    }

    internal fun allocIntSet(name: String, t: FznType.IntSet): Int {
        val sorted = t.values.distinct().sorted().toLongArray()
        if (sorted.isEmpty()) {
            postFalseFactor()
            return builder.newInt(IntDomain(0L, 0L, settings.storage), name)
        }
        return builder.newInt(intDomainFromSurvivors(sorted, settings.storage), name)
    }

    // One indicator Boolean per universe element.
    internal fun allocSetVar(name: String, type: FznType.SetOfInt, initializer: FznExpr? = null) {
        val existing = initializer?.let(::existingSetLayoutOrNull)
        if (existing != null) {
            allowedSetElements(type.element, name)?.let { restrictSetLayout(existing, it) }
            setVarsByName[name] = existing
            return
        }
        if (initializer == null) {
            val elements = universeElements(type.element, name)
            setVarsByName[name] = SetVarLayout(name, elements, IntArray(elements.size) { newBool() })
            return
        }
        val members = resolveSetLiteral(initializer)
        val elements = if (type.element == FznType.IntAny) members else universeElements(type.element, name)
        setVarsByName[name] = pinnedSetLayout(name, elements, members)
        if (members.any { elements.binarySearchInt(it) < 0 }) postFalseFactor()
    }

    internal fun restrictIntDomain(id: Int, type: FznType) {
        when (type) {
            is FznType.IntSet -> {
                val values = type.values.filter { it in intDomains[id] }.distinct().sorted().toLongArray()
                if (values.isEmpty()) {
                    postFalseFactor()
                } else {
                    builder.restrictInt(id, intDomainFromSurvivors(values, settings.storage))
                }
            }

            is FznType.IntRange -> {
                val current = intDomains[id]
                if (type.lo > type.hi || type.lo > current.max || type.hi < current.min) {
                    postFalseFactor()
                    return
                }
                val raised = current.withMinAtLeast(type.lo)
                if (type.hi < raised.min) {
                    postFalseFactor()
                    return
                }
                builder.restrictInt(id, raised.withMaxAtMost(type.hi))
            }

            else -> Unit
        }
    }

    private fun existingSetLayoutOrNull(expr: FznExpr): SetVarLayout? = when (expr) {
        is FznExpr.Ident -> setVarsByName[expr.name]
        is FznExpr.ArrayAccess -> (arrays[expr.name] as? FlatZincArray.SetVars)?.let { arr ->
            arr.layouts[arrayOffset(arr.layouts.size, expr.index, expr.name)]
        }
        else -> null
    }

    // The values a set element type allows, or null when it allows every integer.
    private fun allowedSetElements(elementType: FznType, ownerName: String): FlatZincIntSet? = when (elementType) {
        FznType.IntAny -> null

        is FznType.IntRange -> FlatZincIntSet.range(elementType.lo, elementType.hi)

        is FznType.IntSet -> FlatZincIntSet.ofValues(elementType.values)

        else -> failHere(
            "set `$ownerName`: universe must be an int range or int set, got ${elementType::class.simpleName}",
        )
    }

    private fun restrictSetLayout(layout: SetVarLayout, allowed: FlatZincIntSet) {
        for (k in layout.elements.indices) {
            if (layout.elements[k].toLong() !in allowed) {
                factors.add(Clause(intArrayOf(Lit.make(layout.indicatorBoolIds[k], false))))
            }
        }
    }

    internal fun universeElements(elem: FznType, ownerName: String): IntArray {
        val allowed = allowedSetElements(elem, ownerName)
            ?: failHere("set `$ownerName`: universe must be an int range or int set, got ${elem::class.simpleName}")
        return materializeSetElements(allowed, ownerName)
    }

    internal fun allocOpenFloat(name: String): Int = allocFloat(name, sourceRealLower, sourceRealUpper)

    internal fun allocFloat(name: String, lo: Double, hi: Double): Int {
        val id = builder.newReal(lo, hi)
        floatVars[name] = FloatCoordinate(id, lo, hi)
        return id
    }

    internal fun newFloat(value: Double): FloatCoordinate =
        FloatCoordinate(builder.newReal(value, value), value, value)

    internal fun constFloat(value: Double): FloatCoordinate =
        constFloatVars.getOrPut(value.toRawBits()) { newFloat(value) }

    internal sealed interface ParamValue {
        data class Bool(val value: Boolean) : ParamValue
        data class Int(val value: Long) : ParamValue
        data class Float(val value: Double) : ParamValue
        data class IntSet(val set: FlatZincIntSet) : ParamValue
        data class Array(val arr: FlatZincArray) : ParamValue
    }

    internal fun compileSolve(): SolveDirective = when (val s = model.solve) {
        is FznSolve.Satisfy -> SolveDirective.Satisfy

        is FznSolve.Minimize -> {
            val (varId, kind) = resolveObjective(s.obj)
            SolveDirective.Minimize(varId, kind)
        }

        is FznSolve.Maximize -> {
            val (varId, kind) = resolveObjective(s.obj)
            SolveDirective.Maximize(varId, kind)
        }
    }

    private fun resolveObjective(e: FznExpr): Pair<Int, SolveDirective.ObjKind> = when (e) {
        is FznExpr.IntLit -> constInt(e.value) to SolveDirective.ObjKind.Int

        is FznExpr.FloatLit -> constFloat(e.value).varId to SolveDirective.ObjKind.Float

        is FznExpr.BoolLit -> constBool(e.value) to SolveDirective.ObjKind.Bool

        is FznExpr.Ident -> resolveNamedObjective(e.name)

        else -> failHere("solve objective must be a variable name")
    }

    private fun resolveNamedObjective(name: String): Pair<Int, SolveDirective.ObjKind> {
        when (val parameter = params[name]) {
            is ParamValue.Int -> return constInt(parameter.value) to SolveDirective.ObjKind.Int
            is ParamValue.Float -> return constFloat(parameter.value).varId to SolveDirective.ObjKind.Float
            is ParamValue.Bool -> return constBool(parameter.value) to SolveDirective.ObjKind.Bool
            else -> Unit
        }
        boolVars[name]?.let { return it to SolveDirective.ObjKind.Bool }
        floatVars[name]?.let { return it.varId to SolveDirective.ObjKind.Float }
        intVars[name]?.let { return it to SolveDirective.ObjKind.Int }
        failHere("solve objective `$name` is not a declared variable")
    }

    internal fun synthesizeOutputItems(): List<OutputItem> {
        val items = ArrayList<OutputItem>()
        for (decl in model.varDecls) {
            val asArray = decl.annotations.firstOrNull { it.name == "output_array" }
            val asVar = decl.annotations.firstOrNull { it.name == "output_var" }
            when {
                asArray != null -> {
                    items += OutputItem.Literal("${decl.name} = ")
                    items += OutputItem.ShowArray(decl.name)
                    items += OutputItem.Literal(";\n")
                }

                asVar != null -> {
                    items += OutputItem.Literal("${decl.name} = ")
                    items += OutputItem.ShowVar(decl.name)
                    items += OutputItem.Literal(";\n")
                }
            }
        }
        return items
    }

    internal fun compileOutput(items: List<FznExpr>): List<OutputItem> = items.map { compileOutputItem(it) }

    internal fun compileOutputItem(e: FznExpr): OutputItem = when (e) {
        is FznExpr.StringLit -> OutputItem.Literal(e.value)

        is FznExpr.AnnCall -> when (e.name) {
            "show" -> {
                val arg = e.args.firstOrNull() ?: failHere("show() needs an argument")
                when (arg) {
                    is FznExpr.Ident -> {
                        if (arg.name in arrays) {
                            OutputItem.ShowArray(arg.name)
                        } else {
                            OutputItem.ShowVar(arg.name)
                        }
                    }

                    else -> unsupportedHere("show(): unsupported argument shape")
                }
            }

            else -> unsupportedHere("output: unsupported function call `${e.name}`")
        }

        else -> unsupportedHere("unsupported output item: ${e::class.simpleName}")
    }

    // Position of the declaration or constraint being compiled, so semantic errors report their origin.
    private var currentLine = 0
    private var currentCol = 0

    internal fun failHere(msg: String): Nothing = throw FlatZincParseException(msg, currentLine, currentCol)

    // For well-formed constructs klause does not support; malformed input uses failHere.
    internal fun unsupportedHere(msg: String): Nothing = throw UnsupportedFlatZincException(
        msg,
        currentLine,
        currentCol,
    )

    // A located parse error rather than an index crash on a malformed arity.
    internal fun expectArity(c: FznConstraint, n: Int) {
        if (c.args.size != n) failHere("`${c.name}` expects $n arguments, got ${c.args.size}")
    }
}

/** Parse and compile FlatZinc from an in-memory [String]. */
fun parseFlatZinc(
    source: String,
    unboundedIntLo: Long? = null,
    unboundedIntHi: Long? = null,
    exactFloats: Boolean = false,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): FlatZincProgram = parseFlatZinc(
    StringCharSource(source),
    unboundedIntLo = unboundedIntLo,
    unboundedIntHi = unboundedIntHi,
    exactFloats = exactFloats,
    settings = settings,
    semanticOverrides = semanticOverrides,
)

/** Parse and compile FlatZinc from a streamed [source] without holding the whole file or its token list. */
fun parseFlatZinc(
    source: CharSource,
    unboundedIntLo: Long? = null,
    unboundedIntHi: Long? = null,
    exactFloats: Boolean = false,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): FlatZincProgram {
    val model = FlatZincParser(FlatZincLexer(CharReader(source))).parse()
    return FlatZincCompiler(
        model,
        unboundedIntLo = unboundedIntLo,
        unboundedIntHi = unboundedIntHi,
        exactFloats = exactFloats,
        settings = settings,
        semanticOverrides = semanticOverrides,
    ).compile()
}
