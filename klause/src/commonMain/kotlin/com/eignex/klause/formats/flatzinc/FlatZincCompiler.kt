package com.eignex.klause.formats.flatzinc

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lowering.CnfLowering
import com.eignex.klause.lowering.FloatCoordinate
import com.eignex.klause.lowering.FloatRepresentation
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.toSortedIntArray
import com.eignex.util.io.CharReader
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

internal class FlatZincCompiler(
    internal val model: FznModel,
    // Compatibility hint; source retention is independent of the requested search.
    internal val forLocalSearch: Boolean = false,
    // Default domain for unbounded `var int` declarations.
    unboundedIntLo: Long? = null,
    unboundedIntHi: Long? = null,
    internal val exactFloats: Boolean = false,
    private val settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    internal val floatChoiceLimit: Int = 4096,
    internal val booleanZeroSumClauseLimit: Int = 32_768,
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
    private val openIntegerLower = IntHashSet()
    private val openIntegerUpper = IntHashSet()
    private val elementBooleanViewFactors = MutableIntIntMap()
    private val requiredElementBooleanViewFactors = IntHashSet()
    private var compilingImpliedConstraint = false

    init {
        require(booleanZeroSumClauseLimit >= 0) { "booleanZeroSumClauseLimit must be nonnegative" }
        require(floatChoiceLimit > 0) { "floatChoiceLimit must be positive" }
    }

    internal val params = HashMap<String, ParamValue>()
    internal val boolVars = HashMap<String, Int>()
    internal val intVars = HashMap<String, Int>()
    internal val booleanIntegerChannels = HashMap<Int, Int>()
    internal var lowerBooleanZeroSums: Boolean = true
    internal var floatRepresentations: Map<String, FloatRepresentation> = emptyMap()
    internal val floatVars = HashMap<String, FloatCoordinate>()
    private val narrowedFloats = HashMap<Int, FloatCoordinate>()
    internal val arrays = HashMap<String, FlatZincArray>()
    internal val intDomains = ArrayList<IntDomain>()
    internal val divModRelations = com.eignex.klause.lowering.DivModRelationIndex()
    override val factors: MutableList<Factor> = ArrayList()
    internal var numBoolVars: Int = 0

    override fun newBool(): Int = numBoolVars++
    override var trueLitCache: Int = -1

    internal val realLo = ArrayList<Double>()
    internal val realHi = ArrayList<Double>()
    internal val finiteFloatChoices = HashMap<Int, DoubleArray>()
    internal val finiteFloatElements = HashMap<Int, FiniteFloatDomain>()
    internal val floatValueLiterals = HashMap<Pair<Int, Double>, Int>()
    internal val integerFloatSources = HashMap<Int, Int>()

    internal data class IntegerFloatImage(val variable: Int, val scale: Double)
    internal data class IntegerFloatProduct(val factor: Product?, val image: AffineFloatImage)

    internal val integerFloatImages = HashMap<Int, IntegerFloatImage>()
    internal val affineFloatImages = HashMap<Int, AffineFloatImage>()
    internal val integerFloatProducts = HashMap<FznConstraint, IntegerFloatProduct>()

    internal val enumLabelsByVar = HashMap<String, List<String>>()

    internal val setVarsByName = LinkedHashMap<String, SetVarLayout>()

    internal fun compile(): FlatZincProgram {
        processDeclarations()
        floatRepresentations = floatVars.mapValues { FloatRepresentation(it.value.varId) }
        integerFloatImages.putAll(collectIntegerFloatImages())
        collectAffineFloatImages()
        if (floatVars.isNotEmpty()) {
            for (domain in collectFiniteFloatDomains()) {
                recordFiniteFloatChoices(domain)
            }
            emitFiniteFloatDomains()
        }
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
        collectBooleanIntegerChannels()
        selectBooleanZeroSumLowering()
        val impliedFactorIds = IntArrayList()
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
            if (compilingImpliedConstraint) for (i in before until factors.size) impliedFactorIds.add(i)
        }
        val solveDirective = compileSolve()
        // Source references may allocate fixed literal columns before the Problem snapshot.
        val definitionHints = collectDefinitionHints()
        val impliedFactorMask = if (impliedFactorIds.isEmpty()) {
            null
        } else {
            BooleanArray(factors.size).also { mask ->
                impliedFactorIds.forEach { i -> mask[i] = true }
                // A view first emitted by an implied lookup can define an ordinary lookup.
                requiredElementBooleanViewFactors.forEach { i -> mask[i] = false }
            }
        }
        // Root probing from the presolve config runs later, in the presolve lane.
        val problem = Problem(
            settings = settings,
            semantics = sourceSemantics,
            numBoolVars = numBoolVars,
            numIntVars = intDomains.size,
            intDomains = intDomains.toTypedArray(),
            factors = factors.toTypedArray(),
            impliedFactorMask = impliedFactorMask,
            hasSymmetryBreaking = hasSymmetryBreaking,
            numRealVars = realLo.size,
            realLower = realLo.toDoubleArray(),
            realUpper = realHi.toDoubleArray(),
            openIntLo = if (openIntegerLower.isEmpty()) null else BooleanArray(intDomains.size) {
                it in openIntegerLower
            },
            openIntHi = if (openIntegerUpper.isEmpty()) null else BooleanArray(intDomains.size) {
                it in openIntegerUpper
            },
        )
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
        val existing = elementBooleanViewFactors.getOrDefault(literal, -1)
        if (existing >= 0) {
            if (!compilingImpliedConstraint) requiredElementBooleanViewFactors.add(existing)
            return (factors[existing] as Linear).vars[0]
        }
        val column = intDomains.size
        intDomains.add(IntDomain(0L, 1L, settings.storage))
        elementBooleanViewFactors.put(literal, factors.size)
        channelBoolTo01(factors, Lit.variable(literal), column, whenTrue = Lit.isPositive(literal))
        return column
    }

    internal fun processDecl(d: FznVarDecl) {
        ensureFreshName(d.name)
        if (!d.isVar) {
            val value = d.value ?: failHere("parameter `${d.name}` requires an initializer")
            params[d.name] = evaluateParam(value, d.type)
            (params[d.name] as? ParamValue.Array)?.let { arr ->
                arrays[d.name] = arr.arr
            }
            return
        }
        // Keep scalar aliases attached to the source var id.
        if (d.isVar && d.value != null && d.type !is FznType.Array && d.type !is FznType.SetOfInt) {
            aliasScalarVar(d.name, d.type, d.value)
            recordEnumLabels(d)
            return
        }
        when (val t = d.type) {
            FznType.Bool -> allocBool(d.name)

            FznType.IntAny -> allocUndeclaredInt(d.name)

            is FznType.IntRange -> allocInt(d.name, t.lo, t.hi)

            is FznType.IntSet -> allocIntSet(d.name, t)

            FznType.FloatAny -> allocOpenFloat(d.name)

            is FznType.FloatRange -> allocFloat(d.name, t.lo, t.hi)

            is FznType.SetOfInt -> allocSetVar(d.name, t, d.value)

            is FznType.Array -> processArrayDecl(d.name, t, d.value, d.isVar)
        }
        recordEnumLabels(d)
    }

    internal fun aliasScalarVar(name: String, type: FznType, rhs: FznExpr) {
        when (type) {
            FznType.Bool -> boolVars[name] = Lit.variable(resolveBoolLit(rhs))

            FznType.IntAny -> intVars[name] = resolveIntVar(rhs)

            is FznType.IntSet -> {
                val id = resolveIntVar(rhs)
                val values = type.values.filter { it in intDomains[id] }.distinct().sorted().toLongArray()
                if (values.isEmpty()) {
                    postFalseFactor()
                } else {
                    intDomains[id] = intDomainFromSurvivors(values, settings.storage)
                    openIntegerLower.remove(id)
                    openIntegerUpper.remove(id)
                }
                intVars[name] = id
            }

            is FznType.IntRange -> {
                val id = resolveIntVar(rhs)
                intDomains[id] = intDomains[id].withMinAtLeast(type.lo).withMaxAtMost(type.hi)
                openIntegerLower.remove(id)
                openIntegerUpper.remove(id)
                intVars[name] = id
            }

            is FznType.FloatRange, FznType.FloatAny -> floatVars[name] = resolveFloatAlias(rhs, name, type)

            is FznType.SetOfInt, is FznType.Array -> failHere(
                "`$name`: unexpected aliased type ${type::class.simpleName}",
            )
        }
    }

    private fun resolveFloatAlias(rhs: FznExpr, name: String, type: FznType): FloatCoordinate {
        val coordinate = resolveFloatElement(rhs, name)
        if (type !is FznType.FloatRange) return coordinate
        val id = coordinate.varId
        val lo = maxOf(realLo[id], type.lo)
        val hi = minOf(realHi[id], type.hi)
        if (lo > hi) {
            // Disjoint intervals can still overlap within tolerance. Keep the column valid for the LP.
            postExactFloatLinear(doubleArrayOf(1.0), intArrayOf(id), LinearOp.GE, type.lo)
            postExactFloatLinear(doubleArrayOf(1.0), intArrayOf(id), LinearOp.LE, type.hi)
        } else if (lo != realLo[id] || hi != realHi[id]) {
            realLo[id] = lo
            realHi[id] = hi
            narrowedFloats[id] = FloatCoordinate(id, lo, hi)
        }
        return coordinate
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

    internal fun processArrayDecl(name: String, type: FznType.Array, value: FznExpr?, isVar: Boolean) {
        if (!isVar) {
            value ?: failHere("parameter array `$name` requires an initializer")
            val lit = value as? FznExpr.ArrayLit
                ?: failHere("parameter array `$name`: expected array literal initializer")
            val arr = compileParamArray(name, type.element, lit)
            arrays[name] = arr
            params[name] = ParamValue.Array(arr)
            return
        }
        if (type.element is FznType.SetOfInt) {
            val layouts = ArrayList<SetVarLayout>(type.length)
            if (value is FznExpr.ArrayLit) {
                if (value.elements.size != type.length) {
                    failHere("array `$name`: initializer length ${value.elements.size} != declared ${type.length}")
                }
                val sharedUniverse: IntArray? = run {
                    val acc = IntHashSet()
                    for (e in value.elements) {
                        if (e is FznExpr.Ident) {
                            val l = setVarsByName[e.name] ?: continue
                            for (u in l.elements) acc.add(u)
                        }
                    }
                    if (acc.isEmpty()) null else acc.toSortedIntArray()
                }
                for ((i, e) in value.elements.withIndex()) {
                    if (e is FznExpr.Ident) {
                        val layout = setVarsByName[e.name]
                            ?: failHere("array `$name`: set-var `${e.name}` referenced before its declaration")
                        layouts.add(layout)
                    } else {
                        val elemName = "$name[${i + 1}]"
                        val members = resolveSetLiteral(e)
                        val universeSet = IntHashSet()
                        for (m in members) universeSet.add(m)
                        if (sharedUniverse != null) for (u in sharedUniverse) universeSet.add(u)
                        val universe = if (universeSet.isEmpty()) {
                            intArrayOf(0)
                        } else {
                            universeSet.toSortedIntArray()
                        }
                        val indicatorIds = IntArray(universe.size) { k ->
                            allocBool("__set_${elemName}_${universe[k]}")
                        }
                        val layout = SetVarLayout(elemName, universe, indicatorIds)
                        setVarsByName[elemName] = layout
                        for (k in universe.indices) {
                            val inSet = members.binarySearchInt(universe[k]) >= 0
                            factors.add(Clause(intArrayOf(Lit.make(indicatorIds[k], inSet))))
                        }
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
        if (value is FznExpr.ArrayLit) {
            if (value.elements.size != length) {
                failHere("array `$name`: initializer length ${value.elements.size} != declared $length")
            }
            for ((i, e) in value.elements.withIndex()) {
                if (coordinates != null) {
                    val fb = resolveFloatAlias(e, "$name[${i + 1}]", type.element)
                    varIds[i] = fb.varId
                    coordinates.add(fb)
                } else {
                    varIds[i] = resolveVarRef(e, type.element)
                }
            }
            val kind = arrayElementKind(type.element)
            arrays[name] = FlatZincArray.Vars(name, varIds, kind, coordinates?.toList())
            return
        }
        for (i in 0 until length) {
            val elemName = "$name[${i + 1}]"
            when (val t = type.element) {
                FznType.Bool -> varIds[i] = allocBool(elemName)

                is FznType.IntRange -> varIds[i] = allocInt(elemName, t.lo, t.hi)

                is FznType.IntSet -> varIds[i] = allocIntSet(elemName, t)

                is FznType.FloatRange -> {
                    val v = allocFloat(elemName, t.lo, t.hi)
                    varIds[i] = v
                    requireNotNull(coordinates).add(floatVars.getValue(elemName))
                }

                FznType.FloatAny -> {
                    varIds[i] = allocOpenFloat(elemName)
                    requireNotNull(coordinates).add(floatVars.getValue(elemName))
                }

                FznType.IntAny -> varIds[i] = allocUndeclaredInt(elemName)

                is FznType.SetOfInt -> unsupportedHere("array `$name`: array of set-of-int not supported")

                is FznType.Array -> unsupportedHere("nested arrays not supported")
            }
        }
        val kind = arrayElementKind(type.element)
        arrays[name] = FlatZincArray.Vars(name, varIds, kind, coordinates?.toList())
    }

    internal fun arrayElementKind(t: FznType): FlatZincArray.Vars.ElementKind = when (t) {
        FznType.Bool -> FlatZincArray.Vars.ElementKind.Bool
        is FznType.IntRange, is FznType.IntSet, FznType.IntAny -> FlatZincArray.Vars.ElementKind.Int
        is FznType.FloatRange, FznType.FloatAny -> FlatZincArray.Vars.ElementKind.Float
        is FznType.SetOfInt -> unsupportedHere("set-of-int element kind not supported")
        is FznType.Array -> unsupportedHere("nested arrays not supported")
    }

    internal fun allocBool(name: String): Int {
        val id = numBoolVars++
        boolVars[name] = id
        return id
    }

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
        val f = allocBool("__false_$numBoolVars")
        factors.add(Clause(intArrayOf(Lit.make(f, true))))
        factors.add(Clause(intArrayOf(Lit.make(f, false))))
    }
    private fun allocUndeclaredInt(name: String): Int {
        val id = allocInt(name, unboundedIntLo, unboundedIntHi)
        if (integerSemantics.lower == null) openIntegerLower.add(id)
        if (integerSemantics.upper == null) openIntegerUpper.add(id)
        return id
    }

    internal fun allocInt(name: String, lo: Long, hi: Long): Int {
        val id = intDomains.size
        intDomains.add(IntDomain(lo, hi, settings.storage))
        intVars[name] = id
        return id
    }

    internal fun allocIntSet(name: String, t: FznType.IntSet): Int {
        val sorted = t.values.distinct().sorted().toLongArray()
        if (sorted.isEmpty()) failHere("int variable `$name` has an empty domain")
        val id = allocInt(name, sorted.first(), sorted.last())
        intDomains[id] = intDomainFromSurvivors(sorted, settings.storage)
        return id
    }

    // One indicator Boolean per universe element.
    internal fun allocSetVar(name: String, type: FznType.SetOfInt, initializer: FznExpr? = null) {
        val elements = universeElements(type.element, name)
        val indicatorIds = IntArray(elements.size) { i ->
            allocBool("__set_${name}_${elements[i]}")
        }
        setVarsByName[name] = SetVarLayout(name, elements, indicatorIds)
        if (initializer != null) {
            val members = resolveSetLiteral(initializer)
            for (i in elements.indices) {
                val inSet = members.binarySearchInt(elements[i]) >= 0
                factors.add(Clause(intArrayOf(Lit.make(indicatorIds[i], inSet))))
            }
            for (m in members) {
                if (elements.binarySearchInt(m) < 0) {
                    failHere("set var `$name` initializer element $m outside declared universe")
                }
            }
        }
    }

    internal fun universeElements(elem: FznType, ownerName: String): IntArray = when (elem) {
        is FznType.IntRange -> {
            if (elem.lo > elem.hi) failHere("set `$ownerName` has an empty universe ${elem.lo}..${elem.hi}")
            if (elem.lo !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong() ||
                elem.hi !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()
            ) {
                failHere("set `$ownerName` universe must fit in 32-bit integers")
            }
            val size = elem.hi - elem.lo + 1
            if (size > Int.MAX_VALUE) failHere("set `$ownerName` universe is too large: $size elements")
            IntArray((elem.hi - elem.lo + 1).toInt()) { (elem.lo + it).toInt() }
        }

        is FznType.IntSet -> {
            if (elem.values.any { it !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong() }) {
                failHere("set `$ownerName` universe must fit in 32-bit integers")
            }
            elem.values.distinct().sorted().map { it.toInt() }.toIntArray()
        }

        else -> failHere("set `$ownerName`: universe must be an int range or int set, got ${elem::class.simpleName}")
    }

    internal fun allocOpenFloat(name: String): Int = allocFloat(name, sourceRealLower, sourceRealUpper)

    internal fun allocFloat(name: String, lo: Double, hi: Double): Int {
        val id = realLo.size
        realLo.add(lo)
        realHi.add(hi)
        floatVars[name] = FloatCoordinate(id, lo, hi)
        return id
    }

    internal sealed interface ParamValue {
        data class Bool(val value: Boolean) : ParamValue
        data class Int(val value: Long) : ParamValue
        data class Float(val value: Double) : ParamValue
        data class IntSet(val values: LongArray) : ParamValue
        data class Array(val arr: FlatZincArray) : ParamValue
    }

    internal fun compileSolve(): SolveDirective = when (val s = model.solve) {
        is FznSolve.Satisfy -> SolveDirective.Satisfy

        is FznSolve.Minimize -> {
            val (name, kind) = resolveObjVar(s.obj)
            SolveDirective.Minimize(name, kind)
        }

        is FznSolve.Maximize -> {
            val (name, kind) = resolveObjVar(s.obj)
            SolveDirective.Maximize(name, kind)
        }
    }

    internal fun resolveObjVar(e: FznExpr): Pair<String, SolveDirective.ObjKind> {
        when (e) {
            is FznExpr.IntLit -> {
                val name = "__obj_const_${e.value}"
                val v = e.value
                if (name !in intVars) {
                    allocInt(name, v, v)
                }
                return name to SolveDirective.ObjKind.Int
            }

            is FznExpr.BoolLit -> {
                val name = "__obj_const_${e.value}"
                if (name !in boolVars) {
                    allocBool(name)
                    factors.add(
                        Clause(
                            intArrayOf(Lit.make(boolVars.getValue(name), e.value)),
                        ),
                    )
                }
                return name to SolveDirective.ObjKind.Bool
            }

            else -> {}
        }
        val name = (e as? FznExpr.Ident)?.name
            ?: failHere("solve objective must be a variable name")
        (params[name] as? ParamValue.Int)?.let { p ->
            val pinName = "__obj_const_$name"
            val v = p.value
            if (pinName !in intVars) {
                allocInt(pinName, v, v)
            }
            return pinName to SolveDirective.ObjKind.Int
        }
        (params[name] as? ParamValue.Bool)?.let { p ->
            val pinName = "__obj_const_$name"
            if (pinName !in boolVars) {
                allocBool(pinName)
                factors.add(
                    Clause(
                        intArrayOf(Lit.make(boolVars.getValue(pinName), p.value)),
                    ),
                )
            }
            return pinName to SolveDirective.ObjKind.Bool
        }
        return when (name) {
            in boolVars -> name to SolveDirective.ObjKind.Bool
            in floatVars -> name to SolveDirective.ObjKind.Float
            in intVars -> name to SolveDirective.ObjKind.Int
            else -> failHere("solve objective `$name` is not a declared variable")
        }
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

/** Parse and compile FlatZinc from an in-memory [String].
 *  The [forLocalSearch] compatibility hint retains source constraints for either value. */
fun parseFlatZinc(
    source: String,
    forLocalSearch: Boolean = false,
    unboundedIntLo: Long? = null,
    unboundedIntHi: Long? = null,
    exactFloats: Boolean = false,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): FlatZincProgram = parseFlatZinc(
    StringCharSource(source),
    forLocalSearch = forLocalSearch,
    unboundedIntLo = unboundedIntLo,
    unboundedIntHi = unboundedIntHi,
    exactFloats = exactFloats,
    settings = settings,
    semanticOverrides = semanticOverrides,
)

/** Parse and compile FlatZinc from a streamed [source] without holding the whole file or its token list.
 *  The [forLocalSearch] compatibility hint retains source constraints for either value. */
fun parseFlatZinc(
    source: CharSource,
    forLocalSearch: Boolean = false,
    unboundedIntLo: Long? = null,
    unboundedIntHi: Long? = null,
    exactFloats: Boolean = false,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): FlatZincProgram = parseFlatZincWithMetadata(
    source,
    forLocalSearch,
    unboundedIntLo,
    unboundedIntHi,
    exactFloats,
    settings,
    semanticOverrides,
)

internal fun parseFlatZincWithMetadata(
    source: CharSource,
    forLocalSearch: Boolean = false,
    unboundedIntLo: Long? = null,
    unboundedIntHi: Long? = null,
    exactFloats: Boolean = false,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): FlatZincProgram {
    val model = FlatZincParser(FlatZincLexer(CharReader(source))).parse()
    return FlatZincCompiler(
        model,
        forLocalSearch = forLocalSearch,
        unboundedIntLo = unboundedIntLo,
        unboundedIntHi = unboundedIntHi,
        exactFloats = exactFloats,
        settings = settings,
        semanticOverrides = semanticOverrides,
    ).compile()
}
