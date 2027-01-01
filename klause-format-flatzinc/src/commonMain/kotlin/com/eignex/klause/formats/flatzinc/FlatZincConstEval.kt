package com.eignex.klause.formats.flatzinc

import com.eignex.klause.formats.flatzinc.FlatZincArray.Vars.ElementKind
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BigFraction

internal fun FlatZincCompiler.parameter(e: FznExpr): FznParam? =
    if (e is FznExpr.Ident) params[e.name] else e as? FznParam

internal fun FlatZincCompiler.evaluateParam(name: String, e: FznExpr, type: FznType): FznParam {
    if (e is FznExpr.ArrayLit || (e is FznExpr.Ident && e.name in arrays)) {
        failHere("scalar parameter `$name` cannot be initialized with an array")
    }
    return when (type) {
        FznType.Bool -> FznExpr.BoolLit(evalBoolConst(e))
        FznType.IntAny, is FznType.IntRange, is FznType.IntSet -> FznExpr.IntLit(intParameter(name, e))
        FznType.FloatAny, is FznType.FloatRange -> FznExpr.FloatLit(evalFloatConst(e))
        is FznType.SetOfInt -> FznParam.IntSet(resolveCompactSet(e))
        is FznType.Array -> failHere("expected scalar parameter `$name`")
    }
}

private fun FlatZincCompiler.intParameter(name: String, e: FznExpr): Long {
    if (parameter(e) is FznExpr.BoolLit) {
        failHere("integer parameter `$name` cannot contain a Boolean")
    }
    return evalIntConst(e)
}

internal fun FlatZincCompiler.arrayInitializer(
    name: String,
    type: FznType.Array,
    value: FznExpr?,
    isVar: Boolean,
): FznExpr.ArrayLit? {
    if (type.element is FznType.SetOfInt && !type.element.element.isInteger()) {
        failHere("array `$name` requires integer set elements")
    }
    val elements = when (value) {
        null -> return null
        is FznExpr.ArrayLit -> value.elements
        is FznExpr.Ident -> {
            val source = arrays[value.name] ?: failHere("array `$name`: unknown array `${value.name}`")
            if (!source.accepts(type.element, isVar)) {
                failHere("array `$name`: incompatible initializer `${value.name}`")
            }
            // Resolve aliases through the element path so narrower domains restrict the original columns.
            object : AbstractList<FznExpr>() {
                override val size = source.length
                override fun get(index: Int): FznExpr = FznExpr.ArrayAccess(value.name, index + 1)
            }
        }
        else -> failHere("array `$name`: expected an array initializer")
    }
    if (elements.size != type.length) {
        failHere("array `$name`: initializer length ${elements.size} != declared ${type.length}")
    }
    return FznExpr.ArrayLit(elements)
}

// Empty aliases have no element references on which to detect a type mismatch.
private fun FlatZincArray.accepts(element: FznType, isVar: Boolean): Boolean = when (this) {
    is FlatZincArray.BoolParam -> element == FznType.Bool
    is FlatZincArray.IntParam -> element.isInteger() || element.isFloat()
    is FlatZincArray.FloatParam -> element.isFloat()
    is FlatZincArray.IntSetParam -> element is FznType.SetOfInt
    is FlatZincArray.SetVars -> isVar && element is FznType.SetOfInt
    is FlatZincArray.Vars -> isVar && when (elementKind) {
        ElementKind.Bool -> element == FznType.Bool
        ElementKind.Int -> element.isInteger()
        ElementKind.Float -> element.isFloat()
    }
}

private fun FznType.isInteger(): Boolean = this == FznType.IntAny || this is FznType.IntRange || this is FznType.IntSet

internal fun FznType.isFloat(): Boolean = this == FznType.FloatAny || this is FznType.FloatRange

internal fun FlatZincCompiler.compileParamArray(name: String, elem: FznType, lit: FznExpr.ArrayLit): FlatZincArray {
    val items = lit.elements
    return when (elem) {
        FznType.Bool -> FlatZincArray.BoolParam(name, BooleanArray(items.size) { evalBoolConst(items[it]) })
        is FznType.IntRange, is FznType.IntSet, FznType.IntAny ->
            FlatZincArray.IntParam(name, LongArray(items.size) { intParameter(name, items[it]) })
        is FznType.FloatRange, FznType.FloatAny ->
            FlatZincArray.FloatParam(name, DoubleArray(items.size) { evalFloatConst(items[it]) })
        is FznType.SetOfInt -> FlatZincArray.IntSetParam(name, items.map(::resolveCompactSet))
        is FznType.Array -> unsupportedHere("nested arrays not supported")
    }
}

internal fun FlatZincCompiler.arrayOffset(e: FznExpr.ArrayAccess, array: FlatZincArray): Int {
    if (e.index !in 1..array.length) failHere("array `${e.name}` index ${e.index} out of bounds (1..${array.length})")
    return e.index - 1
}

internal fun FlatZincCompiler.invalidValue(e: FznExpr, expected: String): Nothing {
    val actual = when (e) {
        is FznExpr.Ident -> "`${e.name}`"
        is FznExpr.ArrayAccess -> "`${e.name}[${e.index}]`"
        else -> e::class.simpleName
    }
    failHere("expected $expected, got $actual")
}

private inline fun FlatZincCompiler.boolConstant(e: FznExpr, missing: () -> Nothing): Boolean {
    if (e !is FznExpr.ArrayAccess) return (parameter(e) as? FznExpr.BoolLit)?.value ?: missing()
    val array = arrays[e.name] as? FlatZincArray.BoolParam ?: missing()
    return array.values[arrayOffset(e, array)]
}

internal fun FlatZincCompiler.evalBoolConst(e: FznExpr): Boolean =
    boolConstant(e) { invalidValue(e, "a bool constant") }

private inline fun FlatZincCompiler.intConstant(
    e: FznExpr,
    allowBoolean: Boolean = true,
    checkedIndex: Boolean = true,
    missing: () -> Nothing,
): Long {
    if (e is FznExpr.ArrayAccess) {
        val array = arrays[e.name] as? FlatZincArray.IntParam ?: missing()
        if (checkedIndex) return array.values[arrayOffset(e, array)]
        return array.values.getOrNull(e.index - 1) ?: missing()
    }
    return when (val value = parameter(e)) {
        is FznExpr.IntLit -> value.value
        is FznExpr.BoolLit -> if (!allowBoolean) missing() else if (value.value) 1L else 0L
        else -> missing()
    }
}

internal fun FlatZincCompiler.evalIntConst(e: FznExpr): Long =
    intConstant(e) { invalidValue(e, "an int constant") }

internal fun FlatZincCompiler.evalIntConstOrNull(e: FznExpr): Long? =
    intConstant(e, checkedIndex = false) { return null }

// Membership requires an integer even where a linear expression accepts a Boolean coefficient.
internal fun FlatZincCompiler.resolveIntConstOrNull(e: FznExpr): Long? =
    intConstant(e, allowBoolean = false) { return null }

private inline fun FlatZincCompiler.floatConstant(e: FznExpr, missing: () -> Nothing): Double {
    if (e is FznExpr.ArrayAccess) {
        return when (val a = arrays[e.name]) {
            is FlatZincArray.FloatParam -> a.values[arrayOffset(e, a)]
            is FlatZincArray.IntParam -> exactFloatInteger(a.values[arrayOffset(e, a)])
            else -> missing()
        }
    }
    return when (val value = parameter(e)) {
        is FznExpr.FloatLit -> value.value
        is FznExpr.IntLit -> exactFloatInteger(value.value)
        else -> missing()
    }
}

internal fun FlatZincCompiler.evalFloatConst(e: FznExpr): Double =
    floatConstant(e) { invalidValue(e, "a float constant") }

internal fun FlatZincCompiler.resolveFloatVarOrConst(e: FznExpr): FloatRef {
    if (e is FznExpr.Ident) floatVars[e.name]?.let { return FloatRef.Var(it) }
    if (e is FznExpr.ArrayAccess) {
        val array = arrays[e.name]
        if (array is FlatZincArray.Vars) {
            val coordinates = array.floatCoordinates ?: failHere("`${e.name}` is not a float var array")
            return FloatRef.Var(coordinates[arrayOffset(e, array)])
        }
    }
    return FloatRef.Const(floatConstant(e) { invalidValue(e, "a float var or float constant") })
}

// Hints ignore unknown references and invalid indices. Constraints require a located error and
// may instead materialize a constant as a singleton column.
private inline fun FlatZincCompiler.discreteId(
    e: FznExpr,
    kind: ElementKind,
    strict: Boolean,
    missing: () -> Int,
): Int = when (e) {
    is FznExpr.Ident -> (if (kind == ElementKind.Bool) boolVars else intVars)[e.name] ?: missing()
    is FznExpr.ArrayAccess -> {
        val array = arrays[e.name] as? FlatZincArray.Vars
        when {
            array == null -> missing()
            strict && array.elementKind != kind -> invalidValue(e, "${kind.name.lowercase()} variable")
            strict -> array.varIds[arrayOffset(e, array)]
            array.elementKind == kind && e.index in 1..array.length -> array.varIds[e.index - 1]
            else -> missing()
        }
    }
    else -> missing()
}

internal fun FlatZincCompiler.declaredId(e: FznExpr, kind: ElementKind): Int? =
    discreteId(e, kind, strict = false) { return null }

internal fun FlatZincCompiler.resolveBoolLit(e: FznExpr): Int {
    val id = discreteId(e, ElementKind.Bool, strict = true) {
        constBool(boolConstant(e) { invalidValue(e, "a bool var or literal") })
    }
    return Lit.make(id, true)
}

internal fun FlatZincCompiler.resolveIntVar(e: FznExpr): Int =
    discreteId(e, ElementKind.Int, strict = true) {
        constInt(intConstant(e, allowBoolean = false) { invalidValue(e, "an int var") })
    }

internal fun FlatZincCompiler.checkedIntConstant(value: Long): Int {
    if (value !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) {
        unsupportedHere("integer parameter $value must fit in 32-bit integers")
    }
    return value.toInt()
}

internal fun FlatZincCompiler.evalIntConstArray(e: FznExpr): IntArray {
    val values = evalIntConstArrayLong(e)
    return IntArray(values.size) { checkedIntConstant(values[it]) }
}

internal inline fun <T : Any> FlatZincCompiler.arrayArgument(
    e: FznExpr,
    expected: String,
    literal: (List<FznExpr>) -> T,
    named: (FlatZincArray) -> T?,
): T = when (e) {
    is FznExpr.ArrayLit -> literal(e.elements)
    is FznExpr.Ident -> arrays[e.name]?.let(named) ?: invalidValue(e, expected)
    else -> invalidValue(e, expected)
}

// Tables, element factors and definition hints borrow the same read-only buffer.
internal fun FlatZincCompiler.evalIntConstArrayLong(e: FznExpr): LongArray =
    arrayArgument(e, "an int parameter array", { items ->
        LongArray(items.size) { evalIntConst(items[it]) }
    }) { (it as? FlatZincArray.IntParam)?.values }

internal fun FlatZincCompiler.tryEvalIntConstArray(e: FznExpr): IntArray? = when (e) {
    is FznExpr.ArrayLit -> IntArray(e.elements.size) {
        checkedIntConstant(evalIntConstOrNull(e.elements[it]) ?: return null)
    }
    is FznExpr.Ident -> (arrays[e.name] as? FlatZincArray.IntParam)?.values?.let { values ->
        IntArray(values.size) { checkedIntConstant(values[it]) }
    }
    else -> null
}

internal fun FlatZincCompiler.tryEvalIntConstArrayLong(e: FznExpr): LongArray? = when (e) {
    is FznExpr.ArrayLit -> LongArray(e.elements.size) { evalIntConstOrNull(e.elements[it]) ?: return null }
    is FznExpr.Ident -> (arrays[e.name] as? FlatZincArray.IntParam)?.values?.copyOf()
    else -> null
}

internal fun FlatZincCompiler.evalFloatConstArray(e: FznExpr): DoubleArray =
    arrayArgument(e, "a float parameter array", { items ->
        DoubleArray(items.size) { evalFloatConst(items[it]) }
    }) { array ->
        when (array) {
            is FlatZincArray.FloatParam -> array.values
            is FlatZincArray.IntParam -> DoubleArray(array.length) { exactFloatInteger(array.values[it]) }
            else -> null
        }
    }

internal fun FlatZincCompiler.evalBoolConstArray(e: FznExpr): LongArray =
    arrayArgument(e, "a bool parameter array", { items ->
        LongArray(items.size) { if (evalBoolConst(items[it])) 1L else 0L }
    }) { array ->
        val values = (array as? FlatZincArray.BoolParam)?.values ?: return@arrayArgument null
        booleanArrayValues.getOrPut(values) { LongArray(values.size) { if (values[it]) 1L else 0L } }
    }

internal fun FlatZincCompiler.evalBoolVarArray(e: FznExpr): IntArray =
    arrayArgument(e, "a bool var array", { items ->
        IntArray(items.size) { resolveBoolLit(items[it]) }
    }) { array ->
        when (array) {
            is FlatZincArray.BoolParam -> IntArray(array.length) { Lit.make(constBool(array.values[it]), true) }
            is FlatZincArray.Vars if array.elementKind == ElementKind.Bool ->
                IntArray(array.length) { Lit.make(array.varIds[it], true) }
            else -> null
        }
    }

internal fun FlatZincCompiler.evalIntVarArray(e: FznExpr): IntArray =
    arrayArgument(e, "an int var array", { items ->
        IntArray(items.size) { resolveIntVar(items[it]) }
    }) { array ->
        when (array) {
            is FlatZincArray.Vars if array.elementKind == ElementKind.Int -> array.varIds.copyOf()
            is FlatZincArray.IntParam -> IntArray(array.length) { constInt(array.values[it]) }
            else -> null
        }
    }

internal fun FlatZincCompiler.exactFloatInteger(value: Long): Double =
    BigFraction.ofLong(value).toDoubleExactOrNull()
        ?: unsupportedHere("Integer literal in float arithmetic is not exactly representable in binary64")
