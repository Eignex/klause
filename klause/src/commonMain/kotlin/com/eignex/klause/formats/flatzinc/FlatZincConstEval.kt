package com.eignex.klause.formats.flatzinc

import com.eignex.klause.formats.flatzinc.FlatZincCompiler.ParamValue
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BigFraction

internal fun FlatZincCompiler.evaluateParam(name: String, e: FznExpr, type: FznType): ParamValue {
    if (e is FznExpr.ArrayLit || (e is FznExpr.Ident && e.name in arrays)) {
        failHere("scalar parameter `$name` cannot be initialized with an array")
    }
    return when (type) {
        FznType.Bool -> ParamValue.Bool(evalBoolConst(e))
        FznType.IntAny, is FznType.IntRange, is FznType.IntSet -> ParamValue.Int(intParameter(name, e))
        FznType.FloatAny, is FznType.FloatRange -> ParamValue.Float(evalFloatConst(e))
        is FznType.SetOfInt -> ParamValue.IntSet(resolveCompactSet(e))
        is FznType.Array -> failHere("expected scalar parameter `$name`")
    }
}

private fun FlatZincCompiler.intParameter(name: String, e: FznExpr): Long {
    if (e is FznExpr.BoolLit || (e is FznExpr.Ident && params[e.name] is ParamValue.Bool)) {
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
        FlatZincArray.Vars.ElementKind.Bool -> element == FznType.Bool
        FlatZincArray.Vars.ElementKind.Int -> element.isInteger()
        FlatZincArray.Vars.ElementKind.Float -> element.isFloat()
    }
}

private fun FznType.isInteger(): Boolean = this == FznType.IntAny || this is FznType.IntRange || this is FznType.IntSet

internal fun FznType.isFloat(): Boolean = this == FznType.FloatAny || this is FznType.FloatRange

internal fun FlatZincCompiler.compileParamArray(name: String, elem: FznType, lit: FznExpr.ArrayLit): FlatZincArray =
    when (elem) {
        FznType.Bool -> FlatZincArray.BoolParam(
            name,
            BooleanArray(lit.elements.size) { evalBoolConst(lit.elements[it]) },
        )

        is FznType.IntRange, is FznType.IntSet, FznType.IntAny -> {
            FlatZincArray.IntParam(
                name,
                LongArray(lit.elements.size) {
                    intParameter(name, lit.elements[it])
                },
            )
        }

        is FznType.FloatRange, FznType.FloatAny -> {
            FlatZincArray.FloatParam(
                name,
                DoubleArray(lit.elements.size) {
                    evalFloatConst(lit.elements[it])
                },
            )
        }

        is FznType.SetOfInt -> FlatZincArray.IntSetParam(
            name,
            lit.elements.map { resolveCompactSet(it) },
        )

        is FznType.Array -> unsupportedHere("nested arrays not supported")
    }

internal fun FlatZincCompiler.evalBoolConst(e: FznExpr): Boolean = when (e) {
    is FznExpr.BoolLit -> e.value

    is FznExpr.Ident -> when (val p = params[e.name]) {
        is ParamValue.Bool -> p.value
        null -> failHere("`${e.name}` is not a constant bool")
        else -> failHere("`${e.name}` is not a bool")
    }

    is FznExpr.ArrayAccess -> {
        val arr = arrays[e.name] as? FlatZincArray.BoolParam
            ?: failHere("`${e.name}` is not a bool parameter array")
        arr.values[arrayOffset(arr.values.size, e.index, e.name)]
    }

    else -> failHere("expected bool constant, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.evalIntConst(e: FznExpr): Long = when (e) {
    is FznExpr.IntLit -> e.value

    is FznExpr.BoolLit -> if (e.value) 1L else 0L

    is FznExpr.Ident -> when (val p = params[e.name]) {
        is ParamValue.Int -> p.value
        is ParamValue.Bool -> if (p.value) 1L else 0L
        null -> failHere("`${e.name}` is not a constant int")
        else -> failHere("`${e.name}` is not an int")
    }

    is FznExpr.ArrayAccess -> {
        val arr = arrays[e.name] as? FlatZincArray.IntParam
            ?: failHere("`${e.name}` is not an int parameter array")
        arr.values[arrayOffset(arr.values.size, e.index, e.name)]
    }

    else -> failHere("expected int constant, got ${e::class.simpleName}")
}

// 1-based index to 0-based offset, with a located diagnostic rather than an index crash.
internal fun FlatZincCompiler.arrayOffset(size: Int, index: Int, name: String): Int {
    if (index < 1 || index > size) failHere("array `$name` index $index out of bounds (1..$size)")
    return index - 1
}

internal fun FlatZincCompiler.evalIntConstOrNull(e: FznExpr): Long? = when (e) {
    is FznExpr.IntLit -> e.value

    is FznExpr.BoolLit -> if (e.value) 1L else 0L

    is FznExpr.Ident -> when (val p = params[e.name]) {
        is ParamValue.Int -> p.value
        is ParamValue.Bool -> if (p.value) 1L else 0L
        else -> null
    }

    is FznExpr.ArrayAccess -> (arrays[e.name] as? FlatZincArray.IntParam)?.values?.getOrNull(e.index - 1)

    else -> null
}

internal fun FlatZincCompiler.evalFloatConst(e: FznExpr): Double = when (e) {
    is FznExpr.FloatLit -> e.value

    is FznExpr.IntLit -> exactFloatInteger(e.value)

    is FznExpr.Ident -> when (val p = params[e.name]) {
        is ParamValue.Float -> p.value
        is ParamValue.Int -> exactFloatInteger(p.value)
        null -> failHere("`${e.name}` is not a constant float")
        else -> failHere("`${e.name}` is not a float")
    }

    is FznExpr.ArrayAccess -> {
        when (val arr = arrays[e.name]) {
            is FlatZincArray.FloatParam -> arr.values[arrayOffset(arr.values.size, e.index, e.name)]
            is FlatZincArray.IntParam -> exactFloatInteger(arr.values[arrayOffset(arr.values.size, e.index, e.name)])
            else -> failHere("`${e.name}` is not a numeric parameter array")
        }
    }

    else -> failHere("expected float constant, got ${e::class.simpleName}")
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

// Named arrays are source-owned. Tables, element factors and definition hints borrow the same read-only buffer.
internal fun FlatZincCompiler.evalIntConstArrayLong(e: FznExpr): LongArray = when (e) {
    is FznExpr.ArrayLit -> LongArray(e.elements.size) { evalIntConst(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.IntParam -> arr.values
        else -> failHere("`${e.name}` is not an int parameter array")
    }

    else -> failHere("expected int array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.tryEvalIntConstArray(e: FznExpr): IntArray? =
    tryIntConstants(e) { checkedIntConstant(it).toLong() }?.let { v -> IntArray(v.size) { v[it].toInt() } }

// For durations and rectangle sizes past 32-bit range, where the caller must tell a constant array from a
// variable one.
internal fun FlatZincCompiler.tryEvalIntConstArrayLong(e: FznExpr): LongArray? = tryIntConstants(e) { it }

private inline fun FlatZincCompiler.tryIntConstants(e: FznExpr, checked: (Long) -> Long): LongArray? = when (e) {
    is FznExpr.ArrayLit -> LongArray(e.elements.size) { i ->
        checked(evalIntConstOrNull(e.elements[i]) ?: return null)
    }

    is FznExpr.Ident -> (arrays[e.name] as? FlatZincArray.IntParam)?.values
        ?.let { v -> LongArray(v.size) { checked(v[it]) } }

    else -> null
}

internal fun FlatZincCompiler.evalFloatConstArray(e: FznExpr): DoubleArray = when (e) {
    is FznExpr.ArrayLit -> DoubleArray(e.elements.size) { evalFloatConst(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.FloatParam -> arr.values
        is FlatZincArray.IntParam -> DoubleArray(arr.values.size) { exactFloatInteger(arr.values[it]) }
        else -> failHere("`${e.name}` is not a float parameter array")
    }

    else -> failHere("expected float array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.evalBoolVarArray(e: FznExpr): IntArray = when (e) {
    is FznExpr.ArrayLit -> IntArray(e.elements.size) { resolveBoolLit(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.BoolParam -> IntArray(arr.values.size) { resolveBoolLit(FznExpr.BoolLit(arr.values[it])) }

        is FlatZincArray.Vars -> {
            if (arr.elementKind != FlatZincArray.Vars.ElementKind.Bool) {
                failHere("`${e.name}` is not a bool var array")
            }
            IntArray(arr.varIds.size) { Lit.make(arr.varIds[it], true) }
        }

        else -> failHere("`${e.name}` is not a bool var array")
    }

    else -> failHere("expected bool var array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.evalBoolConstArray(e: FznExpr): LongArray = when (e) {
    is FznExpr.ArrayLit -> LongArray(e.elements.size) { if (evalBoolConst(e.elements[it])) 1L else 0L }

    is FznExpr.Ident -> {
        val values = (arrays[e.name] as? FlatZincArray.BoolParam)?.values
            ?: failHere("`${e.name}` is not a bool parameter array")
        booleanArrayValues.getOrPut(values) { LongArray(values.size) { if (values[it]) 1L else 0L } }
    }

    else -> failHere("expected bool const array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.evalIntVarArray(e: FznExpr): IntArray = when (e) {
    is FznExpr.ArrayLit -> IntArray(e.elements.size) { resolveIntVar(e.elements[it]) }

    is FznExpr.Ident -> when (val arr = arrays[e.name]) {
        is FlatZincArray.Vars -> {
            if (arr.elementKind != FlatZincArray.Vars.ElementKind.Int) {
                failHere("`${e.name}` is not an int var array")
            }
            arr.varIds.copyOf()
        }

        // A par array in a var-array position becomes fixed singleton vars so the global sees uniform ids.
        is FlatZincArray.IntParam -> IntArray(arr.values.size) { constInt(arr.values[it]) }

        else -> failHere("`${e.name}` is not an int var array")
    }

    else -> failHere("expected int var array, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.resolveBoolLit(e: FznExpr): Int = when (e) {
    is FznExpr.Ident -> {
        val id = boolVars[e.name]
            ?: (params[e.name] as? ParamValue.Bool)?.let { p -> constBool(p.value) }
            ?: failHere("undefined bool var `${e.name}`")
        Lit.make(id, true)
    }

    is FznExpr.BoolLit -> Lit.make(constBool(e.value), true)

    is FznExpr.ArrayAccess -> when (val arr = arrays[e.name]) {
        is FlatZincArray.Vars -> {
            if (arr.elementKind != FlatZincArray.Vars.ElementKind.Bool) {
                failHere("`${e.name}` is not a bool var array")
            }
            Lit.make(arr.varIds[arrayOffset(arr.varIds.size, e.index, e.name)], true)
        }

        is FlatZincArray.BoolParam -> {
            val v = arr.values[arrayOffset(arr.values.size, e.index, e.name)]
            Lit.make(constBool(v), true)
        }

        else -> failHere("`${e.name}` is not a bool array")
    }

    else -> failHere("expected bool var or literal, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.resolveIntVar(e: FznExpr): Int = when (e) {
    is FznExpr.Ident -> intVars[e.name] ?: (params[e.name] as? ParamValue.Int)?.let { p ->
        constInt(p.value)
    } ?: failHere("undefined int var `${e.name}`")

    is FznExpr.IntLit -> constInt(e.value)

    is FznExpr.ArrayAccess -> when (val arr = arrays[e.name]) {
        is FlatZincArray.Vars -> {
            if (arr.elementKind != FlatZincArray.Vars.ElementKind.Int) {
                failHere("`${e.name}` is not an int var array")
            }
            arr.varIds[arrayOffset(arr.varIds.size, e.index, e.name)]
        }

        is FlatZincArray.IntParam -> {
            val v = arr.values[arrayOffset(arr.values.size, e.index, e.name)]
            constInt(v)
        }
        else -> failHere("`${e.name}` is not an int array")
    }

    else -> failHere("expected int var, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.resolveVarRef(e: FznExpr, declaredElement: FznType): Int = when (declaredElement) {
    FznType.Bool -> {
        val lit = resolveBoolLit(e)
        Lit.variable(lit)
    }

    is FznType.IntRange, is FznType.IntSet -> resolveIntVar(e).also { restrictIntDomain(it, declaredElement) }

    FznType.IntAny -> resolveIntVar(e)

    is FznType.FloatRange, FznType.FloatAny -> resolveFloatElement(e).varId

    is FznType.SetOfInt -> unsupportedHere("set-of-int element refs not supported")

    is FznType.Array -> unsupportedHere("nested arrays not supported")
}

internal fun FlatZincCompiler.exactFloatInteger(value: Long): Double =
    BigFraction.ofLong(value).toDoubleExactOrNull()
        ?: unsupportedHere("Integer literal in float arithmetic is not exactly representable in binary64")
