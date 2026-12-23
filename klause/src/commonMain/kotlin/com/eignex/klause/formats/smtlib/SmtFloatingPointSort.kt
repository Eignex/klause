package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.RoundingModeValue

internal fun smtFloatingPointAtomSort(name: String): SmtSort? = when (name) {
    "RoundingMode" -> SmtSort.RoundingMode
    "Float16" -> SmtSort.FloatingPoint(5, 11)
    "Float32" -> SmtSort.FloatingPoint(8, 24)
    "Float64" -> SmtSort.FloatingPoint(11, 53)
    "Float128" -> SmtSort.FloatingPoint(15, 113)
    else -> null
}

internal fun smtFloatingPointIndexedSort(node: SExpr.SList): SmtSort.FloatingPoint? {
    if (node.items.size != 4) return null
    if ((node.items[0] as? SExpr.Atom)?.text != "_") return null
    if (node.polynomialAtom(1) != "FloatingPoint") return null
    val eb = parseFpFormatParam(node.items[2], "exponent") ?: return null
    val sb = parseFpFormatParam(node.items[3], "significand") ?: return null
    if (eb.toLong() + sb.toLong() > Int.MAX_VALUE.toLong()) {
        throw PolynomialSourceRepresentationDeclined("floating-point width exceeds representable size")
    }
    return SmtSort.FloatingPoint(eb, sb)
}

internal fun smtFloatingPointLiteralSort(name: String): SmtSort? =
    if (RoundingModeValue.fromName(name) != null) SmtSort.RoundingMode else null

internal fun smtFloatingPointBuiltinSort(head: SExpr, arguments: List<SmtSort>): SmtSort? = when (head) {
    is SExpr.Atom -> smtFloatingPointOperatorSort(polynomialSymbol(head.text), arguments)
    is SExpr.SList -> smtIndexedFloatingPointSort(head, arguments)
}

internal fun smtFloatingPointOperatorSort(operator: String, arguments: List<SmtSort>): SmtSort? {
    if (RoundingModeValue.fromName(operator) != null) {
        return if (arguments.isEmpty()) SmtSort.RoundingMode else null
    }
    if (operator == "fp") {
        if (arguments.size != 3) return null
        val sign = arguments[0] as? SmtSort.BitVector ?: return null
        val exp = arguments[1] as? SmtSort.BitVector ?: return null
        val sig = arguments[2] as? SmtSort.BitVector ?: return null
        if (sign.width != 1 || exp.width < 2 || sig.width < 1) return null
        if (exp.width.toLong() + sig.width.toLong() + 1L > Int.MAX_VALUE.toLong()) {
            throw PolynomialSourceRepresentationDeclined("floating-point width exceeds representable size")
        }
        return SmtSort.FloatingPoint(exp.width, sig.width + 1)
    }
    return when (operator) {
        "fp.abs", "fp.neg" -> (arguments.singleOrNull() as? SmtSort.FloatingPoint)
        "fp.rem", "fp.min", "fp.max" -> {
            val first = arguments.firstOrNull() as? SmtSort.FloatingPoint ?: return null
            if (arguments.size == 2 && arguments[1] == first) first else null
        }
        "fp.sqrt", "fp.roundToIntegral" -> {
            if (arguments.size == 2 && arguments[0] == SmtSort.RoundingMode) {
                arguments[1] as? SmtSort.FloatingPoint
            } else null
        }
        "fp.add", "fp.sub", "fp.mul", "fp.div" -> {
            if (arguments.size == 3 && arguments[0] == SmtSort.RoundingMode) {
                val fp = arguments[1] as? SmtSort.FloatingPoint ?: return null
                if (arguments[2] == fp) fp else null
            } else null
        }
        "fp.fma" -> {
            if (arguments.size == 4 && arguments[0] == SmtSort.RoundingMode) {
                val fp = arguments[1] as? SmtSort.FloatingPoint ?: return null
                if (arguments[2] == fp && arguments[3] == fp) fp else null
            } else null
        }
        "fp.leq", "fp.lt", "fp.geq", "fp.gt", "fp.eq" -> {
            val first = arguments.firstOrNull() as? SmtSort.FloatingPoint ?: return null
            if (arguments.size >= 2 && arguments.all { it == first }) SmtSort.Bool else null
        }
        "fp.isNormal", "fp.isSubnormal", "fp.isZero", "fp.isInfinite", "fp.isNaN",
        "fp.isNegative", "fp.isPositive" -> {
            if (arguments.singleOrNull() is SmtSort.FloatingPoint) SmtSort.Bool else null
        }
        "fp.to_real" -> {
            if (arguments.singleOrNull() is SmtSort.FloatingPoint) SmtSort.Real else null
        }
        else -> null
    }
}

internal fun smtIndexedFloatingPointSort(indexed: SExpr.SList, arguments: List<SmtSort>): SmtSort? {
    if ((indexed.items.firstOrNull() as? SExpr.Atom)?.text != "_") return null
    val operator = (indexed.items.getOrNull(1) as? SExpr.Atom)?.text?.let(::polynomialSymbol) ?: return null
    return when (operator) {
        "+zero", "-zero", "+oo", "-oo", "NaN" -> {
            if (arguments.isNotEmpty() || indexed.items.size != 4) return null
            val eb = parseFpFormatParam(indexed.items[2], "exponent") ?: return null
            val sb = parseFpFormatParam(indexed.items[3], "significand") ?: return null
            SmtSort.FloatingPoint(eb, sb)
        }
        "to_fp" -> {
            if (indexed.items.size != 4) return null
            val eb = parseFpFormatParam(indexed.items[2], "exponent") ?: return null
            val sb = parseFpFormatParam(indexed.items[3], "significand") ?: return null
            val target = SmtSort.FloatingPoint(eb, sb)
            when (arguments.size) {
                1 -> {
                    val bv = arguments[0] as? SmtSort.BitVector ?: return null
                    if (bv.width.toLong() == eb.toLong() + sb.toLong()) target else null
                }
                2 -> {
                    if (arguments[0] != SmtSort.RoundingMode) return null
                    when (arguments[1]) {
                        is SmtSort.FloatingPoint, SmtSort.Real, SmtSort.Int, is SmtSort.BitVector -> target
                        else -> null
                    }
                }
                else -> null
            }
        }
        "to_fp_unsigned" -> {
            if (indexed.items.size != 4 || arguments.size != 2) return null
            if (arguments[0] != SmtSort.RoundingMode || arguments[1] !is SmtSort.BitVector) return null
            val eb = parseFpFormatParam(indexed.items[2], "exponent") ?: return null
            val sb = parseFpFormatParam(indexed.items[3], "significand") ?: return null
            SmtSort.FloatingPoint(eb, sb)
        }
        "fp.to_ubv", "fp.to_sbv" -> {
            if (indexed.items.size != 3 || arguments.size != 2) return null
            if (arguments[0] != SmtSort.RoundingMode || arguments[1] !is SmtSort.FloatingPoint) return null
            val widthText = (indexed.items[2] as? SExpr.Atom)?.text ?: return null
            if (widthText.isEmpty() || widthText.any { it !in '0'..'9' } || widthText.all { it == '0' }) return null
            val width = widthText.toIntOrNull()
                ?: throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
            SmtSort.BitVector(width)
        }
        else -> null
    }
}

internal fun smtFloatingPointCardinality(eb: Int, sb: Int, cap: Int): Int {
    // Exact cardinality = 2^(eb + sb) - 2^sb + 3.
    val total = eb.toLong() + sb.toLong()
    if (total >= 31L) return cap
    val card = (1L shl total.toInt()) - (1L shl sb) + 3L
    return minOf(card, cap.toLong()).toInt()
}

private fun parseFpFormatParam(expr: SExpr, label: String): Int? {
    val text = (expr as? SExpr.Atom)?.text ?: return null
    if (text.isEmpty() || text.any { it !in '0'..'9' }) return null
    val value = text.toIntOrNull()
        ?: throw PolynomialSourceRepresentationDeclined("floating-point $label width exceeds representable size")
    return if (value > 1) value else null
}
