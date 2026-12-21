package com.eignex.util.linalg

internal fun requireNonNegativeShape(rows: Int, cols: Int) {
    require(rows >= 0 && cols >= 0) { "negative shape: ${rows}x$cols" }
}

internal fun requireInBounds(index: Int, size: Int) {
    if (index !in 0 until size) throw IndexOutOfBoundsException("index $index outside [0,$size)")
}

internal fun requireInBounds(row: Int, col: Int, rows: Int, cols: Int) {
    if (row !in 0 until rows || col !in 0 until cols) {
        throw IndexOutOfBoundsException("($row,$col) outside ${rows}x$cols")
    }
}

internal fun requireViewBounds(bufferSize: Int, offset: Int, size: Int, stride: Int, what: String) {
    require(size >= 0) { "negative $what size: $size" }
    require(stride != 0) { "$what stride must be nonzero" }
    require(offset >= 0 && offset <= bufferSize) { "$what offset $offset outside [0,$bufferSize]" }
    if (size > 0) {
        require(offset < bufferSize) { "$what offset $offset outside [0,$bufferSize)" }
        val last = offset.toLong() + (size - 1).toLong() * stride.toLong()
        require(last in 0L until bufferSize.toLong()) {
            "$what extent [$offset..$last] outside [0,$bufferSize)"
        }
    }
}
