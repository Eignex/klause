package com.eignex.klause.localsearch

// Repeats [propose], which tells whether it emitted a move, up to [cap] moves and [stride] attempts for each of them.
internal inline fun attemptMoves(cap: Int, stride: Int, propose: () -> Boolean) {
    var emitted = 0
    var attempts = 0
    while (emitted < cap && attempts < cap * stride) {
        attempts++
        if (propose()) emitted++
    }
}
