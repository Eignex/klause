@file:OptIn(kotlinx.cinterop.ExperimentalForeignApi::class)

package com.eignex.klause.cli.mode

import kotlinx.cinterop.alloc
import kotlinx.cinterop.memScoped
import kotlinx.cinterop.ptr
import platform.posix.S_IFMT
import platform.posix.S_IFREG
import platform.posix.stat

internal actual fun isRegularInputFile(path: String): Boolean = memScoped {
    val info = alloc<stat>()
    stat(path, info.ptr) == 0 && (info.st_mode.toInt() and S_IFMT) == S_IFREG
}
