@file:OptIn(kotlinx.cinterop.ExperimentalForeignApi::class)

package com.eignex.util.io

import platform.posix.stat

internal actual fun posixFileMode(info: stat): Int = info.st_mode.toInt()
