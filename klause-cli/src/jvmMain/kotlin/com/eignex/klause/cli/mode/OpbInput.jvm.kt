package com.eignex.klause.cli.mode

import java.io.File

internal actual fun isRegularInputFile(path: String): Boolean = File(path).isFile
