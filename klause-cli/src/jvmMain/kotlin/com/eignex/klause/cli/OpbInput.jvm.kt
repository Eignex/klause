package com.eignex.klause.cli

import java.io.File

internal actual fun isRegularInputFile(path: String): Boolean = File(path).isFile
