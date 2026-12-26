package com.eignex.klause.util

// Cooperatively yield the current worker thread while waiting for stealable tree work.
internal expect fun yieldWorker()
