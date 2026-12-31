package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

// Cooperatively yield the current worker thread while waiting for stealable tree work.
@InternalKlauseApi
expect fun yieldWorker()
