package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi

// Fraction of a solve's limits a leading SMT session step may consume before yielding to peer portfolio arms.
@InternalKlauseApi
const val LEADING_SEARCH_SHARE: Double = 0.1
