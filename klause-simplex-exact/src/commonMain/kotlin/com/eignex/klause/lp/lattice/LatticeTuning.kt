package com.eignex.klause.lp.lattice

// Every tuning constant of the lattice reductions, in one place so that each can be read against the others.

// Work units per big-integer entry an elimination step touches, relative to one simplex operation.
import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
const val LATTICE_WORK_WEIGHT: Long = 1500L

// Terms accumulated between work accounting charges and cancellation polls in Bareiss echelon elimination.
internal const val SUPPORT_WORK_CHUNK: Long = 64L
