package com.eignex.klause.factor.symmetry

// Every tuning constant of symmetry propagation, gathered so cache and dynamic-orbit bounds stay readable together.

// Int-word budget for cached stabilizer orbits and transversals per search state; levels exceeding the cap skip
// transversal retention and fall back to static orbits without affecting soundness.
internal const val SYMMETRY_MAX_CACHED_ORBIT_WORDS: Int = 65_536

// Maximum coset representatives carried across equal-value prefix positions during dynamic orbital fixing; extra
// coset branches are dropped, trading deeper orbital tightenings for bounded per-node cost.
internal const val SYMMETRY_MAX_DYNAMIC_ORBIT_COSETS: Int = 64
