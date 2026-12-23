package com.eignex.klause.localsearch.schedule

import com.eignex.klause.localsearch.RestartPolicy

/**
 * The `schedule` axis of a local-search recipe; a `null` member omits that axis.
 *
 *  - [temperature] — the annealing [Schedule].
 *  - [weights] — the violation-[WeightSchedule].
 *  - [noise] — the diversification-[NoiseSchedule].
 *  - [restart] — the restart and perturbation cadence, which the engine pulls by step count.
 */
data class ScheduleBundle(
    val temperature: Schedule? = null,
    val weights: WeightSchedule? = null,
    val noise: NoiseSchedule? = null,
    val restart: RestartPolicy? = null,
)
