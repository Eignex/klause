; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status sat)
(declare-const x Real)
(assert (<= 1 x))
(assert (<= x 2))
(assert (> (sin x) (/ 1 2)))
(assert (< (cos x) 0))
(check-sat)
