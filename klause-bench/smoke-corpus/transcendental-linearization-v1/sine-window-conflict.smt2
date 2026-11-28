; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status unsat)
(declare-const x Real)
(assert (<= (- (/ 1 8)) x))
(assert (<= x (/ 1 8)))
(assert (> (sin x) (+ x (/ 1 64))))
(check-sat)
