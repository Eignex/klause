; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status unsat)
(declare-const x Real)
(declare-const y Real)
(assert (= (+ x y) 0))
(assert (< (cos (+ x y)) 1))
(check-sat)
