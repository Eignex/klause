; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status unsat)
(declare-const x Real)
(assert (< (exp x) (+ x 1)))
(check-sat)
