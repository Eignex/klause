; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status unsat)
(declare-const i Int)
(assert (< 0 i))
(assert (< i 1))
(assert (> (exp (to_real i)) 0))
(check-sat)
