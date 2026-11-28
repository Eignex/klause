; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status unsat)
(declare-const active Bool)
(declare-const x Real)
(assert active)
(assert (ite active (> (log x) (- x 1)) true))
(check-sat)
