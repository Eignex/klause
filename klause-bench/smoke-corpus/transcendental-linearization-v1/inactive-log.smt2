; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status sat)
(declare-const active Bool)
(declare-const x Real)
(assert (not active))
(assert (= x 0))
(assert (= (ite active (log x) (cos x)) 1))
(check-sat)
