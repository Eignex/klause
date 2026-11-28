; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status sat)
(declare-const x Real)
(assert (= (exp x) 2))
(check-sat)
