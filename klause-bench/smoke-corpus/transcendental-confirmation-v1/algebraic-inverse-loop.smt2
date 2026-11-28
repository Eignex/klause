; SPDX-License-Identifier: Apache-2.0
(set-logic ALL)
(set-info :status sat)
(declare-const scale Real)
(declare-const use-exact-scale Bool)
(assert use-exact-scale)
(assert (ite use-exact-scale
  (and (> scale 0) (= (* scale scale scale) 2) (= (log (exp scale)) scale))
  false))
(check-sat)
