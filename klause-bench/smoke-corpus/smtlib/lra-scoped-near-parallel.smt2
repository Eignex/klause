; Self-authored real feasibility case with nearly parallel rows.
(set-logic QF_LRA)
(set-info :status sat)
(declare-const x Real)
(declare-const y Real)
(assert (<= (+ x y) 0.0))
(assert (>= (+ x (* 1.000000000000000001 y)) 1.0))
(assert (or (<= y 100000000000000000.0) (>= y 2000000000000000000.0)))
(check-sat)
