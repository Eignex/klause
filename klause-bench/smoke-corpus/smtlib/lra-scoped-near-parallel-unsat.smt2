; Self-authored real refutation case with nearly parallel rows.
(set-logic QF_LRA)
(set-info :status unsat)
(declare-const x Real)
(declare-const y Real)
(assert (<= (+ x y) 0.0))
(assert (>= (+ x (* 1.000000000000000001 y)) 1.0))
(assert (or (<= y 100000000000000000.0) (>= x (- 500000000000000000.0))))
(check-sat)
