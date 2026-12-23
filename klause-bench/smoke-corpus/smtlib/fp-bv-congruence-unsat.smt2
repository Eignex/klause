(set-logic QF_BVFP)
(assert (= ((_ fp.to_ubv 4) RNE (_ NaN 2 3)) #b0001))
(assert (= ((_ fp.to_ubv 4) RNE (fp #b1 #b11 #b01)) #b0010))
(check-sat)
