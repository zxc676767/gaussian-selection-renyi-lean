import Wr9Data

namespace Selection
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem wr9_elim_10 :
    wr9Check (wr9Mul wr9A1 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der []) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P10))))) (wr9Scale 0 (wr9Mul [0,1] wr9P10))))
      (wr9Add (wr9Mul wr9Q10 wr9P10) (wr9Add (wr9Mul wr9Q11 [])
        (wr9Mul wr9C1 wr9P20))) = true := by decide +kernel

theorem wr9_elim_11 :
    wr9Check (wr9Mul wr9A1 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P10) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P11))))) (wr9Scale 2 (wr9Mul [0,1] wr9P11))))
      (wr9Add (wr9Mul wr9Q10 wr9P11) (wr9Add (wr9Mul wr9Q11 wr9P10)
        (wr9Mul wr9C1 wr9P21))) = true := by decide +kernel

theorem wr9_elim_12 :
    wr9Check (wr9Mul wr9A1 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P11) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P12))))) (wr9Scale 4 (wr9Mul [0,1] wr9P12))))
      (wr9Add (wr9Mul wr9Q10 wr9P12) (wr9Add (wr9Mul wr9Q11 wr9P11)
        (wr9Mul wr9C1 []))) = true := by decide +kernel

theorem wr9_elim_13 :
    wr9Check (wr9Mul wr9A1 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P12) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der []))))) (wr9Scale 6 (wr9Mul [0,1] []))))
      (wr9Add (wr9Mul wr9Q10 []) (wr9Add (wr9Mul wr9Q11 wr9P12)
        (wr9Mul wr9C1 []))) = true := by decide +kernel

theorem wr9_algebra_1 (L v : ℝ) :
    wr9 v wr9A1*((1-v)*(L-v)*(wr9 v (wr9Der wr9P10)*L^0 + wr9 v (wr9Der wr9P11)*L^1 + wr9 v (wr9Der wr9P12)*L^2) + 2*L*v*(1*wr9 v wr9P11*L^0 + 2*wr9 v wr9P12*L^1)) =
    (wr9 v wr9Q10 + wr9 v wr9Q11*L)*(wr9 v wr9P10*L^0 + wr9 v wr9P11*L^1 + wr9 v wr9P12*L^2) + wr9 v wr9C1*(wr9 v wr9P20*L^0 + wr9 v wr9P21*L^1) := by
  have h0 := wr9_check wr9_elim_10 v
  have h1 := wr9_check wr9_elim_11 v
  have h2 := wr9_check wr9_elim_12 v
  have h3 := wr9_check wr9_elim_13 v
  simp only [wr9_mul,wr9_add,wr9_scale,wr9_nil,wr9_x,wr9_gap,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,show wr9Der [] = [] from rfl] at h0 h1 h2 h3
  linarith only [congrArg (fun z : ℝ => z * L^0) h0,
    congrArg (fun z : ℝ => z * L^1) h1,
    congrArg (fun z : ℝ => z * L^2) h2,
    congrArg (fun z : ℝ => z * L^3) h3]

end Selection
