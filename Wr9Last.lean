import Wr9Data

namespace Selection
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem wr9_elim_20 :
    wr9Check (wr9Mul wr9A2 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der []) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P20))))) (wr9Scale 0 (wr9Mul [0,1] wr9P20))))
      (wr9Add (wr9Mul wr9Q20 wr9P20) (wr9Add (wr9Mul wr9Q21 [])
        (wr9Mul wr9C2 wr9G))) = true := by decide +kernel

theorem wr9_elim_21 :
    wr9Check (wr9Mul wr9A2 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P20) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P21))))) (wr9Scale 2 (wr9Mul [0,1] wr9P21))))
      (wr9Add (wr9Mul wr9Q20 wr9P21) (wr9Add (wr9Mul wr9Q21 wr9P20)
        (wr9Mul wr9C2 []))) = true := by decide +kernel

theorem wr9_elim_22 :
    wr9Check (wr9Mul wr9A2 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P21) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der []))))) (wr9Scale 4 (wr9Mul [0,1] []))))
      (wr9Add (wr9Mul wr9Q20 []) (wr9Add (wr9Mul wr9Q21 wr9P21)
        (wr9Mul wr9C2 []))) = true := by decide +kernel

theorem wr9_algebra_2 (L v : ℝ) :
    wr9 v wr9A2*((1-v)*(L-v)*(wr9 v (wr9Der wr9P20)*L^0 + wr9 v (wr9Der wr9P21)*L^1) + 2*L*v*(1*wr9 v wr9P21*L^0)) =
    (wr9 v wr9Q20 + wr9 v wr9Q21*L)*(wr9 v wr9P20*L^0 + wr9 v wr9P21*L^1) + wr9 v wr9C2*(wr9 v wr9G) := by
  have h0 := wr9_check wr9_elim_20 v
  have h1 := wr9_check wr9_elim_21 v
  have h2 := wr9_check wr9_elim_22 v
  simp only [wr9_mul,wr9_add,wr9_scale,wr9_nil,wr9_x,wr9_gap,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,show wr9Der [] = [] from rfl] at h0 h1 h2
  linarith only [congrArg (fun z : ℝ => z * L^0) h0,
    congrArg (fun z : ℝ => z * L^1) h1,
    congrArg (fun z : ℝ => z * L^2) h2]

end Selection
