import Wr9Data

namespace Selection
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem wr9_elim_00 :
    wr9Check (wr9Mul wr9A0 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der []) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P00))))) (wr9Scale 0 (wr9Mul [0,1] wr9P00))))
      (wr9Add (wr9Mul wr9Q00 wr9P00) (wr9Add (wr9Mul wr9Q01 [])
        (wr9Mul wr9C0 wr9P10))) = true := by decide +kernel

theorem wr9_elim_01 :
    wr9Check (wr9Mul wr9A0 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P00) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P01))))) (wr9Scale 2 (wr9Mul [0,1] wr9P01))))
      (wr9Add (wr9Mul wr9Q00 wr9P01) (wr9Add (wr9Mul wr9Q01 wr9P00)
        (wr9Mul wr9C0 wr9P11))) = true := by decide +kernel

theorem wr9_elim_02 :
    wr9Check (wr9Mul wr9A0 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P01) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P02))))) (wr9Scale 4 (wr9Mul [0,1] wr9P02))))
      (wr9Add (wr9Mul wr9Q00 wr9P02) (wr9Add (wr9Mul wr9Q01 wr9P01)
        (wr9Mul wr9C0 wr9P12))) = true := by decide +kernel

theorem wr9_elim_03 :
    wr9Check (wr9Mul wr9A0 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P02) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der wr9P03))))) (wr9Scale 6 (wr9Mul [0,1] wr9P03))))
      (wr9Add (wr9Mul wr9Q00 wr9P03) (wr9Add (wr9Mul wr9Q01 wr9P02)
        (wr9Mul wr9C0 []))) = true := by decide +kernel

theorem wr9_elim_04 :
    wr9Check (wr9Mul wr9A0 (wr9Add (wr9Mul [1,-1] (wr9Add (wr9Der wr9P03) (wr9Scale (-1) (wr9Mul [0,1] (wr9Der []))))) (wr9Scale 8 (wr9Mul [0,1] []))))
      (wr9Add (wr9Mul wr9Q00 []) (wr9Add (wr9Mul wr9Q01 wr9P03)
        (wr9Mul wr9C0 []))) = true := by decide +kernel

theorem wr9_algebra_0 (L v : ℝ) :
    wr9 v wr9A0*((1-v)*(L-v)*(wr9 v (wr9Der wr9P00)*L^0 + wr9 v (wr9Der wr9P01)*L^1 + wr9 v (wr9Der wr9P02)*L^2 + wr9 v (wr9Der wr9P03)*L^3) + 2*L*v*(1*wr9 v wr9P01*L^0 + 2*wr9 v wr9P02*L^1 + 3*wr9 v wr9P03*L^2)) =
    (wr9 v wr9Q00 + wr9 v wr9Q01*L)*(wr9 v wr9P00*L^0 + wr9 v wr9P01*L^1 + wr9 v wr9P02*L^2 + wr9 v wr9P03*L^3) + wr9 v wr9C0*(wr9 v wr9P10*L^0 + wr9 v wr9P11*L^1 + wr9 v wr9P12*L^2) := by
  have h0 := wr9_check wr9_elim_00 v
  have h1 := wr9_check wr9_elim_01 v
  have h2 := wr9_check wr9_elim_02 v
  have h3 := wr9_check wr9_elim_03 v
  have h4 := wr9_check wr9_elim_04 v
  simp only [wr9_mul,wr9_add,wr9_scale,wr9_nil,wr9_x,wr9_gap,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,show wr9Der [] = [] from rfl] at h0 h1 h2 h3 h4
  linarith only [congrArg (fun z : ℝ => z * L^0) h0,
    congrArg (fun z : ℝ => z * L^1) h1,
    congrArg (fun z : ℝ => z * L^2) h2,
    congrArg (fun z : ℝ => z * L^3) h3,
    congrArg (fun z : ℝ => z * L^4) h4]

end Selection
