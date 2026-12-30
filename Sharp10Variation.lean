import Sharp10Tight

/-! Quantitative control on the full interval of radius 0.01,
using only the first checked block for numerical input. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp10E_tight (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10E x) (sharp10E 0) 0.1 9 := by
  have h := sharp10E_move (show |x| ≤ 1 by linarith only [hx])
  have he : |sharp10E 0| ≤ 0.01 := by
    rw [abs_le]
    constructor <;> linarith only [sharp10_E_origin.1,sharp10_E_origin.2]
  have ht := abs_add_le (sharp10E x-sharp10E 0) (sharp10E 0)
  rw [sub_add_cancel] at ht
  exact ⟨by linarith only [h,he,ht,hx],by linarith only [he],h⟩

theorem sharp10D_tight (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10D x) (sharp10D 0) 0.25 0.1 := by
  apply sharp10_pair_bound sharp10D_diff hx (by norm_num) (fun _ ht => (sharp10E_tight ht).1)
  rw [abs_of_pos (sharp10D_pos _)]
  linarith only [sharp10_D_origin.2]

theorem sharp10C_tight (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10C x) (sharp10C 0) 0.42 0.25 := by
  apply sharp10_pair_bound sharp10C_diff hx (by norm_num) (fun _ ht => (sharp10D_tight ht).1)
  rw [abs_of_pos (sharp10C_pos _)]
  linarith only [sharp10_C_origin.2]

theorem sharp10B_tight (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10B x) (sharp10B 0) 0.43 0.42 := by
  apply sharp10_pair_bound sharp10B_diff hx (by norm_num) (fun _ ht => (sharp10C_tight ht).1)
  rw [abs_of_pos (sharp10B_pos _)]
  have h : sharp10B 0 ≤ 0.4232 := sharp9_P1.trans_le sharp9_enclosures.2.1.2
  linarith only [h]

theorem sharp10P_tight (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp9P x) (sharp9P 0) 0.34 0.43 := by
  apply sharp10_pair_bound sharp10P_diff hx (by norm_num) (fun _ ht => (sharp10B_tight ht).1)
  rw [abs_of_pos (sharp10P_pos _),sharp9_P0]
  norm_num

theorem sharp10V_tight (hx : |x| ≤ 0.01) : |sharp10V x - sharp10V 0| ≤ 3.5*|x| := by
  have hA := sharp10P_tight hx
  have hB := sharp10B_tight hx
  have hC := sharp10C_tight hx
  have hD := sharp10D_tight hx
  have hE := sharp10E_tight hx
  have hX : Sharp10Pair |x| x 0 0.01 1 := ⟨hx,by norm_num,by simp⟩
  have hk := sharp10_fixed |x| (show |sharp9Kappa| ≤ 0.083 by
    rw [abs_le]; constructor <;> linarith only [sharp10_k.1,sharp10_k.2])
  have h0 := sharp10_fixed |x| (show |(1:ℝ)| ≤ 1 by norm_num)
  have h1 := sharp10_fixed |x| (show |2-2*sharp10g| ≤ 0.461 by
    rw [abs_le]; constructor <;> linarith only [sharp10_g.1,sharp10_g.2])
  have h2 := sharp10_fixed |x| (show |1-2*sharp10g| ≤ 0.54 by
    rw [abs_le]; constructor <;> linarith only [sharp10_g.1,sharp10_g.2])
  have h3 := sharp10_fixed |x| (show |-sharp9Kappa/2| ≤ 0.042 by
    rw [abs_le]; constructor <;> linarith only [sharp10_k.1,sharp10_k.2])
  have h4 := sharp10_fixed |x| (show |2+sharp10g| ≤ 2.77 by
    rw [abs_le]; constructor <;> linarith only [sharp10_g.1,sharp10_g.2])
  have h5 := sharp10_fixed |x| (show |1+4*sharp10g| ≤ 4.08 by
    rw [abs_le]; constructor <;> linarith only [sharp10_g.1,sharp10_g.2])
  have h6 := sharp10_fixed |x| (show |(-1:ℝ)| ≤ 1 by norm_num)
  have hT := sharp10_plus (sharp10_plus (sharp10_times hA hE)
    (sharp10_times h1 (sharp10_times hB hD))) (sharp10_times h2 (sharp10_sq hC))
  have hW := sharp10_plus h0 (sharp10_times h3 (sharp10_sq hX))
  have hR := sharp10_times hk (sharp10_plus (sharp10_times h4 (sharp10_sq hB)) (sharp10_times hA hC))
  have hS := sharp10_times (sharp10_times hk hX) (sharp10_plus
    (sharp10_times h5 (sharp10_times hB hC)) (sharp10_times h6 (sharp10_times hA hD)))
  have h := sharp10_plus (sharp10_plus (sharp10_times hT hW) hR) hS
  exact h.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

end Selection
