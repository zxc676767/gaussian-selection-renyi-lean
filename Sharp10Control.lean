import Sharp10Bound
import Sharp10Form

/-! Quantitative continuity of the second derivative of the margin
on the fixed interval of radius 1/100. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp10C_pair (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10C x) (sharp10C 0) 0.5 0.5 := by
  apply sharp10_pair_bound sharp10C_diff hx (by norm_num)
  · intro t _
    change |sharp10D t| ≤ 0.5
    rw [abs_of_pos (sharp10D_pos _)]
    linarith only [sharp10D_upper t]
  rw [abs_of_pos (sharp10C_pos _)]
  have h : sharp10C 0 ≤ 0.414 := sharp9_P2.trans_le sharp9_enclosures.2.2.1.2
  linarith only [h]

theorem sharp10B_pair (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10B x) (sharp10B 0) 0.5 0.5 := by
  apply sharp10_pair_bound sharp10B_diff hx (by norm_num) (fun _ ht => (sharp10C_pair ht).1)
  rw [abs_of_pos (sharp10B_pos _)]
  have h : sharp10B 0 ≤ 0.4232 := sharp9_P1.trans_le sharp9_enclosures.2.1.2
  linarith only [h]

theorem sharp10P_pair (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp9P x) (sharp9P 0) 0.5 0.5 := by
  apply sharp10_pair_bound sharp10P_diff hx (by norm_num) (fun _ ht => (sharp10B_pair ht).1)
  rw [abs_of_pos (sharp10P_pos _),sharp9_P0]
  norm_num

theorem sharp10D_pair (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10D x) (sharp10D 0) 0.5 3 := by
  apply sharp10_pair_bound sharp10D_diff hx (by norm_num)
    (fun _ ht => sharp10E_size (by linarith only [ht]))
  rw [abs_of_pos (sharp10D_pos _)]
  linarith only [sharp10D_upper 0]

theorem sharp10E_pair (hx : |x| ≤ 0.01) :
    Sharp10Pair |x| (sharp10E x) (sharp10E 0) 3 9 :=
  ⟨sharp10E_size (by linarith only [hx]),sharp10E_size (by norm_num),
    sharp10E_move (by linarith only [hx])⟩

theorem sharp10V_move (hx : |x| ≤ 0.01) : |sharp10V x - sharp10V 0| ≤ 9*|x| := by
  have hA := sharp10P_pair hx
  have hB := sharp10B_pair hx
  have hC := sharp10C_pair hx
  have hD := sharp10D_pair hx
  have hE := sharp10E_pair hx
  have hX : Sharp10Pair |x| x 0 0.01 1 := ⟨hx,by norm_num,by simp⟩
  have hk := sharp10_fixed |x| (show |sharp9Kappa| ≤ 0.1 by
    rw [abs_le]; constructor <;> linarith only [sharp10_k.1,sharp10_k.2])
  have h0 := sharp10_fixed |x| (show |(1:ℝ)| ≤ 1 by norm_num)
  have h1 := sharp10_fixed |x| (show |2-2*sharp10g| ≤ 1 by
    rw [abs_le]; constructor <;> linarith only [sharp10_g.1,sharp10_g.2])
  have h2 := sharp10_fixed |x| (show |1-2*sharp10g| ≤ 1 by
    rw [abs_le]; constructor <;> linarith only [sharp10_g.1,sharp10_g.2])
  have h3 := sharp10_fixed |x| (show |-sharp9Kappa/2| ≤ 0.05 by
    rw [abs_le]; constructor <;> linarith only [sharp10_k.1,sharp10_k.2])
  have h4 := sharp10_fixed |x| (show |2+sharp10g| ≤ 3 by
    rw [abs_le]; constructor <;> linarith only [sharp10_g.1,sharp10_g.2])
  have h5 := sharp10_fixed |x| (show |1+4*sharp10g| ≤ 5 by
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
