import Sharp9Cross

/-! At matching first moment of the Mills coordinate, the second
moment of the power kernel is minimal. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp9_q_low (hp : Law p) (hk : 0 < k) (hr : k = (positiveSupport p).card)
    (hm : gaussianM (nearUniform k) 0 y < gaussianM p v x) :
    nearSecond (nearUniform k) 0 y ≤ nearSecond p v x := by
  let w := fun i => v i + x - y
  have he (t : ℝ) : gaussianK p w (t-y) = gaussianK p v (t-x) := by
    unfold gaussianK
    apply Finset.prod_congr rfl
    intro i _
    unfold w
    rw [show t-y-(v i+x-y) = t-x-v i by ring]
  have ht (t : ℝ) : nearDensity p v x t < nearDensity (nearUniform k) 0 y t ↔
      gaussianK p w (t-y) / gaussianJ p v (-x) <
        tiltR k (t-y) / gaussianJ (nearUniform k) 0 (-y) := by
    unfold nearDensity
    rw [he,nearUniform_K hk,← div_mul_eq_mul_div,← div_mul_eq_mul_div,
      mul_lt_mul_iff_of_pos_right (gaussianOmega_pos _)]
  apply near_q_compare (nearUniform_law hk) hp hm
  intro a b c hab hbc ha hc
  exact ((ht b).mpr (sharp9_cross hr (gaussianJ_pos hp v _)
    (gaussianJ_pos (nearUniform_law hk) 0 _) (sub_lt_sub_right hab y)
    (sub_lt_sub_right hbc y) ((ht a).mp ha) ((ht c).mp hc))).le

theorem sharp9_q_match (hp : Law p) (hk : 0 < k) (hr : k = (positiveSupport p).card)
    (hm : gaussianM (nearUniform k) 0 y = gaussianM p v x) :
    nearSecond (nearUniform k) 0 y ≤ nearSecond p v x := by
  have hu := nearUniform_law hk
  have h : Tendsto (nearSecond (nearUniform k) 0) (𝓝[<] y)
      (𝓝 (nearSecond (nearUniform k) 0 y)) := (nearSecond_continuous hu 0).continuousWithinAt
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t < y := ht
  exact sharp9_q_low hp hk hr ((gaussianM_increasing hu 0 ht').trans_eq hm)

theorem sharp9_fixed_score (hp : Law p) (hk : 0 < k) (hr : k = (positiveSupport p).card)
    (hm : gaussianM (nearUniform k) 0 y = gaussianM p v x) :
    deriv (gaussianM p v) x ≤ deriv (gaussianM (nearUniform k) 0) y := by
  rw [nearSecond_eq hp,nearSecond_eq (nearUniform_law hk),hm]
  exact sub_le_sub_left (sharp9_q_match hp hk hr hm) _

end Selection
