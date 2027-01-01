import Run18TurnFirst

/-! The mean path derivative has the sign of the difference of
the two mean quadratic forms at the same random weights. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m r n : ℕ} [NeZero n] {A : Fin n → Fin m → ℝ} {B : Fin n → Fin r → ℝ}

theorem turn18_sign (hd : ∀ i j, gibbs18Inc A i j ≤ gibbs18Inc B i j)
    (d : Fin n → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (π/2)) :
    0 ≤ ∫ z, turn18Grad (turn18Left r A) (turn18Right m B) d t z
      ∂(gaussianSpace m).prod (gaussianSpace r) := by
  let μ := (gaussianSpace m).prod (gaussianSpace r)
  let X := turn18Y A B d t
  have ha := turn18_left r A
  have hb := turn18_right m B
  have hx := turn18_path_int ha hb d t
  have hi := turn18_mean_int hx ha
  have hj := turn18_mean_int hx hb
  have he : (∫ z, gibbs18Energy (X z) A ∂μ) ≤ ∫ z, gibbs18Energy (X z) B ∂μ :=
    integral_mono (turn18_E A (turn18_Y A B d t)) (turn18_E B (turn18_Y A B d t))
      (fun z => gibbs18_mono hd (X z))
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans (half_le_self pi_pos.le))
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨(neg_nonpos.mpr (half_pos pi_pos).le).trans ht.1.le,ht.2.le⟩)
  unfold turn18Grad
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_mul_left,integral_mul_left]
  change 0 ≤ -sin t * (∫ z, gibbs18Mean (X z) (turn18Left r A z) ∂μ) +
    cos t * (∫ z, gibbs18Mean (X z) (turn18Right m B z) ∂μ)
  have hu := turn18_first A B d t
  have hv := turn18_second A B d t
  unfold X μ
  rw [hu,hv]
  have h := mul_nonneg (mul_nonneg hs hc) (sub_nonneg.mpr he)
  unfold X μ at h
  linarith only [h]

end Selection
