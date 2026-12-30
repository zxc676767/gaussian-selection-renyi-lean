import Hinge9Start
noncomputable section
open Set MeasureTheory
namespace Selection
variable {μ : Measure ℝ} {f z : ℝ → ℝ} {a t b : ℝ}

theorem hinge9_point (hm : StrictMono z) (hat : a < t) (htb : t < b)
    (h1 : ∀ u ∈ Ioo a b, f u < 0) (u : ℝ) :
    (z b-z t)*hinge9 f z a u + (z t-z a)*hinge9 f z b u ≤
      (z b-z a)*hinge9 f z t u := by
  unfold hinge9
  rcases le_or_gt u a with hu|hu
  · rw [max_eq_left (sub_nonneg.mpr (hm.monotone hu)),
      max_eq_left (sub_nonneg.mpr (hm.monotone (hu.trans (hat.trans htb).le))),
      max_eq_left (sub_nonneg.mpr (hm.monotone (hu.trans hat.le)))]
    exact le_of_eq (by ring)
  rw [max_eq_right (sub_nonpos.mpr (hm hu).le)]
  rcases le_or_gt b u with he|he
  · rw [max_eq_right (sub_nonpos.mpr (hm.monotone he)),
      max_eq_right (sub_nonpos.mpr (hm.monotone (htb.le.trans he)))]
    simp
  have hneg := h1 u ⟨hu,he⟩
  rw [max_eq_left (sub_nonneg.mpr (hm he).le)]
  rcases le_or_gt u t with ht|ht
  · rw [max_eq_left (sub_nonneg.mpr (hm.monotone ht))]
    have hh := mul_nonpos_of_nonpos_of_nonneg hneg.le (mul_pos
      (sub_pos.mpr (hm htb)) (sub_pos.mpr (hm hu))).le
    linarith only [hh]
  rw [max_eq_right (sub_nonpos.mpr (hm ht).le)]
  simp only [mul_zero,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hm hat)).le
    (mul_neg_of_neg_of_pos hneg (sub_pos.mpr (hm he))).le

theorem hinge9_mid (hc : Continuous f) (hz : Continuous z)
    (hm : StrictMono z) (hi : Integrable f μ) (hiz : Integrable (fun u => f u*z u) μ)
    (ha : 0 ≤ hinge9B μ f z a) (hb : 0 < hinge9B μ f z b)
    (hat : a < t) (htb : t < b) (h1 : ∀ u ∈ Ioo a b, f u < 0) :
    0 < hinge9B μ f z t := by
  have ih := hinge9_integrable hc hz hi hiz
  have leq : ∫ u, (z b-z t)*hinge9 f z a u + (z t-z a)*hinge9 f z b u ∂μ ≤
      ∫ u, (z b-z a)*hinge9 f z t u ∂μ :=
    integral_mono (((ih a).const_mul _).add ((ih b).const_mul _)) ((ih t).const_mul _)
      (hinge9_point hm hat htb h1)
  rw [integral_add ((ih a).const_mul _) ((ih b).const_mul _),integral_mul_left,
    integral_mul_left,integral_mul_left] at leq
  exact pos_of_mul_pos_right ((add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_pos.mpr (hm htb)).le ha)
    (mul_pos (sub_pos.mpr (hm hat)) hb)).trans_le leq)
    (sub_pos.mpr (hm (hat.trans htb))).le

end Selection
