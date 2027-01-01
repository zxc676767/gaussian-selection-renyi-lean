import Run18GiniMove
import Run18ApexEnds

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

theorem gini18_box (s : Gini18Level b h) (hp : Orbit11Opt false (1+b) h p)
    (hb : b ≤ 1/5) :
    floor18S p b ∈ Icc (0:ℝ) 4 ∧ floor18S p b ≤ floor18U n b := by
  have hs := (floor18_mesh (gini18_support s hp).1 s.order.1).2
  obtain ⟨_,hd⟩ := gini18_fit s hp
  refine ⟨⟨hd.upos,hs.trans ?_⟩,hs.trans (apex18_basic s.order.1 hp).2⟩
  by_cases he : smallEnd p
  · have hk := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    apply (apex18_standard s.order.1 s.level hp he).trans
    unfold floor18T
    linarith only [s.small,hb,mul_le_mul_of_nonneg_left hk s.order.1.le]
  have hq : (positiveSupport p).card ≤ dagger18Size b :=
    (dagger18_max s.order.1).2 (Or.inr ⟨n,inferInstance,p,h,hp,he,rfl⟩)
  have hu := log_le_log (Nat.cast_pos.mpr (support_pos hp.1)) (Nat.cast_le.mpr hq)
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) s.order.1.le)).trans
    (apex18_ceiling ⟨s.order.1,hb⟩).le

theorem gini18_unique {x v : ℝ} (hx : 0 < x) (hv : 0 < v) (hz : v ≤ floor18Z)
    (hm : min floor18Z x ≤ v) (hc : floor18F x ≤ floor18F v) : x = v := by
  rcases lt_trichotomy x v with h|h|h
  · exact False.elim ((floor18_f_left ⟨hx,h.le.trans hz⟩ ⟨hv,hz⟩ h).not_le hc)
  · exact h
  have he : floor18Z ≤ v := le_of_not_gt fun h' => (lt_min h' h).not_le hm
  exact False.elim ((floor18_f_right he (he.trans h.le) h).not_le hc)

end Selection
