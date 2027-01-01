import Run18CrestProfile

/-! The upper branch is strictly concave, including its two endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_concave : StrictConcaveOn ℝ (Icc (0:ℝ) (floor18Z/2)) crest18U := by
  refine ⟨convex_Icc _ _,?_⟩
  intro d hd e he hn a b ha hb hs
  have hc := (convex_Icc (𝕜 := ℝ) (0:ℝ) (floor18Z/2)) hd he ha.le hb.le hs
  simp only [smul_eq_mul] at hc ⊢
  have hz := (half_pos floor18_z_pos).le
  have h := crest18_root hd
  have k := crest18_root he
  have m := crest18_root hc
  have hl := crest18_joint ha hb hs hd.1 he.1 (hz.trans h.bounds.1) (hz.trans k.bounds.1)
    (Or.inl hn)
  rw [h.zero,k.zero,mul_zero,mul_zero,add_zero] at hl
  by_contra! hr
  rcases hr.eq_or_lt with hq|hq
  · exact hl.ne (hq ▸ m.zero)
  exact (m.after hq).not_le hl.le

theorem crest18_chord (hd : d ∈ Icc (0:ℝ) (floor18Z/2))
    (he : e ∈ Icc (0:ℝ) (floor18Z/2)) (hu : d < u) (hv : u < e) :
    min (crest18U d) (crest18U e) < crest18U u := by
  have h := hu.trans hv
  let a := (e-u)/(e-d)
  let b := (u-d)/(e-d)
  have ha : 0 < a := div_pos (sub_pos.mpr hv) (sub_pos.mpr h)
  have hb : 0 < b := div_pos (sub_pos.mpr hu) (sub_pos.mpr h)
  have hs : a+b = 1 := by
    rw [show a+b = (e-u+(u-d))/(e-d) from (add_div _ _ _).symm,
      show e-u+(u-d) = e-d by ring,div_self (sub_pos.mpr h).ne']
  have hx : a*d+b*e = u := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff (sub_pos.mpr h).ne']
    ring
  have ht := crest18_concave.2 hd he h.ne ha hb hs
  simp only [smul_eq_mul,hx] at ht
  apply lt_of_le_of_lt _ ht
  calc
    _ = (a+b)*min (crest18U d) (crest18U e) := by rw [hs,one_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)

end Selection
