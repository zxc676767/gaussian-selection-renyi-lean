import Orbit12Inverse

/-! Both scalar profiles are order isomorphisms on their closed
intervals. Continuity includes all boundary widths and entropies. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {α w h : ℝ} {upper : Bool}

theorem orbit12_maps (upper : Bool) (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    orbit11Answer upper n α h ∈ Icc 0 (orbit12Top n) := by
  obtain ⟨p,ho⟩ := orbit12_achieved upper ha hh
  rw [ho.width12 ha]
  exact orbit12_top ho.1

def orbit12Iso (n : ℕ) [NeZero n] (upper : Bool) (ha : 1 < α) :
    Icc 0 (log n) ≃o Icc 0 (orbit12Top n) where
  toFun h := ⟨orbit11Answer upper n α h.val,orbit12_maps upper ha h.property⟩
  invFun w := ⟨orbit12Inverse upper n α w.val,(orbit12_right upper ha w.property).1⟩
  left_inv h := Subtype.ext (orbit12_left upper ha h.property)
  right_inv w := Subtype.ext (orbit12_right upper ha w.property).2
  map_rel_iff' := by
    intro h g
    exact (orbit12_order n upper ha).le_iff_le h.property g.property

theorem orbit12_continuous (n : ℕ) [NeZero n] (upper : Bool) (ha : 1 < α) :
    ContinuousOn (orbit11Answer upper n α) (Icc 0 (log n)) ∧
    ContinuousOn (orbit12Inverse upper n α) (Icc 0 (orbit12Top n)) := by
  constructor
  · exact continuousOn_iff_continuous_restrict.mpr
      (continuous_subtype_val.comp (orbit12Iso n upper ha).continuous)
  exact continuousOn_iff_continuous_restrict.mpr
    (continuous_subtype_val.comp (orbit12Iso n upper ha).symm.continuous)

theorem orbit12_inverse_order (n : ℕ) [NeZero n] (upper : Bool) (ha : 1 < α) :
    StrictMonoOn (orbit12Inverse upper n α) (Icc 0 (orbit12Top n)) := by
  intro a ha' b hb' hab
  exact (orbit12Iso n upper ha).symm.strictMono (a := ⟨a,ha'⟩) (b := ⟨b,hb'⟩) hab

end Selection
