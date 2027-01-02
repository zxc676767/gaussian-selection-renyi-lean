import Run18TwinLagArea

/-! Two elementary tests for accumulated deficit, and the exact length below a cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]

omit [NeZero n] in
theorem twinspan18_length {P : ℝ → Prop} (hd : d ∈ Icc (0:ℝ) b)
    (hl : ∀ x ∈ Ioo 0 d, P x) (hu : ∀ x ∈ Ioo d b, ¬P x) :
    orbit12Length {x ∈ Ioo (0:ℝ) b | P x} = d := by
  have he : ∀ᵐ t : ℝ, t ≠ d := by simp [ae_iff]
  have ht : orbit12Length {x ∈ Ioo (0:ℝ) b | P x} = orbit12Length (Ioo 0 d) := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    have hv : t ∈ {x ∈ Ioo (0:ℝ) b | P x} ↔ t ∈ Ioo 0 d := by
      constructor
      · rintro ⟨⟨ht₁,ht₂⟩,hp⟩
        exact ⟨ht₁,lt_of_le_of_ne (le_of_not_gt (fun e => hu t ⟨e,ht₂⟩ hp)) ht⟩
      exact fun h => ⟨⟨h.1,h.2.trans_le hd.2⟩,hl t h⟩
    simp only [indicator,hv]
  rw [ht,orbit12_length measurableSet_Ioo,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hd.1]

theorem twinspan18_vanish (ha : 1 < α) (right : Bool) {i : ℕ}
    (he : ∀ t ∈ Ioo (0:ℝ) x, twinsides18At right h t ∉ twincells18E n α →
      i ∈ Orbit11Supports false n α (twinsides18At right h t)) :
    twinlag18Area right n i α h x = 0 := by
  apply (twinlag18_zero ha right i h x).mpr
  have ht : Function.Injective (twinsides18At right h) := by
    intro u v huv
    cases right <;> simp [twinsides18At] at huv <;> exact huv
  have hf := (twincells18_finite (n:=n) ha).preimage ht.injOn
  apply measure_mono_null _ (hf.countable.measure_zero volume)
  intro t ht'
  exact Classical.byContradiction fun hne => ht'.2 (he t ht'.1 hne)

theorem twinspan18_fail (ha : 1 < α) (right : Bool) {i : ℕ} (hab : a < b)
    (hl : 0 ≤ a) (hu : b ≤ x)
    (he : ∀ t ∈ Ioo a b, i ∉ Orbit11Supports false n α (twinsides18At right h t)) :
    twinlag18Area right n i α h x ≠ 0 := by
  intro e
  have hv := (twinlag18_zero ha right i h x).mp e
  have hz : volume (Ioo a b) = 0 := by
    apply measure_mono_null _ hv
    intro t ht
    exact ⟨⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩,he t ht⟩
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

end Selection
