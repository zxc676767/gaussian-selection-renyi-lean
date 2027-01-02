import Run18TraceIntervalData

/-! An exact bijection and count for all lower transitions, with each entropy tied to its own adjacent pair. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trint18_result (n : ℕ) [NeZero n] (hx : 0 < x) (ha : tailflat18Off n x)
    (hb : tailflat18Off n y) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∃ H, trint18Data n u x y ε H ∧
      BijOn H (trint18List n x y) (trint18Events n u x y) ∧
      (trint18Events n u x y).ncard = (trint18List n x y).ncard ∧
      ∀ i ∈ trint18List n x y, centerlaw18M u (H i) ∈ Ioo x y ∧
        |centerlaw18M u (H i)-rung18Next (i.val+1)| < ε ∧
        tailbr18Tie n (i.val+1) (i.val+1+1) (1+u) (H i) := by
  obtain ⟨δ,hd,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (trint18_data n hx ha hb he)
  refine ⟨δ,hd,?_⟩
  intro u hu
  obtain ⟨H,hw⟩ := ht hu
  have hm := hw.1.1
  have hs := trint18_set hm (fun i => (hw.2.2 i).1) hw.2.1
  refine ⟨H,hw,?_,?_,?_⟩
  · rw [hs]
    exact ⟨mapsTo_image _ _,hm.injective.injOn,fun _ h => h⟩
  · rw [hs,ncard_image_of_injective _ hm.injective]
  intro i hi
  exact ⟨(hw.2.2 i).2 hi,(hw.1.2.1 i).2.2⟩

end Selection
