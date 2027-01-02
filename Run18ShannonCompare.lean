import Run18ShannonZero

/-! Extending the sharp values to nonnegative diameters. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {D w h : ℝ} {ψ : ℝ → ℝ}

theorem shannon18_scale (hd : 0 ≤ D) {S : Set (Fin n → ℝ)}
    (hs : ∀ p ∈ S, Law p) (hw : IsGreatest (gaussianWidth '' S) w) :
    IsGreatest (bridge18Values D S) (bridge18Scale D * w) := by
  rcases hd.eq_or_lt with h|h
  · subst D
    obtain ⟨q,hq,_⟩ := hw.1
    rw [bridge18Scale,zero_div,zero_mul]
    exact (shannon18_flat ⟨q,hq,hs q hq⟩).1
  exact (bridge18_opt h hs hw).1

theorem shannon18_level (hd : 0 ≤ D) (hs : Trace18 ψ) (hh : h ∈ Icc 0 (trace18Level ψ n)) :
    let S := {p : Fin n → ℝ | Law p ∧ trace18S ψ p = h}
    ∃ w, IsGreatest (gaussianWidth '' S) w ∧
      IsGreatest (bridge18Values D S) (bridge18Scale D * w) := by
  obtain ⟨w,hw,_⟩ := trace18_all zero_lt_one hs hh
  exact ⟨w,hw,shannon18_scale hd (fun _ hp => hp.1) hw⟩

theorem shannon18_low (hn : 1 < n) (hd : 0 ≤ D) (hs : Trace18 ψ)
    (hh : h ∈ Ioo 0 (trace18Level ψ 2)) :
    ∃! u, u ∈ Ioo (0:ℝ) (1/2) ∧ trace18B ψ u = h ∧
      IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p = h}) (D*bin18G u) ∧
      IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ trace18S ψ p ≤ h}) (D*bin18G u) := by
  obtain ⟨u,⟨hu,he⟩,hx⟩ := trace18_unique hs hh
  obtain ⟨h1,h2⟩ := trace18_width hn hs hu
  have hv : bridge18Scale D * (√2*bin18G u) = D*bin18G u := by
    rw [bridge18Scale,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  refine ⟨u,⟨hu,he,?_⟩,fun t ht => hx t ⟨ht.1,ht.2.1⟩⟩
  rw [← he,← hv]
  exact ⟨shannon18_scale hd (fun _ hp => hp.1) h1,shannon18_scale hd (fun _ hp => hp.1) h2⟩

end Selection
