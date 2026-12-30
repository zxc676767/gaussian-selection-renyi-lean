import Power10Cap
import Power10
import Low10All

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem low10_unit {a x C : ℝ} :
    ∀ᵐ t : ℝ, osc9Density x (slide10Ray (Ioi a) C) t =
      (Ioi a).indicator (fun v => C*gaussianOmega v*gaussianPhi (v-x)^(1:ℝ)) t := by
  filter_upwards with t
  by_cases h : t ∈ Ioi a
  · simp only [osc9Density,slide10Ray,indicator_of_mem h,Real.rpow_one]
    ring
  simp [osc9Density,slide10Ray,h]

theorem low10_unit_strict {a x C : ℝ} (hw : Cap10Law x (slide10Ray (Ioi a) C)) (hc : 0 < C)
    (hh : 1 ≤ millsL a-gaussianOmega (a-x) ∨
      ((3 ≤ cap10M x (slide10Ray (Ioi a) C) ∨ 2.3 ≤ a) ∧ 0 ≤ millsL a-gaussianOmega (a-x))) :
    cap10D x (slide10Ray (Ioi a) C) < 0 := by
  letI := hw.prob
  have ht := cap10_convert x hw.mono hw.nn
  rcases hh with he|⟨he,hs⟩
  · exact power10_strict hw.offset hw.mono hw.bdd hw.nn (ht millsL) (ht millsQ) (ht wr9R)
      (hw.cap.trans (by norm_num)) hc le_rfl low10_unit (by rwa [one_mul])
  exact power10_cap hw.offset hw.mono hw.bdd hw.nn (ht millsL) (ht millsQ) (ht wr9R)
    hw.cap hc le_rfl low10_unit he (by rwa [one_mul])

def Low10Remaining : Prop :=
  ∀ x ∈ Icc (0:ℝ) 10, ∀ S : Set ℝ, Slide10Ray S → ∀ C > (0:ℝ),
    Cap10Law x (slide10Ray S C) →
    (∀ a, S = Ioi a → millsL a-gaussianOmega (a-x) < 1 ∧
      (millsL a-gaussianOmega (a-x) < 0 ∨ (cap10M x (slide10Ray S C) < 3 ∧ a < 2.3))) →
    cap10D x (slide10Ray S C) < 0

theorem low10_remaining : Slide10Test ↔ Low10Remaining := by
  constructor
  · intro ht x hx S hs C hc hw _
    exact ht x hx S hs C hc hw.mass hw.cap
  intro ht x hx S hs C hc h1 h5
  have hw := slide10_ray_law hs hc hx.1 h1 h5
  by_contra! hn
  apply (not_lt_of_ge hn) (ht _ hx _ hs _ hc hw ?_)
  rintro a rfl
  constructor
  · exact lt_of_not_ge fun h => (not_lt_of_ge hn) (low10_unit_strict hw hc (.inl h))
  rcases lt_or_ge (millsL a-gaussianOmega (a-x)) 0 with hh|hh
  · exact Or.inl hh
  exact Or.inr ⟨lt_of_not_ge (fun he => (not_lt_of_ge hn)
    (low10_unit_strict hw hc (.inr ⟨.inl he,hh⟩))),
    lt_of_not_ge (fun he => (not_lt_of_ge hn) (low10_unit_strict hw hc (.inr ⟨.inr he,hh⟩)))⟩

end Selection
